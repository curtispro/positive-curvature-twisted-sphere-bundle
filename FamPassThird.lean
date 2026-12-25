import FamPassXX

/-! Third derivatives for reading the moving forms. Only spatial derivatives
are taken. The convergence estimates are on the sphere, at moving labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {I : Type*} {l : Filter I} {N : I → ℕ}

theorem Moves.apply {z : I → J W} {p : J W} {F : I → W → X →L[ℝ] Z}
    {f : W → X →L[ℝ] Z} {V : I → W → X} {v : W → X}
    (hf : Moves l z p F f) (hv : Moves l z p V v) :
    Moves l z p (fun i w => F i w (V i w)) (fun w => f w (v w)) :=
  (hf.prod hv).map (g:=fun w : (X →L[ℝ] Z) × X => w.1 w.2)
    (contDiff_fst.clm_apply contDiff_snd)

theorem derivative_moves {z : I → J X} {p : J X} {F : I → X → Z} {f : X → Z}
    (hz : Tendsto z l (𝓝 p)) (hF : ∀ i, ContDiff ℝ 3 (F i)) (hf : ContDiff ℝ 3 f)
    (hd : ∀ n : ℕ, n ≤ 3 → Tendsto
      (fun i => iteratedFDeriv ℝ n (F i) (z i).1.1) l (𝓝 (iteratedFDeriv ℝ n f p.1.1))) :
    Moves l z p (fun i => fderiv ℝ (F i)) (fderiv ℝ f) := by
  refine moves_of_derivatives hz (fun i => (hF i).fderiv_right (m:=2) (by norm_num))
    (hf.fderiv_right (m:=2) (by norm_num)) ?_
  intro n hn
  have h := ((continuousMultilinearCurryRightEquiv' ℝ n X Z).continuous.tendsto _).comp
    (hd (n+1) (by omega))
  simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using h

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
  {z : I → J Atlas.X} {p : J Atlas.X}
  (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

include hN hz hs in
theorem dcontact_moves :
    Moves l z p (fun i => fderiv ℝ (contact Y (N i) (1/(Y.x (N i)).L)))
      (fderiv ℝ projection) := by
  have h0 : ContDiff ℝ 3 projection := by
    rw [← contact_zero Y 0]
    exact contact_smooth Y 0 0 3
  refine derivative_moves hz (fun _ => contact_smooth Y _ _ 3) h0 ?_
  intro k hk
  apply tendsto_of_tendsto_of_dist
    (((h0.continuous_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).tendsto _).comp
      hz.fst_nhds.fst_nhds)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 3 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  simp only [Function.comp_apply,hq,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [dist_comm,← contact_zero Y (N i),((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds,
    ((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.2.1 k hk q

include hN hz hs in
theorem dangles_moves :
    Moves l z p (fun i => fderiv ℝ (angles Y (N i))) (fderiv ℝ (fun _ => 0)) := by
  refine derivative_moves hz (fun _ => angles_smooth Y _ 3) contDiff_const ?_
  intro k hk
  have heq : iteratedFDeriv ℝ k (fun _ : Atlas.X => (0:Atlas.X)) p.1.1 = 0 := by
    cases k <;> simp
  rw [heq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 3 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  rw [dist_zero_right,hq,((angles_germ Y (N i) q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.1 k hk q

end Twisted.Pass
end

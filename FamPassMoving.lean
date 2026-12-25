import FamPassDirections

/-! The second tangent functor at a moving point and two moving vectors.
The hypothesis on the iterated derivatives below is required only along
the chosen base points, which may be constrained to the unit sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Pass
open Return7.Jets Filter Topology
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {g : Y → Z} {h : X → Z}

theorem formula (hf : ContDiff ℝ 2 f) (z : J X) :
    jet f z = ((f z.1.1,fderiv ℝ f z.1.1 z.1.2),
      (fderiv ℝ f z.1.1 z.2.1,
       fderiv ℝ f z.1.1 z.2.2 + fderiv ℝ (fderiv ℝ f) z.1.1 z.2.1 z.1.2)) := by
  have hc := (hf.differentiable (by norm_num) z.1.1).hasFDerivAt.comp z.1 (hasFDerivAt_fst)
  have hd := ((hf.fderiv_right (m:=1) (by norm_num)).differentiable le_rfl
    z.1.1).hasFDerivAt.comp z.1 hasFDerivAt_fst
  have ht := hc.prodMk (hd.clm_apply hasFDerivAt_snd)
  have he : fderiv ℝ (tan f) z.1 = _ := ht.fderiv
  rw [jet,tan,he]
  rfl

variable {I : Type*} {l : Filter I} {F : I → X → Y} {G : I → Y → Z} {H : I → X → Z}
  {z : I → J X} {q : J X}

structure Moves (l : Filter I) (z : I → J X) (q : J X)
    (F : I → X → Y) (f : X → Y) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (F i)
  limit : ContDiff ℝ 2 f
  tends : Tendsto (fun i => jet (F i) (z i)) l (𝓝 (jet f q))

theorem moves_of_derivatives (hz : Tendsto z l (𝓝 q))
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hf : ContDiff ℝ 2 f)
    (hd : ∀ n : ℕ, n ≤ 2 → Tendsto
      (fun i => iteratedFDeriv ℝ n (F i) (z i).1.1) l (𝓝 (iteratedFDeriv ℝ n f q.1.1))) :
    Moves l z q F f := by
  refine ⟨hF,hf,?_⟩
  simp only [formula (hF _),formula hf]
  have hv := (hd 0 (by decide)).eval_const 0
  simp only [iteratedFDeriv_zero_apply] at hv
  have one {w : I → X} {r : X} (h : Tendsto w l (𝓝 r)) :
      Tendsto (fun i => fderiv ℝ (F i) (z i).1.1 (w i)) l (𝓝 (fderiv ℝ f q.1.1 r)) := by
    have he : Tendsto (fun i (_ : Fin 1) => w i) l (𝓝 (fun _ => r)) :=
      tendsto_pi_nhds.mpr (fun _ => h)
    simpa only [iteratedFDeriv_one_apply] using (hd 1 (by decide)).eval he
  have hw : Tendsto (fun i => ![(z i).2.1,(z i).1.2]) l (𝓝 ![q.2.1,q.1.2]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hz.snd_nhds.fst_nhds
    · exact hz.fst_nhds.snd_nhds
  have h₂ := (hd 2 (by decide)).eval hw
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₂
  exact (hv.prodMk_nhds (one hz.fst_nhds.snd_nhds)).prodMk_nhds
    ((one hz.snd_nhds.fst_nhds).prodMk_nhds ((one hz.snd_nhds.snd_nhds).add h₂))

theorem moves_fixed (hz : Tendsto z l (𝓝 q)) (hf : ContDiff ℝ 2 f) :
    Moves l z q (fun _ => f) f :=
  ⟨fun _ => hf,hf,((jet_continuous hf).tendsto q).comp hz⟩

theorem moves_const {c : I → Y} {b : Y} (hc : Tendsto c l (𝓝 b)) :
    Moves l z q (fun i (_ : X) => c i) (fun _ => b) := by
  refine ⟨fun _ => contDiff_const, contDiff_const,?_⟩
  simp only [jet_const]
  exact (hc.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

theorem Moves.prod (hf : Moves l z q F f) (hh : Moves l z q H h) :
    Moves l z q (fun i x => (F i x,H i x)) (fun x => (f x,h x)) := by
  refine ⟨fun i => (hf.smooth i).prodMk (hh.smooth i),hf.limit.prodMk hh.limit,?_⟩
  simp only [jet_prod (hf.smooth _) (hh.smooth _),jet_prod hf.limit hh.limit]
  exact (join_continuous.tendsto _).comp (hf.tends.prodMk_nhds hh.tends)

theorem Moves.comp (hg : Moves l (fun i => jet (F i) (z i)) (jet f q) G g)
    (hf : Moves l z q F f) :
    Moves l z q (fun i => G i ∘ F i) (g ∘ f) := by
  refine ⟨fun i => (hg.smooth i).comp (hf.smooth i),hg.limit.comp hf.limit,?_⟩
  simp only [jet_comp (hg.smooth _) (hf.smooth _),jet_comp hg.limit hf.limit]
  exact hg.tends

theorem Moves.map (hf : Moves l z q F f) (hg : ContDiff ℝ 2 g) :
    Moves l z q (fun i => g ∘ F i) (g ∘ f) :=
  (moves_fixed hf.tends hg).comp hf

end Twisted.Pass
end

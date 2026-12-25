import FamPassMoving

/-! Spatial jet convergence of the actual normal angles and finite
contact shift at moving spin labels. The normal shell restores global
smoothness of the extensions. Its germ is one on the whole unit sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets

theorem shell_germ (q : Label) : ∀ᶠ x in 𝓝 q.val, shell (square x) = 1 := by
  have h : square q.val = 1 := q.property
  have hl := ((square_smooth 0).continuous.tendsto q.val)
  rw [h] at hl
  exact (hl.eventually (Metric.closedBall_mem_nhds (1:ℝ) shell.rIn_pos)).mono
    (fun _ he => shell.one_of_mem_closedBall he)

def projection := labelExt (fun _ => Equiv.refl Label) 1

theorem projection_eq (q : Label) : projection q.val = q.val := labelExt_eq _ _ _

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}
  (Y : Adaptive u ρ B Q)

def contact (n : ℕ) (s : ℝ) : Atlas.X → Atlas.X :=
  labelExt (fun _ => (Y.x n).change s 0) 1

theorem contact_eq (n : ℕ) (s : ℝ) (q : Label) :
    contact Y n s q.val = ((Y.x n).G s q).val := by
  rw [contact,labelExt_eq]
  change (flow (u^2) (amplitude n) 0 _).val = _
  rw [start]

theorem contact_zero (n : ℕ) : contact Y n 0 = projection := by
  have he : (Y.x n).change 0 0 = Equiv.refl Label :=
    Equiv.ext fun q => (Y.x n).shift_start q
  simp only [contact,he,projection]

theorem contact_germ (n : ℕ) (s : ℝ) (q : Label) :
    contact Y n s =ᶠ[𝓝 q.val] extend (Y.x n).G s := by
  filter_upwards [shell_germ q] with x hx
  rw [contact,labelExt,hx,one_smul]
  simp only [forwardValue,extend,project,onSphere,add_sub_cancel_right]
  split
  · change (flow (u^2) (amplitude n) 0 _).val = _
    rw [start]
  · rfl

theorem contact_smooth (n : ℕ) (s : ℝ) (j : ℕ) : ContDiff ℝ j (contact Y n s) :=
  labelExt_smooth ((Y.x n).change_smooth
    (r:=fun _ => s) (s:=fun _ => 0) contDiff_const contDiff_const).1
    (t:=1) ⟨zero_lt_one,by linarith [Real.pi_gt_three]⟩ j

def angles (n : ℕ) (x : Atlas.X) : Atlas.X :=
  ![(Y.x n).normShift .minus (Y.τ n) x,(Y.x n).normShift .plus (Y.τ n) x,0,0]

theorem angles_germ (n : ℕ) (q : Label) :
    angles Y n =ᶠ[𝓝 q.val]
      Normal.pair (initialSetup n Y.hu Y.hρ Y.hs Y.hd) (Y.τ n) := by
  filter_upwards [shell_germ q] with x hx
  simp only [angles,Plan.normShift,Normal.ambient,Normal.pair,hx,one_mul]

theorem angles_smooth (n j : ℕ) : ContDiff ℝ j (angles Y n) := by
  have hs := Normal.ambient_smooth (initialSetup n Y.hu Y.hρ Y.hs Y.hd)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp only [angles] <;>
    first | exact hs .minus (Adaptive.Active.bound Y n) j |
      exact hs .plus (Adaptive.Active.bound Y n) j | exact contDiff_const

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Atlas.X} {p : J Atlas.X}
  (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

include hN hz hs in
theorem contact_moves :
    Moves l z p (fun i => contact Y (N i) (1/(Y.x (N i)).L)) projection := by
  have h0 : ContDiff ℝ 2 projection := by
    rw [← contact_zero Y 0]
    exact contact_smooth Y 0 0 2
  refine moves_of_derivatives hz (fun _ => contact_smooth Y _ _ 2) h0 ?_
  intro k hk
  apply tendsto_of_tendsto_of_dist
    (((h0.continuous_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).tendsto _).comp
      hz.fst_nhds.fst_nhds)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 2 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  simp only [Function.comp_apply,hq,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [dist_comm,← contact_zero Y (N i),((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds,
    ((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.2.1 k hk q

include hN hz hs in
theorem angles_moves :
    Moves l z p (fun i => angles Y (N i)) (fun _ => 0) := by
  refine moves_of_derivatives hz (fun _ => angles_smooth Y _ 2) contDiff_const ?_
  intro k hk
  have heq : iteratedFDeriv ℝ k (fun _ : Atlas.X => (0:Atlas.X)) p.1.1 = 0 := by
    cases k <;> simp
  rw [heq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 2 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  rw [dist_zero_right,hq,((angles_germ Y (N i) q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.1 k hk q

include hN hz hs in
theorem shift_moves (i : Side) :
    Moves l z p (fun j => (Y.x (N j)).normShift i (Y.τ (N j))) (fun _ => 0) := by
  have h := angles_moves Y hN hz hs
  cases i
  · exact h.map (g:=fun x : Atlas.X => x 0) (contDiff_apply ℝ ℝ 0)
  · exact h.map (g:=fun x : Atlas.X => x 1) (contDiff_apply ℝ ℝ 1)

end Twisted.Pass
end

import FamPassBackground

/-! The two physical label maps used by the first variation, with the
differential of each normal rotation evaluated before taking the limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open scoped ContDiff

def turn (w : Domain) := End8.rotateI (-w.1) w.2
def spun (h : Atlas.X → ℝ) (P : Atlas.X → Atlas.X) (x : Atlas.X) :=
  turn (h (P x),P x)

theorem turn_smooth : ContDiff ℝ ∞ turn := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [turn,End8.rotateI] <;> fun_prop

theorem spun_zero (P : Atlas.X → Atlas.X) : spun (fun _ => 0) P = P := by
  funext x
  simp [spun,turn,End8.rotateI]

theorem spun_smooth {h : Atlas.X → ℝ} {P : Atlas.X → Atlas.X}
    (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (spun h P) :=
  turn_smooth.comp ((hh.comp hP).prodMk hP)

theorem spun_push {h : Atlas.X → ℝ} {P : Atlas.X → Atlas.X}
    (hh : Differentiable ℝ h) (hP : Differentiable ℝ P) (x v : Atlas.X) :
    fderiv ℝ (spun h P) x v = fderiv ℝ turn (h (P x),P x)
      (fderiv ℝ h (P x) (fderiv ℝ P x v),fderiv ℝ P x v) := by
  have hc := ((hh _).hasFDerivAt.comp x (hP x).hasFDerivAt).prodMk (hP x).hasFDerivAt
  have he := ((turn_smooth.differentiable (by simp) _).hasFDerivAt.comp x hc)
  exact congrArg (fun L : Atlas.X →L[ℝ] Atlas.X => L v) he.fderiv

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def branch (s : Side) (n : ℕ) : Atlas.X → Atlas.X :=
  match s with
  | .minus => id
  | .plus => rightMap Y n

def branchBase (a : ℝ) (s : Side) : Atlas.X → Atlas.X :=
  match s with
  | .minus => id
  | .plus => rightBase a

def poleMap (s : Side) (n : ℕ) :=
  spun ((Y.x n).normShift s (Y.τ n)) (branch Y s n)

theorem shift_smooth (s : Side) (n : ℕ) :
    ContDiff ℝ ∞ ((Y.x n).normShift s (Y.τ n)) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  cases s
  · exact contDiff_infty.mpr G.leftSmooth
  · exact contDiff_infty.mpr G.rightSmooth

theorem branch_smooth (s : Side) (n : ℕ) : ContDiff ℝ ∞ (branch Y s n) := by
  cases s
  · exact contDiff_id
  · exact contDiff_infty.mpr (rightMap_smooth Y n)

theorem poleMap_smooth (s : Side) (n : ℕ) : ContDiff ℝ ∞ (poleMap Y s n) :=
  spun_smooth (shift_smooth Y s n) (branch_smooth Y s n)

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem branch_moves (s : Side) :
    Moves l z p (fun i w => branch Y s (N i) w.2) (fun w => branchBase (u^2) s w.2) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  cases s
  · exact hx
  · exact (right_moves Y hN hx.tends hs).comp hx

include hN hz hs in
theorem dbranch_moves (s : Side) (k : Idx) :
    Moves l z p (fun i w => fderiv ℝ (branch Y s (N i)) w.2 (velocity k w).2)
      (fun w => fderiv ℝ (branchBase (u^2) s) w.2 (velocity k w).2) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  have hv := moves_fixed hz (velocity_smooth k).snd
  cases s
  · simp only [branch,branchBase,fderiv_id,ContinuousLinearMap.id_apply]
    exact hv
  · exact dright_moves Y hN hx hv hs

include hs in
theorem branch_label (s : Side) (i : I) : ∃ q : Label,
    branch Y s (N i) (z i).1.1.2 = q.val := by
  obtain ⟨q,hq⟩ := hs i
  rw [hq]
  cases s
  · exact ⟨q,rfl⟩
  · exact ⟨(Y.x (N i)).glue 2 q, rightMap_eq _ _ _⟩

include hN hz hs in
theorem pole_moves (s : Side) :
    Moves l z p (fun i w => poleMap Y s (N i) w.2) (fun w => branchBase (u^2) s w.2) := by
  have hy := branch_moves Y hN hz hs s
  have hl := (shift_moves Y hN hy.tends (branch_label Y (N:=N) hs s) s).comp hy
  have h := (hl.prod hy).map (contDiff_infty.mp turn_smooth 2)
  rw [← spun_zero (branchBase (u^2) s)]
  exact h

include hN hz hs in
theorem dpole_moves (s : Side) (k : Idx) :
    Moves l z p (fun i w => fderiv ℝ (poleMap Y s (N i)) w.2 (velocity k w).2)
      (fun w => fderiv ℝ (branchBase (u^2) s) w.2 (velocity k w).2) := by
  have hy := branch_moves Y hN hz hs s
  have hv := dbranch_moves Y hN hz hs s k
  have hl := (shift_moves Y hN hy.tends (branch_label Y (N:=N) hs s) s).comp hy
  have hd := dshift_moves Y hN hy hv (branch_label Y (N:=N) hs s) s
  have ht := (contDiff_infty.mp turn_smooth 3).fderiv_right (m:=2) (by norm_num)
  have h := ((hl.prod hy).map ht).apply (hd.prod hv)
  have hP : Differentiable ℝ (branchBase (u^2) s) := by
    cases s
    · exact differentiable_id
    · have h₀ : Differentiable ℝ projection := by
        rw [← contact_zero Y 0]
        exact (contact_smooth Y 0 _ 1).differentiable le_rfl
      exact (quarter_zero_diff (sq_pos_of_pos Y.hu)).comp h₀
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  have hl' n := (shift_smooth Y s n).differentiable (by simp)
  have hb' n := (branch_smooth Y s n).differentiable (by simp)
  rw [← spun_zero (branchBase (u^2) s)]
  simp only [poleMap,spun_push (hl' _) (hb' _),spun_push (differentiable_const _) hP,
    he,ContinuousLinearMap.zero_apply]
  exact h

end Twisted.Pass
end

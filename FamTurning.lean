import FamAdaptive

/-! Extend the physical spin-coordinate change to an ambient map.
The extra variable interpolates between no rotation and full rotation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Schedule.Spin.Turning
open Filter Topology End8 Glide
open scoped ContDiff

def cut (s : ℝ) : ℝ := s * Real.smoothTransition (4-s^2)

theorem cut_eq (s : ℝ) (hs : |s| ≤ 1) : cut s = s := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  rw [cut, Real.smoothTransition.one_of_one_le (by nlinarith),mul_one]

theorem cut_smooth : ContDiff ℝ ∞ cut :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))

abbrev V := ℝ × Atlas.X

def action (f : ℝ → Atlas.X → ℝ) (t : ℝ) (z : V) : V :=
  (z.1,rotateI (-(cut z.1 * f t z.2)) z.2)

variable (f : ℝ → Atlas.X → ℝ)

theorem smooth {t : ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k (f t)) (k : ℕ) :
    ContDiff ℝ k (action f t) := by
  have hx : ContDiff ℝ k (fun z : V => cut z.1) :=
    (contDiff_infty.mp cut_smooth k).comp contDiff_fst
  have hy : ContDiff ℝ k (fun z : V => f t z.2) := (hf k).comp contDiff_snd
  have hz : ContDiff ℝ k (fun z : V => (-(cut z.1 * f t z.2),z.2)) :=
    (hx.mul hy).neg.prodMk contDiff_snd
  have hr := (contDiff_infty.mp rotateI_smooth k).comp hz
  have h₁ : ContDiff ℝ k (fun z : V => z.1) := contDiff_fst
  unfold action
  simp only [Function.comp_def] at hr
  exact h₁.prodMk hr

theorem joint (hf : ∀ x, ∀ k : ℕ, ContDiffAt ℝ k (Function.uncurry f) (0,x))
    (x : V) (k : ℕ) : ContDiffAt ℝ k (Function.uncurry (action f)) (0,x) := by
  have hw : ContDiffAt ℝ k (fun z : ℝ × V => (z.1,z.2.2)) (0,x) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hg : ContDiffAt ℝ k (fun z : ℝ × V => f z.1 z.2.2) (0,x) :=
    (hf x.2 k).comp (g:=Function.uncurry f) (f:=fun z : ℝ × V => (z.1,z.2.2)) (0,x) hw
  have hc : ContDiffAt ℝ k (fun z : ℝ × V => cut z.2.1) (0,x) :=
    (contDiff_infty.mp cut_smooth k).contDiffAt.comp _ contDiffAt_snd.fst
  have hz : ContDiffAt ℝ k (fun z : ℝ × V => (-(cut z.2.1 * f z.1 z.2.2),z.2.2)) (0,x) :=
    (hc.mul hg).neg.prodMk contDiffAt_snd.snd
  have hr := (contDiff_infty.mp rotateI_smooth k).comp_contDiffAt (0,x) hz
  have h₁ : ContDiffAt ℝ k (fun z : ℝ × V => z.2.1) (0,x) := contDiffAt_snd.fst
  simp only [Function.comp_def] at hr
  exact h₁.prodMk hr

def region : Set V := Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0:Atlas.X) 2

theorem compact : IsCompact region := isCompact_Icc.prod (isCompact_closedBall _ _)

theorem initial (hf : f 0 = 0) : action f 0 = id := by
  ext z <;> simp [action,hf,rotateI]

theorem outside
    (hf : ∀ t x, x ∉ Metric.closedBall (0:Atlas.X) 2 → f t x = 0) :
    ∀ t, ∀ x ∉ region, action f t x = x := by
  intro t x hx
  by_cases he : x.2 ∈ Metric.closedBall (0:Atlas.X) 2
  · have hn : ¬ (-2 ≤ x.1 ∧ x.1 ≤ 2) := fun ht => hx ⟨ht,he⟩
    have hu : 4-x.1^2 ≤ 0 := by
      by_contra! h
      exact hn ⟨by nlinarith [sq_nonneg (x.1+2)],by nlinarith [sq_nonneg (x.1-2)]⟩
    simp [action,cut,Real.smoothTransition.zero_of_nonpos hu,rotateI]
  · simp [action,hf t x.2 he,rotateI]

end Twisted.Schedule.Spin.Turning
end

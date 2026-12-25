import Twisted.RadialFTC

/-!
# Smooth interior bumps with prescribed moments

A volume-normalized Mathlib bump about xπ has unit mass. Reflection
about xπ therefore integrates each affine weight to its value at xπ.
The support stays a positive distance from both ends.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted
open MeasureTheory

def radialMass (i : Side) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, weight i t * f t

theorem mass_linear (i : Side) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) :
    radialMass i (fun t => x * f t + y * g t) = x * radialMass i f + y * radialMass i g := by
  have hw := radial_weight_continuous i
  have hx : Continuous (fun t => x * (weight i t * f t)) := continuous_const.mul (hw.mul hf)
  have hy : Continuous (fun t => y * (weight i t * g t)) := continuous_const.mul (hw.mul hg)
  have he : (fun t => weight i t * (x * f t + y * g t)) =
      (fun t => x * (weight i t * f t) + y * (weight i t * g t)) := by
    funext t
    ring
  unfold radialMass
  rw [he, intervalIntegral.integral_add
      (hx.intervalIntegrable (μ := volume) 0 Real.pi)
      (hy.intervalIntegrable (μ := volume) 0 Real.pi),
    intervalIntegral.integral_const_mul x, intervalIntegral.integral_const_mul y]

structure InteriorBump (x : ℝ) where
  f : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  nonneg : ∀ t, 0 ≤ f t
  vanish : ∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi - a < t → f t = 0
  left : radialMass .minus f = 1 - x
  right : radialMass .plus f = x

private theorem bump_interval {c : ℝ} (b : ContDiffBump c) :
    Function.support (b.normed volume) ⊆ Set.Ioc (c - b.rOut) (c + b.rOut) := by
  rw [b.support_normed_eq]
  intro t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem reflected_weight (i : Side) (c t : ℝ) :
    weight i t + weight i (2*c - t) = 2 * weight i c := by
  cases i <;> simp only [weight] <;> ring

/-- A centered unit-mass bump integrates an affine weight exactly. -/
theorem mass_at_center {c : ℝ} (b : ContDiffBump c)
    (hl : 0 < c - b.rOut) (hr : c + b.rOut < Real.pi) (i : Side) :
    radialMass i (b.normed volume) = weight i c := by
  let a := c - b.rOut
  let z := c + b.rOut
  let f := b.normed volume
  let u : ℝ → ℝ := fun t => weight i t * f t
  have hs : Function.support f ⊆ Set.Ioc a z := bump_interval b
  have hu : Function.support u ⊆ Set.Ioc a z := by
    intro t ht
    apply hs
    change f t ≠ 0
    change weight i t * f t ≠ 0 at ht
    intro hz
    exact ht (by rw [hz, mul_zero])
  have hπ : Function.support u ⊆ Set.Ioc 0 Real.pi := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hu ht
    exact ⟨lt_trans hl h₁, le_trans h₂ hr.le⟩
  have hone : (∫ t in a..z, f t) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs]
    exact b.integral_normed (μ := volume)
  have hsymm (t : ℝ) : f (2*c - t) = f t := by
    have h := b.normed_sub (μ := volume) (t - c)
    rw [show c - (t - c) = 2*c - t by ring, show c + (t - c) = t by ring] at h
    exact h
  have hpair : (fun t => u t + u (2*c - t)) = (fun t => 2 * weight i c * f t) := by
    funext t
    dsimp only [u]
    rw [hsymm t, ← add_mul, reflected_weight]
  have hreflect : (∫ t in a..z, u (2*c - t)) = ∫ t in a..z, u t := by
    have ha : 2*c - z = a := by dsimp only [a,z]; ring
    have hz : 2*c - a = z := by dsimp only [a,z]; ring
    rw [intervalIntegral.integral_comp_sub_left u (2*c), ha, hz]
  have hc : Continuous u := (radial_weight_continuous i).mul b.continuous_normed
  have hsub : Continuous (fun t : ℝ => 2*c - t) := continuous_const.sub continuous_id
  have hc' : Continuous (fun t => u (2*c - t)) := hc.comp hsub
  have hadd : (∫ t in a..z, u t) + (∫ t in a..z, u (2*c - t)) = 2 * weight i c := by
    rw [← intervalIntegral.integral_add
      (hc.intervalIntegrable (μ := volume) a z)
      (hc'.intervalIntegrable (μ := volume) a z),
      hpair, intervalIntegral.integral_const_mul, hone, mul_one]
  rw [hreflect] at hadd
  change (∫ t in (0 : ℝ)..Real.pi, u t) = weight i c
  rw [intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hπ,
    ← intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hu]
  linarith only [hadd]

/-- The outer radius is half the smaller distance to the two cores. -/
def bumpAt (x : ℝ) (hx : 0 < x) (hx' : x < 1) : InteriorBump x := by
  let c := x * Real.pi
  have hc : 0 < c := mul_pos hx Real.pi_pos
  have hc' : c < Real.pi := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx' Real.pi_pos
  let δ := min c (Real.pi - c)
  have hδ : 0 < δ := lt_min hc (sub_pos.mpr hc')
  let b : ContDiffBump c :=
    ⟨δ / 4, δ / 2, by linarith only [hδ], by linarith only [hδ]⟩
  have hl : 0 < c - b.rOut := by
    have h : δ ≤ c := min_le_left _ _
    change 0 < c - δ / 2
    linarith only [h, hδ]
  have hr : c + b.rOut < Real.pi := by
    have h : δ ≤ Real.pi - c := min_le_right _ _
    change c + δ / 2 < Real.pi
    linarith only [h, hδ]
  refine ⟨b.normed volume, ?_, b.nonneg_normed (μ := volume), ?_, ?_, ?_⟩
  · intro n
    exact contDiff_infty.mp (b.contDiff_normed (μ := volume) (n := ⊤)) n
  · refine ⟨min (c - b.rOut) (Real.pi - (c + b.rOut)), lt_min hl (sub_pos.mpr hr), ?_⟩
    intro t ht
    by_contra hn
    have hm : t ∈ Function.support (b.normed volume) := hn
    obtain ⟨htl, htr⟩ := bump_interval b hm
    rcases ht with h | h
    · exact (not_lt_of_ge htl.le) (lt_of_lt_of_le h (min_le_left _ _))
    · have hmin := min_le_right (c - b.rOut) (Real.pi - (c + b.rOut))
      linarith only [htr, hmin, h]
  · rw [mass_at_center b hl hr]
    change 1 - (x * Real.pi) / Real.pi = 1 - x
    field_simp [Real.pi_ne_zero]
  · rw [mass_at_center b hl hr]
    change (x * Real.pi) / Real.pi = x
    field_simp [Real.pi_ne_zero]

end Twisted
end

import Twisted.RadialFTC
import Twisted.BlockBounds

/-! The two moments of the conformal correction and the loss on the collars. -/
noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

structure ConformalData (F : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ F
  diff' : Differentiable ℝ (deriv F)
  continuous₂ : Continuous (deriv (deriv F))
  height : F Real.pi = F 0
  start : deriv F 0 = 0
  finish : deriv F Real.pi = 0

def weightSlope : Side → ℝ
  | .minus => -(1 / Real.pi)
  | .plus => 1 / Real.pi

theorem weight_deriv (i : Side) (t : ℝ) : HasDerivAt (weight i) (weightSlope i) t := by
  cases i with
  | minus =>
    simpa only [weightSlope, zero_sub] using
      (((hasDerivAt_id' t).div_const Real.pi).const_sub (1 : ℝ))
  | plus => exact (hasDerivAt_id' t).div_const Real.pi

theorem conformal_zero {F : ℝ → ℝ} (h : ConformalData F) (i : Side) :
    (∫ t in (0 : ℝ)..Real.pi, weight i t * deriv (deriv F) t) = 0 := by
  let G := fun t => weight i t * deriv F t - weightSlope i * F t
  have hG (t : ℝ) : HasDerivAt G (weight i t * deriv (deriv F) t) t := by
    have he := ((weight_deriv i t).fun_mul (h.diff' t).hasDerivAt).fun_sub
      ((h.diff t).hasDerivAt.const_mul (weightSlope i))
    exact he.congr_deriv (by ring)
  have hf := (radial_weight_continuous i).mul h.continuous₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)]
  simp [G, h.start, h.finish, h.height]

theorem remove_conformal {d : Data} (h : ConformalData d.F)
    (i : Side) (q : Label)
    (hQ : IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi)
    (hB : IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi) :
    IntervalIntegrable (fun t => weight i t * d.Q₂ t q) volume 0 Real.pi ∧
      moment i d.Q₂ q = moment i d.Q₁ q := by
  have hc := ((radial_weight_continuous i).mul h.continuous₂).intervalIntegrable
    (μ := volume) 0 Real.pi
  have h₁ : IntervalIntegrable (fun t => weight i t * d.Q₁ t q) volume 0 Real.pi := by
    have he : (fun t => weight i t * d.Q₁ t q) =
        (fun t => weight i t * d.Q t q + d.scale * (weight i t * d.band t q)) := by
      funext t
      unfold Data.Q₁
      ring
    rw [he]
    exact hQ.add (hB.const_mul d.scale)
  have he : (fun t => weight i t * d.Q₂ t q) =
      (fun t => weight i t * d.Q₁ t q - weight i t * deriv (deriv d.F) t) := by
    funext t
    exact mul_sub _ _ _
  constructor
  · rw [he]
    exact h₁.sub hc
  · unfold moment
    rw [he, intervalIntegral.integral_sub h₁ hc, conformal_zero h i, sub_zero]

/-- Only the total length of the two discarded strips enters the estimate. -/
theorem strip_cost {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hb : a ≤ Real.pi - a)
    (hi : IntervalIntegrable f volume 0 Real.pi)
    (hz : ∀ t ∈ Set.Icc a (Real.pi-a), f t = 0)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |f t| ≤ C) :
    (∫ t in (0 : ℝ)..Real.pi, f t) ≤ 2*a*C := by
  have htail : Real.pi - a ≤ Real.pi := by linarith
  have hbound (l r : ℝ) (hl : 0 ≤ l) (he : l ≤ r) (hr : r ≤ Real.pi) :
      (∫ t in l..r, f t) ≤ C * (r-l) := by
    have hm : ‖∫ t in l..r, f t‖ ≤ C * |r-l| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le he] at ht
      rw [Real.norm_eq_abs]
      exact hc t ⟨hl.trans ht.1.le, ht.2.trans hr⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)] at hm
    exact (le_abs_self _).trans hm
  have hint (l r : ℝ) (hl : 0 ≤ l) (he : l ≤ r) (hr : r ≤ Real.pi) :
      IntervalIntegrable f volume l r := by
    apply hi.mono_set
    rw [Set.uIcc_of_le he, Set.uIcc_of_le Real.pi_pos.le]
    exact Set.Icc_subset_Icc hl hr
  have hmid : (∫ t in a..(Real.pi-a), f t) = 0 := by
    have he : Set.EqOn f (fun _ => (0:ℝ)) (Set.uIcc a (Real.pi-a)) := by
      rw [Set.uIcc_of_le hb]
      exact fun t ht => hz t ht
    exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero
  have h0 := ha.le.trans hb
  have hl := hb.trans htail
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (Real.pi-a) le_rfl h0 htail) (hint (Real.pi-a) Real.pi h0 htail le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ha.le hl)
      (hint a (Real.pi-a) ha.le hb htail), hmid]
  linarith only [hbound 0 a le_rfl ha.le hl,
    hbound (Real.pi-a) Real.pi h0 htail le_rfl]

structure TrimControl (d : Data) (b : Budget d) : Prop where
  conformal : ConformalData d.F
  strips : ∃ a C : ℝ, 0 < a ∧ a ≤ Real.pi - a ∧ 2*a*C ≤ b.gap/4 ∧
    (∀ t ∈ Set.Icc a (Real.pi-a), d.cut t = 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) Real.pi, 0 ≤ d.cut t ∧ d.cut t ≤ 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ q, |d.Q₂ t q| ≤ C)

theorem trim_control {d : Data} {b : Budget d} (h : TrimControl d b)
    (i : Side) (q : Label)
    (hQ : IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi)
    (hB : IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi)
    (hV : Continuous (fun t => d.trimmed t q)) :
    moment i d.Q₁ q - b.gap / 4 ≤ d.V i q := by
  obtain ⟨a, C, ha, hb, hcost, hmid, hcut, hmax⟩ := h.strips
  obtain ⟨hi, he⟩ := remove_conformal h.conformal i q hQ hB
  have hv := ((radial_weight_continuous i).mul hV).intervalIntegrable
    (μ := volume) 0 Real.pi
  let f : ℝ → ℝ := fun t => weight i t * d.Q₂ t q - weight i t * d.trimmed t q
  have hz : ∀ t ∈ Set.Icc a (Real.pi-a), f t = 0 := by
    intro t ht
    simp only [f, Data.trimmed, hmid t ht, one_mul, sub_self]
  have hc : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |f t| ≤ C := by
    intro t ht
    have h₀ := div_nonneg ht.1 Real.pi_pos.le
    have h₁ := (div_le_one Real.pi_pos).mpr ht.2
    have hw : 0 ≤ weight i t ∧ weight i t ≤ 1 := by
      cases i <;> simp only [weight] <;> constructor <;> linarith only [h₀,h₁]
    have ht' := hcut t ht
    have hw' : weight i t * (1-d.cut t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [ht'.1] : 1-d.cut t ≤ 1) hw.1).trans
        (by simpa only [mul_one] using hw.2)
    have hf : f t = weight i t * (1-d.cut t) * d.Q₂ t q := by
      dsimp only [f, Data.trimmed]
      ring
    rw [hf, abs_mul, abs_of_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr ht'.2))]
    exact (mul_le_mul_of_nonneg_right hw' (abs_nonneg _)).trans
      (by simpa only [one_mul] using hmax t ht q)
  have hs := (strip_cost ha hb (hi.sub hv) hz hc).trans hcost
  rw [intervalIntegral.integral_sub hi hv] at hs
  change moment i d.Q₂ q - d.V i q ≤ _ at hs
  linarith only [hs, he]

end Twisted
end

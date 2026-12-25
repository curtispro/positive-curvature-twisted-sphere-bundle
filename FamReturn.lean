import StepKernel
import StepEuler

/-! Section 7. The actual half-angle on the spin lift, including the
    antipodal sign. The uniform divisor estimate is independent of the
    shape of the return defect. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Return7
open Level8

def multiplier (ℓ : ℕ) (δ : ℝ) : ℂ := -phase (ℓ*δ/2)

theorem phase_pi : phase Real.pi = -1 := by simp [phase_formula]

theorem phase_odd (ℓ : ℕ) (ho : Odd ℓ) (δ : ℝ) :
    phase (ℓ * (Real.pi + δ/2)) = multiplier ℓ δ := by
  rw [mul_add,phase_add,phase_mul,phase_pi,ho.neg_one_pow,multiplier,mul_div_assoc]
  ring

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase]

theorem modulus (ℓ : ℕ) (δ : ℝ) :
    ‖multiplier ℓ δ - 1‖ = 2 * |Real.cos (ℓ*δ/4)| := by
  set x := (ℓ:ℝ)*δ/4
  have h : ((2 * Real.cos x : ℝ) : ℂ) = phase x + phase (-x) := by
    rw [phase_formula,phase_formula,Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  have hm : multiplier ℓ δ - 1 = -(((2 * Real.cos x : ℝ) : ℂ) * phase x) := by
    rw [h,add_mul,← phase_add,← phase_add,neg_add_cancel,multiplier,
      show x+x=(ℓ:ℝ)*δ/2 by unfold x; ring]
    simp [phase]
    ring
  rw [hm,norm_neg,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem low_divisor {ℓ : ℕ} (hℓ : ℓ ≤ 3) {d δ : ℝ}
    (hd : 5 ≤ d) (hδ : |δ| ≤ 2*Real.pi/d) :
    1 < ‖multiplier ℓ δ - 1‖ := by
  have hp := Real.pi_pos
  have h : |(ℓ:ℝ)*δ/4| < Real.pi/3 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h' := (le_div_iff₀ (by linarith : 0<d)).mp hδ
    have h'' : (ℓ:ℝ) ≤ 3 := by exact_mod_cast hℓ
    nlinarith [abs_nonneg δ]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (abs_nonneg _) (by linarith : Real.pi/3 ≤ Real.pi) h
  rw [Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [modulus,abs_of_pos (by linarith)]
  linarith

theorem low_ne {ℓ : ℕ} (hℓ : ℓ ≤ 3) {d δ : ℝ}
    (hd : 5 ≤ d) (hδ : |δ| ≤ 2*Real.pi/d) :
    multiplier ℓ δ - 1 ≠ 0 := by
  exact norm_pos_iff.mp (lt_trans zero_lt_one (low_divisor hℓ hd hδ))

theorem high_ne {ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ}
    (hδ : |δ| < 2*Real.pi/ℓ) : multiplier ℓ δ - 1 ≠ 0 := by
  have h : |(ℓ:ℝ)*δ/4| < Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ)<ℓ)).mp hδ]
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp h)
  apply norm_pos_iff.mp
  rw [modulus]
  positivity

theorem high_resonance {ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ}
    (hδ : |δ| = 2*Real.pi/ℓ) : multiplier ℓ δ = 1 := by
  have h : |(ℓ:ℝ)*δ/4| = Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4),hδ]
    have : (ℓ:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [modulus,← Real.cos_abs,h,Real.cos_pi_div_two,abs_zero,mul_zero]

end Twisted.Return7

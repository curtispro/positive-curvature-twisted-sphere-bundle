import IncidenceBlowDown
/-! Radial inversion of the shared punctured affine four-space.
It interchanges the two sides of the unit sphere and fixes the sphere pointwise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

def radial (r s : ℂ) : ℂ × ℂ :=
  (r / (Complex.normSq r + Complex.normSq s : ℝ), s / (Complex.normSq r + Complex.normSq s : ℝ))

lemma sum_positive {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    0 < Complex.normSq r + Complex.normSq s := by
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)

theorem radial_ne {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    (radial r s).1 ≠ 0 ∨ (radial r s).2 ≠ 0 := by
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  exact h.imp (fun hr => div_ne_zero hr d) (fun hs => div_ne_zero hs d)

theorem radial_norm (r s : ℂ) :
    Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 =
      (Complex.normSq r + Complex.normSq s)⁻¹ := by
  simp only [radial,Complex.normSq_div,Complex.normSq_ofReal,← add_div]
  by_cases h : Complex.normSq r + Complex.normSq s = 0
  · simp [h]
  field_simp

theorem radial_radial {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    radial (radial r s).1 (radial r s).2 = (r,s) := by
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  unfold radial at *
  have e := radial_norm r s
  unfold radial at e
  rw [e,Complex.ofReal_inv]
  exact Prod.ext (by dsimp;field_simp) (by dsimp;field_simp)

theorem radial_sphere {r s : ℂ} (h : Complex.normSq r + Complex.normSq s = 1) :
    radial r s = (r,s) := by simp [radial,h]

theorem radial_smooth {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s) := by
  have hd : ContDiff ℝ ∞ (fun z : ℂ × ℂ => (↑(Complex.normSq z.1 + Complex.normSq z.2) : ℂ)) := by
    simp only [Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
    exact ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_fst).add
      ((Complex.conjCLE.contDiff.comp contDiff_snd).mul contDiff_snd)
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  unfold radial
  apply ContDiffAt.prodMk
  · simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (hd.contDiffAt.inv d)
  · simp only [div_eq_mul_inv]
    exact contDiffAt_snd.mul (hd.contDiffAt.inv d)

theorem radial_inside {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 < 1 ↔
      1 < Complex.normSq r + Complex.normSq s := by
  rw [radial_norm,inv_lt_one_iff₀]
  simp [(sum_positive h).not_ge]

theorem radial_outside {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    1 < Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 ↔
      Complex.normSq r + Complex.normSq s < 1 := by
  rw [radial_norm,one_lt_inv₀ (sum_positive h)]
end Twisted.Incidence.SumModel
end

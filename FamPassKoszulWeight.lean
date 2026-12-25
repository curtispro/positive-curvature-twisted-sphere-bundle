import FamPassKoszulJets
import FamRayProfile

/-! A pointwise bound uniform over all admissible cutoffs and positive widths.
The angle and angular derivatives do not enter this radial estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology FamCollar
open Twisted.Profile (dot)
open Metric10 (coeff)

theorem first_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε, TiltBound.Valid ε → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ 1 →
      |FamCollar.first (χ ε r) x| ≤ A * FamCollar.weight ε r x := by
  have h₁ : Continuous Δ := continuous_iff_continuousAt.mpr fun x => (Δ_analytic x).continuousAt
  have h₂ : Continuous (dot Δ) :=
    continuous_iff_continuousAt.mpr fun x => (dotΔ_analytic x).continuousAt
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨4*|A|+|B|,by positivity,?_⟩
  intro ε he r hr x hx hx'
  have h := he.2 r x hr hx
  have h₃ : |Δ x| ≤ |A| := by rw [← Real.norm_eq_abs]; exact (hA x ⟨hx.le,hx'⟩).trans (le_abs_self _)
  have h₄ : |dot Δ x| ≤ |B| := by rw [← Real.norm_eq_abs]; exact (hB x ⟨hx.le,hx'⟩).trans (le_abs_self _)
  have h₅ : |4*χ ε r x+dot (χ ε r) x| ≤ 4*FamCollar.weight ε r x := by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) h.nonneg) h.increasing)]
    unfold FamCollar.weight ScaledBlocks.W
    linarith only [h.increasing,abs_nonneg (dot (dot (χ ε r)) x)]
  have h₆ : |χ ε r x| ≤ FamCollar.weight ε r x := by
    rw [abs_of_nonneg h.nonneg]
    unfold FamCollar.weight ScaledBlocks.W
    linarith only [h.increasing,abs_nonneg (dot (dot (χ ε r)) x)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₅ h₃ (abs_nonneg _) (by have := h.weight_nonneg; unfold FamCollar.weight; positivity))
    (mul_le_mul h₆ h₄ (abs_nonneg _) h.weight_nonneg)).trans_eq (by ring)

theorem log_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε, TiltBound.Valid ε → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ 1 →
      1/2 ≤ coeff ε r x ∧
      |deriv (coeff ε r) x / coeff ε r x| ≤ A * (x^3 * FamCollar.weight ε r x) := by
  obtain ⟨A,hA,h⟩ := first_bound
  refine ⟨2*A,by positivity,?_⟩
  intro ε he r hr x hx hx'
  have ht : regular x := ⟨hx,hx'.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hb : 1/2 ≤ coeff ε r x := by
    rw [Inward.coefficient ε r ht]
    exact RadialBlock.collar_lower hx.le hx' (he.2 r x hr hx).upper
  have hw : 0 ≤ FamCollar.weight ε r x := (he.2 r x hr hx).weight_nonneg
  have hb' : 0 < coeff ε r x := by linarith
  refine ⟨hb,?_⟩
  rw [(Inward.coeff_fit he.1 hr ht).2.1,abs_div,abs_of_pos hb',abs_mul,abs_neg,
    abs_of_pos (pow_pos hx 3),div_le_iff₀ hb']
  calc
    _ ≤ x^3 * (A * FamCollar.weight ε r x) :=
      mul_le_mul_of_nonneg_left (h ε he r hr x hx hx') (by positivity)
    _ = 2*A * (x^3 * FamCollar.weight ε r x) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

def rowConstant (A C : ℝ) := (A+A^2)*C

theorem axial_bounds {A C x z b d P Q R : ℝ} (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hb : 1/2 ≤ b) (hd : |d| ≤ A*z) (hP : |P| ≤ C) (hQ : |Q| ≤ C) (hR : |R| ≤ C) :
    |((2*d*P - x*d^2*P)/4)/b| ≤ rowConstant A C*z ∧
    |(d*Q/4)/Real.sqrt b| ≤ rowConstant A C*z ∧
    |(Q^2/b + R^2)/4| ≤ C^2 := by
  have hC := (abs_nonneg _).trans hP
  have hb' : 0 < b := by linarith
  have hs : 1/2 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb'.le).mpr (by linarith)
  have hs' := Real.sqrt_pos.mpr hb'
  have hh : d^2 ≤ 2*A^2*z := by
    calc
      _ = |d|^2 := (sq_abs _).symm
      _ ≤ (A*z)^2 := pow_le_pow_left₀ (abs_nonneg _) hd _
      _ = A^2*z*z := by ring
      _ ≤ A^2*z*2 := mul_le_mul_of_nonneg_left hz' (by positivity)
      _ = _ := by ring
  have hp : 0 ≤ rowConstant A C*z := by unfold rowConstant;positivity
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hb',div_le_iff₀ hb',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg (sq_nonneg d),abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*(A*z))*C+(1*(2*A^2*z))*C := by gcongr
      _ = rowConstant A C*z*(1/2)*4 := by unfold rowConstant;ring
      _ ≤ _ := by gcongr
  · rw [abs_div,abs_of_pos hs',div_le_iff₀ hs',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      div_le_iff₀ (by norm_num : (0:ℝ) < 4),abs_mul]
    calc
      _ ≤ A*z*C := by gcongr
      _ ≤ rowConstant A C*z*(1/2)*4 := by
        unfold rowConstant
        nlinarith only [show 0 ≤ A*z*C by positivity,show 0 ≤ A^2*z*C by positivity]
      _ ≤ _ := by gcongr
  · rw [abs_of_nonneg (by positivity : 0 ≤ (Q^2/b+R^2)/4)]
    have hq : Q^2/b ≤ 2*C^2 := by
      rw [div_le_iff₀ hb']
      calc
        _ = |Q|^2 := (sq_abs _).symm
        _ ≤ C^2 := by gcongr
        _ = 2*C^2*(1/2) := by ring
        _ ≤ _ := by gcongr
    have hr : R^2 ≤ C^2 := by rw [← sq_abs];gcongr
    linarith [sq_nonneg C]

end Twisted.Atlas.Moving.Radial
end


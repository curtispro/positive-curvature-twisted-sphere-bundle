import FamTiltBoundLeading
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

theorem shift_bound (h : Cutoff χ d e) (hw : 0 < W χ d e)
    (hn : Near η K U V k l) (i j : Fin 5) : |shift χ d e K U V k l i j| ≤ η := by
  have hη := (abs_nonneg _).trans hn.base
  have hχ : |χ| ≤ 1 := by rw [abs_of_nonneg h.nonneg]; exact h.upper
  have ha := square_shift (by norm_num) hn.small hn.base
  have hb := square_shift (by norm_num) hn.small hn.speed
  have hb' : |(k^2-2^2)*χ| ≤ (2*2+1)*η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχ).trans hb
  have hl : |l*χ/32| ≤ η := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith only [hη,hn.acc,mul_le_of_le_one_right (abs_nonneg l) hχ]
  have hz : |mz χ d e k| ≤ η := by
    unfold mz
    rw [abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith only [hη,mul_le_mul hn.speed (coupling h hw) (abs_nonneg _) hη]
  have h₂ : |m₂ χ K k| ≤ η := by
    unfold m₂
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    apply (abs_add_le _ _).trans
    exact (add_le_add ha hb').trans (by linarith only [hη])
  have h₃ : |m₃ χ K k| ≤ η := by
    unfold m₃
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    apply (abs_sub _ _).trans
    exact (add_le_add ha hb').trans (by linarith only [hη])
  have hd : |3*(K-4)/4| ≤ η := by
    rw [abs_div,abs_mul]; norm_num; linarith only [hn.base,hη]
  have hu : |U/4| ≤ η := by rw [abs_div]; norm_num; linarith only [hn.du,hη]
  have hv : |-V/4| ≤ η := by rw [abs_div,abs_neg]; norm_num; linarith only [hn.dv,hη]
  have hK := hn.base
  have h0 : |(0:ℝ)| ≤ η := by simpa using hη
  fin_cases i <;> fin_cases j <;> simp [shift] <;> assumption
end Twisted.TiltBound
end

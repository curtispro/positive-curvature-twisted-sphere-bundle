import FamTiltBoundShift
/-! Entrywise estimates before normalization. The pure, pure-mixed
and mixed errors of the cutoff correction are bounded respectively by
C x² W, C x³ W and C x⁴ W. No lower bound uniform in W is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

structure Remainders (C x w : ℝ) (P H : Mat) : Prop where
  connection_zero : ∀ i j, i = 4 ∨ j = 4 → P i j = 0
  connection : ∀ i j, i ≠ 4 → j ≠ 4 →
    |P i j| ≤ C*x^2*(axis x 1 i*axis x 1 j)
  correction : ∀ i j, |H i j| ≤ C*x^2*(w*(axis x 1 i*axis x 1 j))

def normalized (x w : ℝ) (E : Mat) : Mat :=
  Matrix.of fun i j => E i j / (axis x w i * axis x w j)

variable {w : ℝ} {P H : Mat}

theorem normalize (hx : 0 < x) (hw : 0 < w) (E : Mat) (v : Vec) :
    perturbation (normalized x w E) (scale x w v) = perturbation E v := by
  unfold perturbation
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [axis_scale,axis_scale,normalized,Matrix.of_apply]
  field_simp [(axis_pos hx hw i).ne',(axis_pos hx hw j).ne']

theorem cutoff_factor (hx : 0 < x) (hw : 0 < w) (hw' : w ≤ 2) (i j : Fin 5) :
    w*(axis x 1 i * axis x 1 j) ≤ 2*(axis x w i * axis x w j) := by
  have hs := Real.sqrt_pos.mpr hw
  have h (m : Fin 5) : Real.sqrt w * axis x 1 m ≤ Real.sqrt 2 * axis x w m := by
    by_cases he : m = 4
    · subst m
      have ht : 1 ≤ Real.sqrt (2:ℝ) := by norm_num
      simp [axis]
      nlinarith only [mul_le_mul_of_nonneg_right ht (mul_pos hx hs).le]
    · rw [axis_nonlast x w m he]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw') (axis_pos hx zero_lt_one m).le
  have ht := mul_le_mul (h i) (h j) (mul_pos hs (axis_pos hx zero_lt_one j)).le
    (mul_nonneg (Real.sqrt_nonneg _) (axis_pos hx hw i).le)
  rwa [mul_mul_mul_comm,mul_mul_mul_comm (Real.sqrt 2),← sq,← sq,
    Real.sq_sqrt hw.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ht

theorem Remainders.bound (h : Remainders C x w P H) (hx : 0 < x) (hw : 0 < w)
    (hw' : w ≤ 2) (hc : 0 ≤ C) (i j : Fin 5) :
    |normalized x w (P+H) i j| ≤ 3*C*x^2 := by
  have hp := mul_pos (axis_pos hx hw i) (axis_pos hx hw j)
  have hm : |P i j| ≤ C*x^2*(axis x w i*axis x w j) := by
    by_cases h4 : i = 4 ∨ j = 4
    · rw [h.connection_zero _ _ h4,abs_zero]; positivity
    obtain ⟨hi,hj⟩ := not_or.mp h4
    rw [axis_nonlast _ _ _ hi,axis_nonlast _ _ _ hj]
    exact h.connection i j hi hj
  rw [normalized,Matrix.of_apply,abs_div,abs_of_pos hp,div_le_iff₀ hp,Matrix.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hm ((h.correction i j).trans
    (mul_le_mul_of_nonneg_left (cutoff_factor hx hw hw' i j) (by positivity)))).trans_eq (by ring))

end Twisted.TiltBound
end

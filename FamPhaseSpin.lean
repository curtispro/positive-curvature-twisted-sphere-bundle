import FamPhase
import FamGlideBase

/-! Exact return phase bounds for the smooth cap on the spin sphere. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Real

theorem spin_energy (q : Label) (s : ℝ) :
    z (Hopf.rotate s q.val) ^ 2 + y (Hopf.rotate s q.val) ^ 2 + m q.val ^ 2 = 1 := by
  have h := unit (Hopf.spin s q)
  change z (Hopf.rotate s q.val) ^ 2 + W (Hopf.rotate s q.val) = 1 at h
  rw [W,m_spin,← add_assoc] at h
  exact h

private theorem drift_eq (a : ℝ) (q : Label) :
    (∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))) =
      ∫ t in (0:ℝ)..π, cap a (y (Hopf.rotate t q.val)^2 + m q.val^2) * m q.val /
        (y (Hopf.rotate t q.val)^2 + m q.val^2) := by
  apply intervalIntegral.integral_congr
  intro t _
  change m q.val * quotient a (W (Hopf.rotate t q.val)) = cap a (y (Hopf.rotate t q.val)^2 + m q.val^2) * m q.val / (y (Hopf.rotate t q.val)^2 + m q.val^2)
  rw [W,m_spin,quotient,← mul_div_assoc,mul_comm]

theorem abs_drift_le (a : ℝ) (q : Label) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| ≤ π := by
  rw [drift_eq]
  exact phase_abs_le (spin_energy q) (dz q.val) (dy q.val) (cap_smooth a 0).continuous
    (fun _ => smoothTransition.nonneg _) (fun _ => smoothTransition.le_one _)

variable {a : ℝ}

theorem abs_drift_lt (ha : 0 < a) (q : Label) (h : m q.val ^ 2 < a) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| < π := by
  rw [drift_eq]
  exact phase_abs_lt (spin_energy q) (dz q.val) (dy q.val) (cap_smooth a 0).continuous
    (fun _ => smoothTransition.nonneg _) (fun _ => smoothTransition.le_one _) (cap_lt ha h)

theorem abs_drift_plateau (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| = π := by
  have hm : m q.val ≠ 0 := by
    intro he
    rw [he] at h
    linarith
  rw [drift_eq]
  exact phase_abs_plateau hm (spin_energy q) (dz q.val) (dy q.val)
    (fun _ => smoothTransition.nonneg _) (fun _ hu => cap_one ha (h.trans hu.1))

theorem drift_plateau_pos (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2)
    (hm : 0 < m q.val) :
    (∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))) = π := by
  rw [drift_eq]
  exact phase_integral_plateau hm (spin_energy q) (dz q.val) (dy q.val)
    (fun _ hu => cap_one ha (h.trans hu.1))

theorem cap_on_plateau (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2) (t : ℝ) :
    cap a (W (Hopf.rotate t q.val)) = 1 := by
  rw [W,m_spin]
  exact cap_one ha (h.trans (le_add_of_nonneg_left (sq_nonneg _)))

end Twisted.Glide
end

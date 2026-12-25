import FamCocycle
import FamPhaseSpin
import FamReturnSolve

/-! Global return and sharp resonance for the deformed flow. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Return7 Real Topology Filter

def size (d : ℝ) := √(1/d)

theorem sq_size {d : ℝ} (hd : 0 < d) : size d ^ 2 = 1/d :=
  Real.sq_sqrt (by positivity)

theorem delta_eq (a p : ℝ) (q : Label) :
    δ a p q = 2 * p^2 * (∫ u in (0:ℝ)..π,
      m q.val * quotient a (W (Hopf.rotate u q.val))) := by
  unfold δ deltaExt bend elapsed
  rw [mul_assoc,← intervalIntegral.integral_const_mul]
  simp only [drift,track,mul_assoc,intervalIntegral.integral_const_mul]

theorem abs_delta (a : ℝ) {d : ℝ} (hd : 0 < d) (q : Label) :
    |δ a (size d) q| = (2/d) * |∫ u in (0:ℝ)..π,
      m q.val * quotient a (W (Hopf.rotate u q.val))| := by
  rw [delta_eq,sq_size hd,← mul_div_assoc,mul_one,abs_mul,abs_of_pos (by positivity : 0 < 2/d)]

theorem bound (a : ℝ) {d : ℝ} (hd : 0 < d) (q : Label) :
    |δ a (size d) q| ≤ 2*π/d := by
  rw [abs_delta a hd, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (abs_drift_le a q) (by positivity)

variable {a d : ℝ}
theorem returns (ha : 0 < a) (hd : 5 ≤ d) :
    Return (flow a (size d)) (τ a (size d)) (δ a (size d)) d :=
  ⟨start _ _,flow_add ha _,fixed_continuous ha _,period _ _,invariant ha _,
   bound a (by linarith),hd,turn _ _⟩

theorem plateau_time (ha : 0 < a) (hd : 0 < d)
    (q : Label) (h : a ≤ roundClairaut q ^ 2) :
    τ a (size d) q = π*(1+1/d) := by
  unfold τ tauExt Clock.time elapsed
  simp only [clock,track,cap_on_plateau ha q h,sq_size hd,mul_one]
  simp [intervalIntegral.integral_const,mul_add]

theorem resonance (ha : 0 < a) {ℓ : ℕ} (hℓ : 0 < ℓ) (q : Label) :
    multiplier ℓ (δ a (size ℓ) q) = 1 ↔ a ≤ roundClairaut q ^ 2 := by
  have hd : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  constructor
  · intro h
    by_contra! he
    apply high_ne hℓ (δ:=δ a (size ℓ) q) _ (sub_eq_zero.mpr h)
    rw [abs_delta a hd,← div_mul_eq_mul_div]
    exact mul_lt_mul_of_pos_left (abs_drift_lt ha q he) (by positivity)
  · intro h
    apply high_resonance hℓ
    rw [abs_delta a hd,abs_drift_plateau ha q h,div_mul_eq_mul_div]

end Twisted.Glide
end

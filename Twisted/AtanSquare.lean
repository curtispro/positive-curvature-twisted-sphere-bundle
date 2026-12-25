import Twisted.SmoothAverage

/-!
# Squared depth through the zero section

Writing arctan r as r times a smooth function of r² removes the
apparent square-root singularity in the squared distance to the core.
A bump near -1 extends the integral kernel smoothly to all real inputs.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted.Hopf

open Filter Topology

private def poleBump : ContDiffBump (-1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private def extendedInv (u : ℝ) : ℝ :=
  (1+u) / ((1+u)^2 + poleBump u)

private theorem extendedInv_smooth (n : ℕ) : ContDiff ℝ n extendedInv := by
  have h : ContDiff ℝ n (fun u : ℝ => 1+u) := contDiff_const.add contDiff_id
  have hb : ContDiff ℝ n (fun u => poleBump u) :=
    contDiff_infty.mp (poleBump.contDiff (n := ⊤)) n
  apply h.div ((h.pow 2).add hb)
  intro u
  by_cases hz : 1+u = 0
  · have he : u = -1 := by linarith
    have hone : poleBump (-1) = 1 := by
      apply poleBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_self]
      exact poleBump.rIn_pos.le
    simp [he,hone]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) poleBump.nonneg).ne'

private theorem extendedInv_eq {u : ℝ} (hu : 0 ≤ u) : extendedInv u = (1+u)⁻¹ := by
  have hz : poleBump u = 0 := by
    apply poleBump.zero_of_le_dist
    rw [Real.dist_eq]
    change (1:ℝ)/2 ≤ _
    exact le_trans (by linarith only [hu]) (le_abs_self _)
  unfold extendedInv
  rw [hz, add_zero]
  have hp : 0 < 1+u := by positivity
  field_simp

/-- Smooth extension of arctan(√u)/√u to u=0 and negative inputs. -/
def atanFactor (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, extendedInv (u*t^2)

theorem atanFactor_zero : atanFactor 0 = 1 := by
  simp [atanFactor, extendedInv_eq le_rfl]

theorem atanFactor_smooth (n : ℕ) : ContDiff ℝ n atanFactor := by
  apply smooth_label_integral 0 1 n
    (F := fun p : ℝ × ℝ => extendedInv (p.2*p.1^2))
  intro k
  exact (extendedInv_smooth k).comp (contDiff_snd.mul (contDiff_fst.pow 2))

theorem arctan_factor (r : ℝ) : Real.arctan r = r * atanFactor (r^2) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun x : ℝ => (1+x^2)⁻¹) r
  rw [mul_zero, mul_one, integral_inv_one_add_sq, Real.arctan_zero, sub_zero,
    smul_eq_mul] at h
  rw [← h]
  apply congrArg (fun y : ℝ => r*y)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_pow, extendedInv_eq (mul_nonneg (sq_nonneg r) (sq_nonneg t))]

theorem atanSquare_eq {u : ℝ} (hu : 0 ≤ u) :
    (2 * Real.arctan (Real.sqrt u))^2 = 4*u*(atanFactor u)^2 := by
  rw [arctan_factor, Real.sq_sqrt hu, mul_pow, mul_pow, Real.sq_sqrt hu]
  ring

theorem contDiffAt_atanSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ n f p)
    (h : ∀ᶠ x in 𝓝 p, 0 ≤ f x) :
    ContDiffAt ℝ n (fun x => (2 * Real.arctan (Real.sqrt (f x)))^2) p := by
  have hg : ContDiffAt ℝ n (fun x => 4*f x*(atanFactor (f x))^2) p :=
    (contDiffAt_const.mul hf).mul (((atanFactor_smooth n).contDiffAt.comp p hf).pow 2)
  exact hg.congr_of_eventuallyEq (h.mono fun _ hx => atanSquare_eq hx)

end Twisted.Hopf
end

import FamCollarProfile

/-! The radial entries for the flattened square-root profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.FamCollar
open Filter Topology
open Twisted.Profile (dot)
open RadialBlock (collar)

variable {x : ℝ} {χ : ℝ → ℝ}

def f (χ : ℝ → ℝ) (x : ℝ) := Real.sqrt (collar χ x)
def rate (χ : ℝ → ℝ) (x : ℝ) := deriv (f χ) x / f χ x
def rad (χ : ℝ → ℝ) (x : ℝ) := -deriv (deriv (f χ)) x / f χ x

def first (χ : ℝ → ℝ) (x : ℝ) :=
  (4*χ x + dot χ x)*Δ x + χ x*dot Δ x
def second (χ : ℝ → ℝ) (x : ℝ) :=
  (12*χ x + 7*dot χ x + dot (dot χ) x)*Δ x +
    (7*χ x + 2*dot χ x)*dot Δ x + χ x*dot (dot Δ) x

theorem collar_eq (χ : ℝ → ℝ) (x : ℝ) : collar χ x = secondSq x (χ x) := by
  rw [collar,deficit_factor,secondSq]

theorem f_pos (hu : 0 < collar χ x) : 0 < f χ x := Real.sqrt_pos.mpr hu
theorem f_sq (hu : 0 < collar χ x) : f χ x ^ 2 = collar χ x := Real.sq_sqrt hu.le

theorem collar_first (hχ : DifferentiableAt ℝ χ x) :
    HasDerivAt (collar χ) (-(x^3) * first χ x) x := by
  have he : collar χ = fun y => 1 - y^4 * Δ y * χ y := funext (collar_eq χ)
  rw [he]
  have hd := (Δ_analytic x).differentiableAt.hasDerivAt
  apply (((((hasDerivAt_id' x).fun_pow 4).mul hd).mul hχ.hasDerivAt).const_sub 1).congr_deriv
  unfold first dot
  norm_num
  ring

theorem collar_second (hx : 0 < x) (hχ : ∀ y, 0 < y → DifferentiableAt ℝ χ y)
    (hdχ : DifferentiableAt ℝ (dot χ) x) :
    HasDerivAt (deriv (collar χ)) (-(x^2) * second χ x) x := by
  have he : deriv (collar χ) =ᶠ[𝓝 x] fun y => -(y^3) * first χ y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (collar_first (hχ y hy)).deriv
  have h := (hχ x hx).hasDerivAt
  have hΔ := (Δ_analytic x).differentiableAt.hasDerivAt
  have hdΔ := (dotΔ_analytic x).differentiableAt.hasDerivAt
  have hf := ((((h.const_mul 4).add hdχ.hasDerivAt).mul hΔ).add (h.mul hdΔ))
  apply (((((hasDerivAt_id' x).fun_pow 3).neg.mul hf).congr_of_eventuallyEq he)).congr_deriv
  unfold second dot
  norm_num
  ring

theorem f_first (hu : 0 < collar χ x) (hχ : DifferentiableAt ℝ χ x) :
    HasDerivAt (f χ) (deriv (collar χ) x / (2*f χ x)) x :=
  (collar_first hχ).differentiableAt.hasDerivAt.sqrt hu.ne'

theorem f_second (hx : 0 < x) (hu : 0 < collar χ x)
    (hχ : ∀ y, 0 < y → DifferentiableAt ℝ χ y) (hdχ : DifferentiableAt ℝ (dot χ) x) :
    HasDerivAt (deriv (f χ))
      ((-(x^2) * second χ x * (2*f χ x) -
        deriv (collar χ) x * (2*(deriv (collar χ) x / (2*f χ x)))) / (2*f χ x)^2) x := by
  have he : deriv (f χ) =ᶠ[𝓝 x] fun y => deriv (collar χ) y / (2*f χ y) := by
    have hcont := (collar_first (hχ x hx)).continuousAt
    filter_upwards [Ioi_mem_nhds hx, hcont.eventually (lt_mem_nhds hu)] with y hy hu'
    exact (f_first hu' (hχ y hy)).deriv
  have hf := f_pos hu
  exact ((collar_second hx hχ hdχ).div ((f_first hu (hχ x hx)).const_mul 2)
    (by dsimp; positivity)).congr_of_eventuallyEq he

theorem rate_eq (hu : 0 < collar χ x) (hχ : DifferentiableAt ℝ χ x) :
    rate χ x = -(x^3) * (first χ x * (secondSq x (χ x))⁻¹ / 2) := by
  rw [rate,(f_first hu hχ).deriv,(collar_first hχ).deriv,← collar_eq,← f_sq hu]
  have hf := f_pos hu
  field_simp

theorem rad_eq (hx : 0 < x) (hu : 0 < collar χ x)
    (hχ : ∀ y, 0 < y → DifferentiableAt ℝ χ y) (hdχ : DifferentiableAt ℝ (dot χ) x) :
    rad χ x = x^2 * (second χ x * (secondSq x (χ x))⁻¹ / 2 +
      x^4 * (first χ x * (secondSq x (χ x))⁻¹ / 2)^2) := by
  rw [rad,(f_second hx hu hχ hdχ).deriv,(collar_first (hχ x hx)).deriv,
    ← collar_eq,← f_sq hu]
  have hf := f_pos hu
  field_simp
  ring

end Twisted.FamCollar
end

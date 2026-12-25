import FamRayDen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}
open scoped ContDiff
open FamCollar PolarCalculation
open Background (fSquared)
open Metric10 (coeff coeff_pos fs_pos)
variable {ε r : ℝ}

theorem fs_eq (hx : regular x) : fSquared x = x^2*unitSq x :=
  (f₁_orbit hx).symm.trans (unitSq_eq hx)

theorem fs_one (hx : regular x) : deriv fSquared x = 2 * f₁ x * deriv f₁ x := by
  have he : fSquared =ᶠ[𝓝 x] fun y => (f₁ y)^2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (f₁_orbit hy).symm
  rw [he.deriv_eq,((f₁_derivative hx).differentiableAt.hasDerivAt.fun_pow 2).deriv]
  norm_num

theorem fs_two (hx : regular x) :
    deriv (deriv fSquared) x = 2*(deriv f₁ x)^2 + 2 * f₁ x * deriv (deriv f₁) x := by
  have he : deriv fSquared =ᶠ[𝓝 x] fun y => 2 * f₁ y * deriv f₁ y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using fs_one hy
  rw [he.deriv_eq,(((f₁_derivative hx).differentiableAt.hasDerivAt.const_mul 2).fun_mul
    (f₁_second hx).differentiableAt.hasDerivAt).deriv]
  ring

theorem fs_fit (hx : regular x) :
    deriv fSquared x = 2*x*unitSq x*slope x ∧
    deriv (deriv fSquared) x = 2*unitSq x*(slope x)^2 - 2*x^2*unitSq x*radiusCurv x := by
  have hu : unitSq x = f₁ x ^ 2 / x^2 := by rw [unitSq_eq hx]; field_simp [hx.1.ne']
  rw [fs_one hx,fs_two hx,hu,← slope_eq hx,← radiusCurv_eq hx,rate₁,rad₁]
  have hp := f₁_pos hx
  have hx' := hx.1
  constructor <;> field_simp
  ring

theorem coefficient (ε r : ℝ) (hx : regular x) :
    coeff ε r x = RadialBlock.collar (FamCollar.χ ε r) x := by
  rw [Metric10.coeff,FamCollar.χ,Twisted.Profile.extend_pos _ _ _ hx.1,RoundAtlas.right_squared ε r hx]
  exact Real.sq_sqrt (positive_square ε r hx).le

theorem coeff_fit (he : 0 < ε) (hr : 0 < r) (hx : regular x) :
    coeff ε r x = secondSq x (FamCollar.χ ε r x) ∧
    deriv (coeff ε r) x = -(x^3) * FamCollar.first (FamCollar.χ ε r) x ∧
    deriv (deriv (coeff ε r)) x = -(x^2) * FamCollar.second (FamCollar.χ ε r) x := by
  have h : coeff ε r =ᶠ[𝓝 x] RadialBlock.collar (FamCollar.χ ε r) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using coefficient _ _ hy
  have hy := χ_smooth he hr
  have hd : ContDiff ℝ ∞ (dot (FamCollar.χ ε r)) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp hy).2
  have hd' := hy.differentiable (by simp)
  exact ⟨h.eq_of_nhds.trans (collar_eq _ _),h.deriv_eq.trans (collar_first (hd' x)).deriv,
    h.deriv.deriv_eq.trans (collar_second hx.1 (fun y _ => hd' y)
      (hd.differentiable (by simp) x)).deriv⟩

end Twisted.Inward
end

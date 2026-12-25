import FamCollarDerivative

/-! Reduction of the actual cyclic expressions in inward coordinates to
the normalized profile map in Section4. The off-diagonal entries here
are Cᵢ − C₃ in the orientation used in the collar estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Twisted.FamCollar
open PolarCalculation ScaledBlocks
open ScaledBlocks.Profile (assemble entries params)
open Twisted.Profile (dot)
open RadialBlock (collar)

def cyclic (u v p q r s : ℝ) : Blocks :=
  let d := u/v
  let e := v/u
  let j := 1/(u*v)
  let L := e+j-d
  let M := j+d-e
  let N := d+e-j
  let C := -M*p-L*q
  ⟨2*d*L-M*N, 2*d*p-N*q-C, r,
   2*e*M-N*L, 2*e*q-N*p-C, s,
   2*j*N-L*M-p*q⟩

def actual (χ : ℝ → ℝ) (x : ℝ) : Blocks :=
  cyclic (f₁ x) (f χ x) (rate₁ x) (rate χ x) (rad₁ x) (rad χ x)

def rational (u v J p q r s : ℝ) : Blocks :=
  let a := 1-v
  ⟨(4*u-2*u*a-3*u^2+a^2)*J^2,
    ((3*u+a)*p+2*(1-u)*q)*J, r,
    (u^2+4*a-2*a*u-3*a^2)*J^2,
    (2*a*p+(3*v+1-u)*q)*J, s,
    ((u+a)^2-4*a)*J^2-p*q⟩

theorem rational_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p q r s : ℝ) :
    cyclic u v p q r s = rational (u^2) (v^2) (u*v)⁻¹ p q r s := by
  unfold cyclic rational
  dsimp only
  congr 1 <;> field_simp <;> ring

theorem normalized_eq {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (U h D D₁ D₂ J τ r c d e : ℝ) :
    assemble x w (entries ![w,c/w,d/w,e/w] ![x^2,U,h,D,D₁,D₂,J,τ,r]) =
    rational (x^2*U) (1-x^4*D*c) (J/x) (h/x)
      (-(x^3) * (((4*c+d)*D+c*D₁)*τ/2)) r
      (x^2 * (((12*c+7*d+e)*D+(7*c+2*d)*D₁+c*D₂)*τ/2 +
        x^4 * (((4*c+d)*D+c*D₁)*τ/2)^2)) := by
  simp [assemble,entries,rational]
  field_simp
  ring_nf
  simp

theorem inverse_eq {x : ℝ} {χ : ℝ → ℝ} (hx : regular x) :
    (f₁ x * f χ x)⁻¹ =
    (Real.sqrt (unitSq x) * Real.sqrt (secondSq x (χ x)))⁻¹ / x := by
  have hf := f₁_pos hx
  have h₀ := hx.1
  have he : f₁ x = x * Real.sqrt (unitSq x) := by
    calc
      _ = Real.sqrt (f₁ x ^ 2) := (Real.sqrt_sq hf.le).symm
      _ = _ := by rw [unitSq_eq hx,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h₀.le]
  rw [he,f,collar_eq,mul_assoc,mul_inv_rev,div_eq_mul_inv]

theorem actual_eq {x : ℝ} {χ : ℝ → ℝ} (hx : regular x) (hu : 0 < collar χ x)
    (hχ : ∀ y, 0 < y → DifferentiableAt ℝ χ y) (hdχ : DifferentiableAt ℝ (dot χ) x)
    (hw : 0 < W (χ x) (dot χ x) (dot (dot χ) x)) :
    actual χ x =
      assemble x (W (χ x) (dot χ x) (dot (dot χ) x))
        (entries (params (χ x) (dot χ x) (dot (dot χ) x)) (inputs x (χ x))) := by
  have hs : rate₁ x = slope x / x := by
    rw [← slope_eq hx,mul_div_cancel_left₀ _ hx.1.ne']
  rw [actual,rational_eq (f₁_pos hx) (f_pos hu),unitSq_eq hx,f_sq hu,collar_eq,
    inverse_eq hx,hs,rate_eq hu (hχ x hx.1),rad_eq hx.1 hu hχ hdχ,radiusCurv_eq hx]
  exact (normalized_eq hx.1 hw (unitSq x) (slope x) (Δ x) (dot Δ x)
    (dot (dot Δ) x) (Real.sqrt (unitSq x) * Real.sqrt (secondSq x (χ x)))⁻¹
    (secondSq x (χ x))⁻¹ (radiusCurv x) (χ x) (dot χ x) (dot (dot χ) x)).symm

end Twisted.FamCollar
end

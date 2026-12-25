import FamRayActual
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}
open FamCollar PolarCalculation
open Background (fSquared)
open Metric10 (coeff coeff_pos fs_pos)
variable {ε r : ℝ}

local notation "w₀" => (FamCollar.weight ε r x)
local notation "c₀" => (Metric10.coeff ε r x)

theorem table_eq (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) :
    (radialJet ε r x o m₁ m₂).table =
      mulMat (factors (Real.sqrt (fSquared x)) (Real.sqrt c₀) * axis x w₀)
        (normalized ε r x o) := by
  have hv := coeff_pos ε r hx
  have hu : 0 < unitSq x := by
    have h := fs_pos hx
    rw [fs_eq hx] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hh := fit he hr hx hw o m₁ m₂
  have step := Point.Fits.table_eq (s:=Real.sqrt (unitSq x)) (v:=Real.sqrt c₀)
    (q:=Real.sqrt w₀) (L:=slope x) (R:=radiusCurv x)
    (α:=FamCollar.χ ε r x / w₀ * Δ x)
    (η:=FamCollar.first (FamCollar.χ ε r) x / (2*w₀*c₀))
    (γ:=FamCollar.second (FamCollar.χ ε r) x / (2*w₀*c₀))
    (a:=radialJet ε r x o m₁ m₂)
    (by rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,Real.sq_sqrt hw.le]; exact hh)
    hx.1 (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,Real.sq_sqrt hw.le] at step
  rw [simplified he hr hx hw,fs_eq hx,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx.1.le]
  exact step

theorem shifted_eq (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) (i j : Fin 5) (hij : i ≤ j) :
    (radialJet ε r x o m₁ m₂).shifted i j =
      mulMat (factors (Real.sqrt (fSquared x)) (Real.sqrt c₀) * axis x w₀)
        (normalized ε r x o) i j :=
  ((radialJet ε r x o m₁ m₂).upper (fs_pos hx) (coeff_pos ε r hx) _ _ hij).trans
    (by rw [table_eq he hr hx hw])

end Twisted.Inward
end

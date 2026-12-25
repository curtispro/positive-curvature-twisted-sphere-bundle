import FamRayProfile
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

local notation "cut" => (FamCollar.χ ε r)
local notation "w₀" => (FamCollar.weight ε r x)
local notation "c₀" => (Metric10.coeff ε r x)
local notation "Δ₀" => (Δ x)
local notation "α₀" => (cut x / w₀ * Δ x)
local notation "η₀" => (FamCollar.first cut x / (2*w₀*c₀))
local notation "γ₀" => (FamCollar.second cut x / (2*w₀*c₀))

def radialJet (ε r x : ℝ) (o : Angular) (m₁ m₂ : ℝ) : Point :=
  ⟨fSquared x,deriv fSquared x,deriv (deriv fSquared) x,
    Metric10.coeff ε r x,deriv (Metric10.coeff ε r) x,deriv (deriv (Metric10.coeff ε r)) x,o,m₁,m₂⟩

theorem fit (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) :
    (radialJet ε r x o m₁ m₂).Fits x (unitSq x) (slope x) (radiusCurv x) w₀
      α₀ η₀ γ₀ c₀ := by
  have hc := coeff_pos ε r hx
  obtain ⟨h₁,h₂,h₃⟩ := coeff_fit he hr hx
  refine ⟨fs_eq hx,(fs_fit hx).1,(fs_fit hx).2,rfl,h₂.trans ?_,h₃.trans ?_,?_⟩
  · field_simp
  · field_simp
  · rw [h₁,secondSq]
    field_simp
    ring

def normalized (ε r x : ℝ) (o : Angular) :=
  mat (params ((FamCollar.χ ε r) x) (dot (FamCollar.χ ε r) x) (dot (dot (FamCollar.χ ε r)) x)) (inputs x ((FamCollar.χ ε r) x)) o

theorem simplified (he : 0 < ε) (hr : 0 < r) (hx : regular x) (hw : 0 < w₀) (o : Angular) :
    normalized ε r x o =
    simpler (x^2) (unitSq x) (slope x) (radiusCurv x) w₀ α₀ η₀ γ₀ c₀
      (Real.sqrt (unitSq x)*Real.sqrt c₀)⁻¹ (Real.sqrt c₀) (Real.sqrt w₀) o := by
  have hc := coeff_pos ε r hx
  have h₁ := (coeff_fit he hr hx).1
  have h₂ : 1 - (x^2)^2 * w₀ * α₀ = c₀ := by
    rw [h₁,secondSq]; field_simp
  have h₃ : ((4*(cut x / w₀)+dot cut x / w₀)*Δ x + cut x / w₀ * dot Δ x)*c₀⁻¹/2 = η₀ := by
    unfold FamCollar.first
    field_simp
  have h₄ : ((12*(cut x / w₀)+7*(dot cut x / w₀)+dot (dot cut) x / w₀)*Δ x +
      (7*(cut x / w₀)+2*(dot cut x / w₀))*dot Δ x+(cut x / w₀)*dot (dot Δ) x)*c₀⁻¹/2 = γ₀ := by
    unfold FamCollar.second
    field_simp
  change mat ![w₀,cut x / w₀,dot cut x / w₀,dot (dot cut) x / w₀] _ _ = _
  simp only [mat,inputs,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
    simpler,← h₁,h₂,h₃,h₄,Real.sqrt_inv]

end Twisted.Inward
end

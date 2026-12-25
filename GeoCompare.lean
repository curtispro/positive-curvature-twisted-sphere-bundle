import GeoCost
import GeoTransport
import GeoInstance
import GeoBare

/-! The pointwise comparison, before angular averaging. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open PolarCalculation

variable {t : ℝ}

theorem scaledArea (ht : regular t) (q : Label) (z : Slice) :
    4 * f₁ t ^ 2 * f₂ t ^ 2 * areaTerm ht q z =
    f₁ t ^ 2 * f₂ t ^ 2 * atR ht q (intrinsic z) +
    f₂ t ^ 2 * (atR ht q (ba z)^2 - atR ht q (aa z) * atR ht q (ca z)) +
    f₁ t ^ 2 * (atR ht q (bb z)^2 - atR ht q (ab z) * atR ht q (cb z)) := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  unfold areaTerm
  dsimp only
  field_simp

namespace Change
theorem intrinsic_zero (h : Change) : intrinsic h.gauged = 0 := by
  simp only [intrinsic,gauged,bare,D_zero,U_zero]
  ring

namespace MathAt
variable {h : Change} {ht : regular t} {q : Label} (hc : h.MathAt ht q)
include hc

theorem area_diff :
    areaTerm ht q h.raw - areaTerm ht q h.gauged + atR ht q h.twiceL / 4 =
      (-f₁ t * atR ht q h.m) * (E1 ht q h.raw + E1 ht q h.gauged) +
      (f₂ t * atR ht q (D h.d)) * (G2 ht q h.raw + G2 ht q h.gauged) +
      (-f₂ t * atR ht q h.n) * (E2 ht q h.raw + E2 ht q h.gauged) +
      (-f₁ t * atR ht q (D h.c)) * (-G1 ht q h.raw + -G1 ht q h.gauged) := by
  have H := congrArg (atR ht q) h.transport
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,h.sumE1_scale ht q hc.P hc.Q hc.DP,
    h.sumE2_scale ht q hc.P hc.Q hc.DQ,h.sumG1_scale ht q hc.P hc.Q hc.DP,
    h.sumG2_scale ht q hc.P hc.Q hc.DQ,hc.P,hc.Q] at H
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  apply mul_left_cancel₀ (show 4*f₁ t ^2*f₂ t ^2 ≠ 0 by positivity)
  rw [mul_add,mul_sub,scaledArea,scaledArea,h.aa_zero,h.ab_zero,h.intrinsic_zero,map_zero]
  linear_combination H

theorem compare :
    reduced ht q h.raw = reduced ht q h.gauged - atR ht q h.twiceL / 4 := by
  have a := cost_diff (det₁_pos ht) hc.E1_shift hc.G2_shift
  have b := cost_diff (det₂_pos ht) hc.E2_shift hc.negG1_shift
  unfold reduced graphMin
  linear_combination hc.area_diff - a - b

end MathAt
end Change

theorem physical_compare (δ : ℝ) (ht : regular t) (q : Label) :
    reduced ht q (physical δ) = gaugeQ δ t q := by
  have hc := (actual_mathAt δ ht q).compare
  rw [actual_raw, actual_gauged, bare_eq, actual_L] at hc
  rw [hc, gaugeQ]
  ring

/-- Minimize the raw four-variable graph jet. The value assigned at a
singular orbit is immaterial for the radial integrals. -/
def geomQ (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun t q => if ht : regular t then reduced ht q (physical δ) else 0

theorem geomQ_eq (δ : ℝ) (ht : regular t) (q : Label) :
    geomQ δ t q = reduced ht q (physical δ) := by
  unfold geomQ
  rw [dif_pos ht]

theorem geomQ_gauge (δ : ℝ) (ht : regular t) (q : Label) :
    geomQ δ t q = gaugeQ δ t q := (geomQ_eq δ ht q).trans (physical_compare δ ht q)

def physicalJet (δ : ℝ) (ht : regular t) (q : Label) :=
  graphJet t (areaTerm ht q (physical δ)) (E1 ht q (physical δ))
    (E2 ht q (physical δ)) (G1 ht q (physical δ)) (G2 ht q (physical δ))

theorem geomQ_minimum (δ : ℝ) (ht : regular t) (q : Label) :
    (∀ ξ₁ ξ₂ η₁ η₂, geomQ δ t q ≤ physicalJet δ ht q ξ₁ ξ₂ η₁ η₂) ∧
    (∃ ξ₁ ξ₂ η₁ η₂, physicalJet δ ht q ξ₁ ξ₂ η₁ η₂ = geomQ δ t q) := by
  rw [geomQ_eq δ ht]
  exact graph_minimum t ht _ _ _ _ _

end Twisted.Geo
end

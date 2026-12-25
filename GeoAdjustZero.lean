import GeoAdjust
import GeoStrict
import GeoNormal

/-!
# Positivity of the rescaled form at zero

At zero the Gram penalty only acts on the flat coordinate. The remaining
five coordinates split into the four tilt directions, measured in the unit
frame, and the strictly positive normal direction, in the original frame.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Geo.Koszul
open PolarCalculation

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem gram_rest_zero (z : Six) :
    sixSquare (restScale 0 z) (gramCurv (atMat ht q back)) = (z 0)^2 := by
  simp [sixSquare,sixEval,restScale,gramCurv,atMat,back,sq]

theorem scaledForm_zero (v : Slice) (n : Fin 3 → R) (c : ℝ) (z : Six) :
    scaledForm ht q (variation v n) c 0 z =
    leading t (areaTerm ht q v) (E1 ht q v) (E2 ht q v) (G1 ht q v) (G2 ht q v)
      (z 0) (f₁ t * z 3) (f₂ t * z 4) (f₁ t * z 1) (f₂ t * z 2) +
        curvature ht q back 2 3 2 3 * (z 5)^2 - c * (z 0)^2 := by
  have hf := (f₁_pos ht).ne'
  have hg := (f₂_pos ht).ne'
  rw [scaledForm,flat_value,(div_eq_iff hf).mp (E1_value ht q v n),
    (div_eq_iff hg).mp (E2_value ht q v n),(div_eq_iff hf).mp (G1_value ht q v n),
    (div_eq_iff hg).mp (G2_value ht q v n),family_zero,adjust,gram_rest_zero]
  simp [leading,sixSquare,sixEval,flatScale,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,back_0223,back_0323,back_2123,back_3123,
    back_2302,back_2303,back_2321,back_2331]
  ring

theorem scaledForm_pos (δ : ℝ) (n : Fin 3 → R) (c : ℝ) (hc : c < geomQ δ t q)
    (z : Six) (hz : 0 < ‖z‖) :
    0 < scaledForm ht q (variation (physical δ) n) c 0 z := by
  rw [scaledForm_zero]
  rw [geomQ_eq δ ht q,reduced] at hc
  refine leading_pos t ht _ _ _ _ _ c _ hc (back_2323_pos ht q) _ _ _ _ _ _ ?_
  rintro ⟨h₀,h₃,h₄,h₁,h₂,h₅⟩
  have hf := (f₁_pos ht).ne'
  have hg := (f₂_pos ht).ne'
  rw [mul_eq_zero_iff_left hf] at h₁ h₃
  rw [mul_eq_zero_iff_left hg] at h₂ h₄
  apply (norm_pos_iff.mp hz)
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅]

end Twisted.Geo.Koszul
end

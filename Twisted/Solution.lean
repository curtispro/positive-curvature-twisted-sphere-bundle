import FamRayConclusion
import Twisted.Intrinsic

/-! The closed results. Both use the definitions in Target and Standard. -/
set_option autoImplicit false
namespace Twisted

theorem positiveSectionalCurvature : Atlas.StandardTarget := Inward.existence

open Atlas

theorem positiveSectionalCurvature_intrinsic :
    ∃ G : SmoothMetric, ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u,v] →
      0 < areaSquared (metricCoeffs G) c p u v ∧
      0 < sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c p u v :=
  Atlas.StandardTarget.intrinsic positiveSectionalCurvature

end Twisted

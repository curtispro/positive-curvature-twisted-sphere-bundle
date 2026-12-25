import TangentSectional

/-! All intrinsic tangent vectors of the quotient metric are covered,
    with the same curvature in every chart containing the point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

theorem StandardTarget.tangent (ht : StandardTarget) :
    ∃ G : SmoothMetric, IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) ∧
      ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧ 0 < tangentCurvature G x u v u v ∧
        0 < tangentSectional G x u v := by
  obtain ⟨g,hs,hc,hp,hpos⟩ := ht
  have hg := metric_of_standard_coefficients hs hc hp
  let G := hg.smoothMetric
  have he : metricCoeffs G = g := hg.coeffs_eq
  have hm : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) := by
    rw [he]
    exact hg
  refine ⟨G,hm,?_⟩
  intro x u v huv
  have hx : x ∈ (patch x.out.1).source := mem_chart_source X x
  have h₁ : 0 < tangentGram G x u v ∧ 0 < tangentSectional G x u v := by
    rw [tangentGram_in_chart G hx,tangentSectional_in_chart G hm hx,he]
    exact hpos _ _ _ _ (tangentCoordinates_independent hx huv)
  refine ⟨h₁.1,?_,h₁.2⟩
  have h₂ := (lt_div_iff₀ h₁.1).mp h₁.2
  exact (zero_mul _).symm.trans_lt h₂

end Twisted.Atlas

namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- A smooth Riemannian metric on the quotient with positive sectional
    curvature on every pair of independent tangent vectors. -/
theorem positiveSectionalCurvature_tangent :
    ∃ G : SmoothMetric, ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x),
      LinearIndependent ℝ ![u,v] →
      0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
      0 < tangentCurvature G x u v u v ∧ 0 < tangentSectional G x u v := by
  obtain ⟨G,_,h⟩ := positiveSectionalCurvature.tangent
  exact ⟨G,h⟩

/-- The sectional curvature of each tangent plane can be obtained by
    differentiating any chart through the point and using the coefficients
    recovered from the metric by the inverse parameterization. -/
theorem positiveSectionalCurvature_everyChart :
    ∃ G : SmoothMetric, ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
      0 < tangentSectional G x u v ∧
      ∀ c : Chart, x ∈ (patch c).source →
        tangentSectional G x u v =
        sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c (patch c x)
          (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x u)
          (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x v) := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  refine ⟨G,fun x u v huv => ⟨(h x u v huv).2.2,?_⟩⟩
  intro c hc
  rw [tangentSectional_in_chart G hg hc,tangentCoordinates_apply,tangentCoordinates_apply]

end Twisted
end

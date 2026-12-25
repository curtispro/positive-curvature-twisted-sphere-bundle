import TangentPositive
import ConnectionCurvature

/-! # The closed sectional-curvature theorem on the quotient
The same metric works at every point. In every applicable chart the
sectional curvature of a tangent plane is the normalized commutator
of iterated covariant derivatives for its unique Levi-Civita symbols.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

theorem positiveSectionalCurvature_leviCivita :
    ∃ G : SmoothMetric,
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (metricCoeffs G) c A) ∧
      ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧ 0 < tangentSectional G x u v ∧
        ∀ (c : Chart) (hx : x ∈ (patch c).source) (A : LC.Symbols),
          LC.LeviCivita (metricCoeffs G) c A →
          tangentSectional G x u v =
            LC.sectional (metricCoeffs G) c A (patch c x)
              (tangentCoordinates hx u) (tangentCoordinates hx v) := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  refine ⟨G, fun c => ⟨_, LC.canonical hg c, fun _ ha => LC.unique hg ha⟩, ?_⟩
  intro x u v huv
  obtain ⟨harea,_,hsec⟩ := h x u v huv
  refine ⟨harea,hsec,?_⟩
  intro c hx A ha
  rw [tangentSectional_in_chart G hg hx, LC.section_eq hg ha]

end Twisted
end

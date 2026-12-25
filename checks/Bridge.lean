import SumPositive

/-! An independent check of the interpretation of the curvature operator on the connected sum.
For the pulled-back metric and any valid ruled-surface chart, the derivative of the chart
on the connected sum takes sumRiemann to the commutator for the Levi-Civita symbols of
that metric in this chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048
noncomputable section
namespace ReleaseSanity
open Twisted Twisted.Atlas Twisted.Incidence Twisted.Incidence.SumModel
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth sum_smooth surface_smooth

def coordinates (c : Chart) : ConnectedSum → X := (patch c) ∘ twistedDiffeomorph

lemma coords_deriv (x : ConnectedSum) (c : Chart) (hx : twistedDiffeomorph x ∈ (patch c).source)
    (u : STang x) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (coordinates c) x u = tangentCoordinates hx (differential x u) := by
  have hs : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch c) (twistedDiffeomorph x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)) hx
  rw [coordinates, mfderiv_comp x (hs.mdifferentiableAt (by simp))
     (twistedDiffeomorph.contMDiff.mdifferentiable (by simp) _), tangentCoordinates_apply]
  rfl

theorem allCharts (G : SmoothMetric)
    (hg : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)))
    (x : ConnectedSum) (c : Chart) (hx : twistedDiffeomorph x ∈ (patch c).source)
    (A : LC.Symbols) (ha : LC.LeviCivita (sumCoeffs (pullMetric G)) c A)
    (u v w : STang x) :
    let L := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (coordinates c) x
    L (sumRiemann (pullMetric G) x u v w) = LC.commutator A (coordinates c x) (L u) (L v) (L w) := by
  dsimp only
  rw [sumCoeffs_pull] at ha
  rw [coords_deriv x c hx, coords_deriv x c hx, coords_deriv x c hx, coords_deriv x c hx,
      sumRiemann_pull, tangentRiemann_in_chart G hg hx ha]
  rfl

#print axioms allCharts
end ReleaseSanity
end

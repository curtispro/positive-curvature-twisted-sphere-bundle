import checks.Bridge
import checks.Vacuity
import SumPositive
import Lean.Util.CollectAxioms

/-! Independent statement comparisons. No implicit parameter insertion. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048
open Twisted Twisted.Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

theorem verifiedSmoothMetric :
    ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X Tang,
      ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u,v] →
      0 < areaSquared (metricCoeffs G) c p u v ∧
      0 < sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c p u v :=
  @Twisted.positiveSectionalCurvature_intrinsic

theorem verifiedTangentMetric :
    ∃ (G : SmoothMetric) (m : ℝ), 0 < m ∧
      IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) ∧
      ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (tangentRiemann G x u v v) ∧
        m ≤ G.inner x u (tangentRiemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) :=
  @Twisted.positiveSectionalCurvature_riemann

open Twisted.Incidence Twisted.Incidence.Metric
attribute [local instance] blowUp_smooth

theorem verifiedBlowUpMetric :
    ∃ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X
        (TangentSpace (M := BlowUp) 𝓘(ℝ,X))) (m : ℝ), 0 < m ∧
      IsMetric (PmetricCoeffs G) (inverseField (PmetricCoeffs G)) ∧
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (PmetricCoeffs G) c A) ∧
      ∀ (x : BlowUp) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (riemann G x u v v) ∧
        m ≤ G.inner x u (riemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) :=
  @Twisted.Incidence.Metric.positiveSectionalCurvature

#print Twisted.Incidence.incident
#print Twisted.Incidence.BlowUp
#check Twisted.Incidence.surfaceDiffeomorph
#check Twisted.Incidence.exceptional
#check Twisted.Incidence.offCenter
#print Twisted.Atlas.LC.nabla
#print Twisted.Atlas.LC.commutator
#print Twisted.Incidence.Metric.riemann
#check @Twisted.positiveSectionalCurvature_uniform
#check @verifiedTangentMetric
#check @verifiedBlowUpMetric
#print axioms verifiedSmoothMetric
#print axioms verifiedTangentMetric
#print axioms verifiedBlowUpMetric
#print axioms Twisted.Incidence.surfaceDiffeomorph


open Twisted.Incidence.SumModel
attribute [local instance] sum_smooth

theorem verifiedConnectedSum :
    ∃ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X
        (TangentSpace (M := ConnectedSum) 𝓘(ℝ,X))) (m : ℝ), 0 < m ∧
      IsMetric (sumCoeffs G) (inverseField (sumCoeffs G)) ∧
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (sumCoeffs G) c A) ∧
      ∀ (x : ConnectedSum) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (sumRiemann G x u v v) ∧
        m ≤ G.inner x u (sumRiemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) :=
  @Twisted.Incidence.SumModel.positiveSectionalCurvature

#print Twisted.Incidence.SumModel.Piece
#print Twisted.Incidence.SumModel.Seam
#print Twisted.Incidence.SumModel.radial
#print Twisted.Incidence.SumModel.ConnectedSum
#check Twisted.Incidence.SumModel.radial_orientation
#check Twisted.Incidence.SumModel.twistedDiffeomorph
#print Twisted.Incidence.SumModel.sumRiemann
#check @verifiedConnectedSum
#print axioms verifiedConnectedSum
#print axioms Twisted.Incidence.SumModel.positiveSectionalCurvature
#print axioms Twisted.Incidence.SumModel.twistedDiffeomorph


theorem verifiedTwistedCoordinateGoal : Twisted.Atlas.StandardTarget :=
  @Twisted.positiveSectionalCurvature

#print axioms verifiedTwistedCoordinateGoal

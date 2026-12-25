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

-- Shared traversal of all reachable declaration bodies in the kernel environment.
-- This uses exactly the collector used by Lean.collectAxioms, with one visited set.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Lean.Name := [
    ``Twisted.Incidence.Metric.present,
    ``Twisted.Incidence.Metric.incoming,
    ``Twisted.Incidence.Metric.outgoing,
    ``Twisted.Incidence.Metric.chart_symmL,
    ``Twisted.Incidence.Metric.chart_inner,
    ``Twisted.Incidence.Metric.chart_section,
    ``Twisted.Incidence.Metric.chosenInner_smooth,
    ``Twisted.Incidence.Metric.affine_derivative,
    ``Twisted.Incidence.Metric.smoothMetric_pullback,
    ``Twisted.Incidence.Metric.coeffs_eq,
    ``Twisted.Incidence.Metric.in_preferred,
    ``Twisted.Incidence.Metric.uniform_coefficients,
    ``Twisted.Incidence.Metric.positiveSectionalCurvature,
    ``Twisted.Atlas.LC.canonical,
    ``Twisted.Atlas.LC.unique,
    ``Twisted.Atlas.LC.torsion,
    ``Twisted.Atlas.LC.compatible,
    ``Twisted.Atlas.LC.first_regular,
    ``Twisted.Atlas.LC.first_deriv,
    ``Twisted.Atlas.LC.gamma_regular,
    ``Twisted.Atlas.LC.constant,
    ``Twisted.Atlas.LC.lower_nested,
    ``Twisted.Atlas.LC.mixed_deriv,
    ``Twisted.Atlas.LC.swapD,
    ``Twisted.Atlas.LC.lower_commutator,
    ``Twisted.Atlas.LC.section_eq,
    ``Twisted.Incidence.affine_rep,
    ``Twisted.Incidence.ratios_affine,
    ``Twisted.Incidence.affine_domain,
    ``Twisted.Incidence.domain_overlap,
    ``Twisted.Incidence.affine_cover,
    ``Twisted.Incidence.affine_range,
    ``Twisted.Incidence.affine_embedding,
    ``Twisted.Incidence.projectivePatch_source,
    ``Twisted.Incidence.projectivePatch_symm,
    ``Twisted.Incidence.projectivePatch_affine,
    ``Twisted.Incidence.projectivePatch_ratios,
    ``Twisted.Incidence.projectivePatch_change,
    ``Twisted.Incidence.blowUp_smooth,
    ``Twisted.Incidence.center_iff,
    ``Twisted.Incidence.incident_center,
    ``Twisted.Incidence.incident_unique,
    ``Twisted.Incidence.blowDown_continuous,
    ``Twisted.Incidence.blowDown_closed,
    ``Twisted.Incidence.blowDown_bijective,
    ``Twisted.Incidence.offCenter_apply,
    ``Twisted.Incidence.blowDown_left,
    ``Twisted.Incidence.blowDown_right,
    ``Twisted.Incidence.incident_mk,
    ``Twisted.Incidence.line_ne,
    ``Twisted.Incidence.plane_ne,
    ``Twisted.Incidence.affine_eq,
    ``Twisted.Incidence.affine_base,
    ``Twisted.Incidence.affine_fiber,
    ``Twisted.Incidence.affine_same,
    ``Twisted.Incidence.toBlowUp_param,
    ``Twisted.Incidence.affine_smooth,
    ``Twisted.Incidence.param_smooth,
    ``Twisted.Incidence.surfaceEquiv_smooth,
    ``Twisted.Incidence.surfaceEquiv_symm_smooth,
    ``Twisted.Incidence.surfaceDiffeomorph_param,
    ``Twisted.Incidence.coordinates,
    ``Twisted.Incidence.affine_injective,
    ``Twisted.Incidence.affine_overlap,
    ``Twisted.Incidence.affine_iff,
    ``Twisted.Incidence.toBlowUp_injective,
    ``Twisted.Incidence.line_normalize,
    ``Twisted.Incidence.plane_normalize,
    ``Twisted.Incidence.toBlowUp_surjective,
    ``Twisted.Incidence.surfaceEquiv_param,
    ``Twisted.Incidence.proj_continuous,
    ``Twisted.Incidence.rescale_continuous,
    ``Twisted.Incidence.proj_open,
    ``Twisted.Incidence.proj_minors,
    ``Twisted.Incidence.closed_proj_graph,
    ``Twisted.Incidence.projective_t2,
    ``Twisted.Incidence.affine_continuous,
    ``Twisted.Incidence.surfaceEquiv_continuous,
    ``Twisted.Incidence.surfaceHomeomorph_param,
    ``Twisted.positiveSectionalCurvature_leviCivita,
    ``Twisted.Incidence.SumModel.sumPatch_source,
    ``Twisted.Incidence.SumModel.sumPatch_symm,
    ``Twisted.Incidence.SumModel.sumPatch_param,
    ``Twisted.Incidence.SumModel.sum_smooth,
    ``Twisted.Incidence.SumModel.piece_smooth,
    ``Twisted.Incidence.SumModel.sumEquiv_smooth,
    ``Twisted.Incidence.SumModel.sumEquiv_symm_smooth,
    ``Twisted.Incidence.SumModel.flip_z,
    ``Twisted.Incidence.SumModel.flip_w,
    ``Twisted.Incidence.SumModel.unflip_z,
    ``Twisted.Incidence.SumModel.unflip_w,
    ``Twisted.Incidence.SumModel.flip_denom_ne,
    ``Twisted.Incidence.SumModel.flip_smooth,
    ``Twisted.Incidence.SumModel.unflip_smooth,
    ``Twisted.Incidence.SumModel.flip_unflip,
    ``Twisted.Incidence.SumModel.unflip_flip,
    ``Twisted.Incidence.SumModel.flip_injective,
    ``Twisted.Incidence.SumModel.flip_changeBase,
    ``Twisted.Incidence.SumModel.flip_compat,
    ``Twisted.Incidence.SumModel.flip_mixed,
    ``Twisted.Incidence.SumModel.flipJac_entry,
    ``Twisted.Incidence.SumModel.flipJac_first,
    ``Twisted.Incidence.SumModel.flipJac_last,
    ``Twisted.Incidence.SumModel.flipJac_det,
    ``Twisted.Incidence.SumModel.flipJac_neg,
    ``Twisted.Incidence.SumModel.flip_det,
    ``Twisted.Incidence.SumModel.flip_reverses,
    ``Twisted.Incidence.SumModel.unflip_reverses,
    ``Twisted.Incidence.SumModel.pullInner_apply,
    ``Twisted.Incidence.SumModel.pullInner_chart,
    ``Twisted.Incidence.SumModel.swap_smooth,
    ``Twisted.Incidence.SumModel.pullInner_smooth,
    ``Twisted.Incidence.SumModel.radialChart_smooth,
    ``Twisted.Incidence.SumModel.radialChart_symm_smooth,
    ``Twisted.Incidence.SumModel.pc_inChart,
    ``Twisted.Incidence.SumModel.sideMap_pc,
    ``Twisted.Incidence.SumModel.sideMap_injective,
    ``Twisted.Incidence.SumModel.sideMap_continuous,
    ``Twisted.Incidence.SumModel.sideMap_mixed,
    ``Twisted.Incidence.SumModel.pull_pos,
    ``Twisted.Incidence.SumModel.fromChart_smooth,
    ``Twisted.Incidence.SumModel.sumCoeffs_pull,
    ``Twisted.Incidence.SumModel.sumRiemann_pull,
    ``Twisted.Incidence.SumModel.positiveSectionalCurvature,
    ``Twisted.Incidence.SumModel.ne_center,
    ``Twisted.Incidence.SumModel.pc_ne,
    ``Twisted.Incidence.SumModel.pc_eq,
    ``Twisted.Incidence.SumModel.pc_embedding,
    ``Twisted.Incidence.SumModel.pc_cover,
    ``Twisted.Incidence.SumModel.pt_vec_ne,
    ``Twisted.Incidence.SumModel.pt_eq,
    ``Twisted.Incidence.SumModel.pt_ne,
    ``Twisted.Incidence.SumModel.pc_pt,
    ``Twisted.Incidence.SumModel.pieceParam_continuous,
    ``Twisted.Incidence.SumModel.piece_cover,
    ``Twisted.Incidence.SumModel.respect,
    ``Twisted.Incidence.SumModel.collapse_continuous,
    ``Twisted.Incidence.SumModel.collapse_piece,
    ``Twisted.Incidence.SumModel.collapse_chart,
    ``Twisted.Incidence.SumModel.mixed_identified,
    ``Twisted.Incidence.SumModel.collapse_injective,
    ``Twisted.Incidence.SumModel.collapse_surjective,
    ``Twisted.Incidence.SumModel.sum_inverse,
    ``Twisted.Incidence.SumModel.inverse_continuous,
    ``Twisted.Incidence.SumModel.piece_embedding,
    ``Twisted.Incidence.SumModel.sum_positive,
    ``Twisted.Incidence.SumModel.radial_ne,
    ``Twisted.Incidence.SumModel.radial_norm,
    ``Twisted.Incidence.SumModel.radial_radial,
    ``Twisted.Incidence.SumModel.radial_sphere,
    ``Twisted.Incidence.SumModel.radial_smooth,
    ``Twisted.Incidence.SumModel.radial_inside,
    ``Twisted.Incidence.SumModel.radial_outside,
    ``Twisted.Incidence.SumModel.radial_jacobian,
    ``Twisted.Incidence.SumModel.radial_orientation,
    ``Twisted.Incidence.SumModel.unflip_fiber_ne,
    ``Twisted.Incidence.SumModel.radial_factor,
    ``Twisted.Incidence.SumModel.radial_pc,
    ``Twisted.Incidence.SumModel.radial_pt,
    ``Twisted.Atlas.tangent_eq_of_inner,
    ``Twisted.Atlas.inner_commutator,
    ``Twisted.Atlas.inner_tangentRiemann,
    ``Twisted.Atlas.tangentRiemann_in_chart,
    ``Twisted.Atlas.tangentSectional_riemann,
    ``Twisted.positiveSectionalCurvature_riemann,
    ``Twisted.Atlas.param_patch,
    ``Twisted.Atlas.patch_representative,
    ``Twisted.Atlas.patch_derivative,
    ``Twisted.Atlas.tangentCoordinates_apply,
    ``Twisted.Atlas.tangentCoordinates_symm_apply,
    ``Twisted.Atlas.tangentCoordinates_independent,
    ``Twisted.Atlas.tangentSectional_mix,
    ``Twisted.Atlas.tangentPlane_basis,
    ``Twisted.positiveSectionalCurvature_planes,
    ``Twisted.Atlas.StandardTarget.tangent,
    ``Twisted.positiveSectionalCurvature_tangent,
    ``Twisted.positiveSectionalCurvature_everyChart,
    ``Twisted.Atlas.independent_of_minor,
    ``Twisted.Atlas.coordinate_mem_tangentValues,
    ``Twisted.Atlas.tangentValues_nonempty,
    ``Twisted.Atlas.tangentValues_eq,
    ``Twisted.Atlas.tangentValues_compact,
    ``Twisted.Atlas.metricCoeffs_pullback,
    ``Twisted.Atlas.metricCoeffs_tangent,
    ``Twisted.Atlas.tangentGram_in_chart,
    ``Twisted.Atlas.tangentCurvature_in_chart,
    ``Twisted.Atlas.tangentSectional_in_chart,
    ``Twisted.positiveSectionalCurvature_uniform,
    ``verifiedConnectedSum,
    ``Twisted.Incidence.SumModel.twistedDiffeomorph,
    ``Twisted.Incidence.SumModel.connectedSumDiffeomorph,
    ``verifiedSmoothMetric,
    ``verifiedTangentMetric,
    ``verifiedBlowUpMetric,
    ``Twisted.Incidence.surfaceDiffeomorph,
    ``Twisted.Incidence.offCenter,
    ``Twisted.Incidence.exceptional,
    ``Twisted.Incidence.Metric.riemann,
    ``Twisted.Atlas.tangentRiemann]
  let env ← Lean.getEnv
  for name in roots do
    unless (env.checked.get.find? name).isSome do
      throwError "Missing checked declaration {name}"
  let walk : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, collected) := (walk.run env).run {}
  for dep in collected.axioms do
    unless allowed.contains dep do
      throwError "Rejected transitive dependency {dep}"
  Lean.logInfo m!"Axiom audit passed for {roots.length} declarations."
  Lean.logInfo m!"Transitive axioms {collected.axioms}"

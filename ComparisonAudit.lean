import GeoAdjust
import GeoAdjustCont
import GeoAdjustZero
import GeoArea
import GeoAttained
import GeoAverage
import GeoBare
import GeoBound
import GeoBoundary
import GeoBrackets
import GeoChange
import GeoCompact
import GeoCompare
import GeoConclusion
import GeoConnection
import GeoCost
import GeoCovariant
import GeoDefinite
import GeoDirections
import GeoEndJets
import GeoFrame
import GeoGram
import GeoInstance
import GeoJet
import GeoJetAlgebra
import GeoKoszul
import GeoKoszulBack
import GeoKoszulExtra
import GeoKoszulGamma
import GeoKoszulJets
import GeoLevi
import GeoLie
import GeoMatchedBound
import GeoMeans
import GeoMinimum
import GeoNormal
import GeoOps
import GeoPlanes
import GeoRadius
import GeoResult
import GeoRightJets
import GeoSection
import GeoShift
import GeoSix
import GeoStrict
import GeoSymmetry
import GeoTKExtend
import GeoTensor
import GeoTransport
import GeoWedge
import GeoWeights
import Lean.Util.CollectAxioms

#print Twisted.Geo.roundLine
#print Twisted.Geo.nablaTwice
#print Twisted.Geo.riemann
#print Twisted.Geo.sectionalValues
#print Twisted.Geo.geometricQ
#print Twisted.Geo.geometricMean
#print Twisted.Geo.Koszul.curvature
#print Twisted.Geo.Koszul.values
#print Twisted.Geo.coefficient
#print Twisted.Geo.sectionMean
#check Twisted.Geo.round_moments
#print axioms Twisted.Geo.round_moments
#check Twisted.Geo.geometric_identity
#check Twisted.Geo.geometric_limit
#check Twisted.Geo.minimum_geometric
#check Twisted.Geo.riemann_eq
#check Twisted.Geo.Koszul.raisedDir_framePath_vec
#check Twisted.Geo.Koszul.physical_connection
#check Twisted.Geo.open_levels
#check Twisted.Geo.one_band
#check Twisted.Geo.suffices_frequently
#check Twisted.Geo.section_five
#check Twisted.Geo.coefficient_eq
#check Twisted.Geo.Koszul.graph_limit
#check Twisted.Geo.Koszul.fiber_limit
#check Twisted.Geo.Koszul.fiber_attained
#check Twisted.Geo.Koszul.firstCurvature_eq
#check Twisted.Geo.Koszul.dir_bracket
#check Twisted.Geo.round_comparison
#check Twisted.Geo.round_periods
#check Twisted.Geo.level_zero
#check Twisted.Geo.level_one
#check Twisted.Geo.level_neg_one
#check Twisted.Geo.standard_of_family
#check Twisted.Geo.frameVec_dir
#check Twisted.Geo.round_section
#check Twisted.Geo.minimum_attained
-- Shared traversal of all reachable declaration bodies in the kernel environment.
-- This uses exactly the collector used by Lean.collectAxioms, with one visited set.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Lean.Name := [
    ``Twisted.Geo.Koszul.adjust_hom,
    ``Twisted.Geo.Koszul.adjust_eq,
    ``Twisted.Geo.Koszul.scaledForm_cont,
    ``Twisted.Geo.Koszul.scaledForm_zero,
    ``Twisted.Geo.Koszul.scaledForm_pos,
    ``Twisted.Geo.Koszul.area_pos_iff,
    ``Twisted.Geo.Koszul.plucker_of_slots,
    ``Twisted.Geo.Koszul.sixSquare_smul,
    ``Twisted.Geo.Koszul.values_compact,
    ``Twisted.Geo.Koszul.values_nonempty,
    ``Twisted.Geo.Koszul.fiber_attained,
    ``Twisted.Geo.va_regular,
    ``Twisted.Geo.vb_regular,
    ``Twisted.Geo.vc_regular,
    ``Twisted.Geo.vd_regular,
    ``Twisted.Geo.kk_regular,
    ``Twisted.Geo.tt_regular,
    ``Twisted.Geo.V_regular,
    ``Twisted.Geo.lieKK_regular,
    ``Twisted.Geo.lieTT_regular,
    ``Twisted.Geo.lieTK_regular,
    ``Twisted.Geo.along_orbit,
    ``Twisted.Geo.spin_smooth,
    ``Twisted.Geo.spin_integrable,
    ``Twisted.Geo.spin_integral_X,
    ``Twisted.Geo.regular_div,
    ``Twisted.Geo.regular_sq,
    ``Twisted.Geo.regular_cost,
    ``Twisted.Geo.fQ_regular,
    ``Twisted.Geo.fQ_shift,
    ``Twisted.Geo.fQ_matched,
    ``Twisted.Geo.matched_eq,
    ``Twisted.Geo.matched_shift,
    ``Twisted.Geo.matched_regular,
    ``Twisted.Geo.matched_integrable,
    ``Twisted.Geo.average,
    ``Twisted.Geo.bare_fQ,
    ``Twisted.Geo.bare_eq,
    ``Twisted.Geo.gaugeQ_regular,
    ``Twisted.Geo.gaugeQ_open,
    ``Twisted.Boundary5.JointAt.nearby,
    ``Twisted.Boundary5.JointAt.slice,
    ``Twisted.Boundary5.JointAt.bound,
    ``Twisted.Boundary5.JointAt.continuous,
    ``Twisted.Boundary5.has_dt,
    ``Twisted.Boundary5.JointAt.succ,
    ``Twisted.Boundary5.JointAt.derivative,
    ``Twisted.Boundary5.JointAt.smooth,
    ``Twisted.Boundary5.JointAt.second,
    ``Twisted.Boundary5.spin_smooth,
    ``Twisted.Boundary5.regular_joint,
    ``Twisted.Boundary5.Jet.extension,
    ``Twisted.Boundary5.right_base,
    ``Twisted.Boundary5.boundary_with_mean,
    ``Twisted.Boundary5.lieKK_boundary,
    ``Twisted.Geo.IJ_commutator,
    ``Twisted.Geo.L_M,
    ``Twisted.Geo.Koszul.dir_bracket,
    ``Twisted.Geo.Change.aa_eq,
    ``Twisted.Geo.Change.ab_eq,
    ``Twisted.Geo.Change.ba_eq,
    ``Twisted.Geo.Change.bb_eq,
    ``Twisted.Geo.Change.ca_eq,
    ``Twisted.Geo.Change.cb_eq,
    ``Twisted.Geo.Change.UDP,
    ``Twisted.Geo.Change.UDQ,
    ``Twisted.Geo.Koszul.stable_pos,
    ``Twisted.Geo.Koszul.stable_nonneg,
    ``Twisted.Geo.scaledArea,
    ``Twisted.Geo.Change.intrinsic_zero,
    ``Twisted.Geo.Change.MathAt.area_diff,
    ``Twisted.Geo.Change.MathAt.compare,
    ``Twisted.Geo.physical_compare,
    ``Twisted.Geo.geomQ_eq,
    ``Twisted.Geo.geomQ_gauge,
    ``Twisted.Geo.geomQ_minimum,
    ``Twisted.Geo.riemann_eq,
    ``Twisted.Geo.minimum_geometric,
    ``Twisted.Geo.geometric_limit,
    ``Twisted.Geo.geometricQ_eq,
    ``Twisted.Geo.geometric_identity,
    ``Twisted.Geo.round_moments,
    ``Twisted.Geo.Koszul.symbols_metric,
    ``Twisted.Geo.Koszul.symbols_torsion,
    ``Twisted.Geo.Koszul.bracket_skew,
    ``Twisted.Geo.Koszul.gamma_metric_compat,
    ``Twisted.Geo.Koszul.gamma_torsion_free,
    ``Twisted.Geo.Koszul.bracket_eval,
    ``Twisted.Geo.Koszul.first_at,
    ``Twisted.Geo.Koszul.lower_raised,
    ``Twisted.Geo.Koszul.lower_injective,
    ``Twisted.Geo.Koszul.raised_metric,
    ``Twisted.Geo.Koszul.raised_torsion,
    ``Twisted.Geo.Koszul.raised_pair,
    ``Twisted.Geo.Koszul.first_deriv,
    ``Twisted.Geo.Koszul.bracket_first,
    ``Twisted.Geo.Koszul.firstCurvature_eq,
    ``Twisted.Geo.cost_diff,
    ``Twisted.Geo.Change.za_add,
    ``Twisted.Geo.Change.zb_add,
    ``Twisted.Geo.Change.aa_zero,
    ``Twisted.Geo.Change.ab_zero,
    ``Twisted.Geo.Change.aa_sum,
    ``Twisted.Geo.Change.ab_sum,
    ``Twisted.Geo.Change.ba_sum,
    ``Twisted.Geo.Change.bb_sum,
    ``Twisted.Geo.Change.ca_sum,
    ``Twisted.Geo.Change.cb_sum,
    ``Twisted.Geo.Change.za_scale,
    ``Twisted.Geo.Change.zb_scale,
    ``Twisted.Geo.Change.sumE1_scale,
    ``Twisted.Geo.Change.sumE2_scale,
    ``Twisted.Geo.Change.sumG1_scale,
    ``Twisted.Geo.Change.sumG2_scale,
    ``Twisted.Geo.Koszul.pathLabel_val,
    ``Twisted.Geo.Koszul.pathLabel_zero,
    ``Twisted.Geo.Koszul.path_regular,
    ``Twisted.Geo.Koszul.pathEntry_zero,
    ``Twisted.Geo.Koszul.pathEntry_jet,
    ``Twisted.Geo.Koszul.raisedDir_framePath,
    ``Twisted.Geo.Koszul.raisedDir_framePath_vec,
    ``Twisted.Geo.Koszul.raisedDir_eq_deriv,
    ``Twisted.Geo.Koszul.family_symm,
    ``Twisted.Geo.Koszul.back_posDef,
    ``Twisted.Geo.Koszul.family_posDef,
    ``Twisted.Geo.atlasMatrix_family_symm,
    ``Twisted.Geo.atlasMatrix_family_posDef,
    ``Twisted.Geo.framePath_zero,
    ``Twisted.Geo.framePath_hasDerivAt,
    ``Twisted.Geo.frameVelocity_frame,
    ``Twisted.Geo.frameVelocity_tangent,
    ``Twisted.Geo.relabel_differentiable,
    ``Twisted.Geo.relabel_tangent,
    ``Twisted.Geo.relabel_recover,
    ``Twisted.Geo.frameVec_velocity,
    ``Twisted.Geo.frameVec_path,
    ``Twisted.Geo.frameVelocity_dir,
    ``Twisted.Geo.frameVec_dir_local,
    ``Twisted.Geo.frameVec_dir,
    ``Twisted.Boundary5.T_kk_left,
    ``Twisted.Boundary5.uncancelled_left,
    ``Twisted.Boundary5.lieKK_left_jet,
    ``Twisted.Geo.Koszul.graphPair_cont,
    ``Twisted.Geo.Koszul.gram_zero,
    ``Twisted.Geo.Koszul.gram_limit,
    ``Twisted.Geo.actual_gauged,
    ``Twisted.Geo.actual_raw,
    ``Twisted.Geo.actual_llKK,
    ``Twisted.Geo.actual_llTT,
    ``Twisted.Geo.actual_llTK,
    ``Twisted.Geo.actual_L,
    ``Twisted.Geo.actual_P,
    ``Twisted.Geo.actual_Q,
    ``Twisted.Geo.actual_mathAt,
    ``Twisted.Geo.actual_DP,
    ``Twisted.Geo.actual_DQ,
    ``Twisted.Geo.actual_DDP,
    ``Twisted.Geo.actual_DDQ,
    ``Twisted.Boundary5.SmoothZero.const,
    ``Twisted.Boundary5.SmoothZero.label,
    ``Twisted.Boundary5.SmoothZero.radial,
    ``Twisted.Boundary5.SmoothZero.add,
    ``Twisted.Boundary5.SmoothZero.sub,
    ``Twisted.Boundary5.SmoothZero.mul,
    ``Twisted.Boundary5.SmoothZero.neg,
    ``Twisted.Boundary5.SmoothZero.pow,
    ``Twisted.Boundary5.jet_of_remainder,
    ``Twisted.Boundary5.left_base_smooth,
    ``Twisted.Boundary5.right_base_smooth,
    ``Twisted.Boundary5.left_slope_smooth,
    ``Twisted.Boundary5.right_slope_smooth,
    ``Twisted.Boundary5.cancel_poles,
    ``Twisted.Boundary5.residue_smooth,
    ``Twisted.Geo.Koszul.scalar_at,
    ``Twisted.Geo.Koszul.D_scalar,
    ``Twisted.Geo.Koszul.U_scalar,
    ``Twisted.Geo.Koszul.L_scalar,
    ``Twisted.Geo.Koszul.M_scalar,
    ``Twisted.Geo.Koszul.scalar_zero,
    ``Twisted.Geo.Koszul.a_at,
    ``Twisted.Geo.Koszul.b_at,
    ``Twisted.Geo.Koszul.Da_at,
    ``Twisted.Geo.Koszul.Db_at,
    ``Twisted.Geo.Koszul.U_a,
    ``Twisted.Geo.Koszul.L_a,
    ``Twisted.Geo.Koszul.M_a,
    ``Twisted.Geo.Koszul.U_b,
    ``Twisted.Geo.Koszul.L_b,
    ``Twisted.Geo.Koszul.M_b,
    ``Twisted.Geo.Koszul.gamma_family,
    ``Twisted.Geo.Koszul.family_zero,
    ``Twisted.Geo.Koszul.inverse0_spec,
    ``Twisted.Geo.Koszul.pair_back,
    ``Twisted.Geo.Koszul.pair_scalar,
    ``Twisted.Geo.Koszul.pair_scalar',
    ``Twisted.Geo.Koszul.inv_cont,
    ``Twisted.Geo.Koszul.pair_cont,
    ``Twisted.Geo.Koszul.gamma_cont,
    ``Twisted.Geo.Koszul.DDa_at,
    ``Twisted.Geo.Koszul.DDb_at,
    ``Twisted.Geo.Koszul.back_0202,
    ``Twisted.Geo.Koszul.back_0203,
    ``Twisted.Geo.Koszul.back_0221,
    ``Twisted.Geo.Koszul.back_0231,
    ``Twisted.Geo.Koszul.back_0302,
    ``Twisted.Geo.Koszul.back_0303,
    ``Twisted.Geo.Koszul.back_0321,
    ``Twisted.Geo.Koszul.back_0331,
    ``Twisted.Geo.Koszul.back_2102,
    ``Twisted.Geo.Koszul.back_2103,
    ``Twisted.Geo.Koszul.back_2121,
    ``Twisted.Geo.Koszul.back_2131,
    ``Twisted.Geo.Koszul.back_3102,
    ``Twisted.Geo.Koszul.back_3103,
    ``Twisted.Geo.Koszul.back_3121,
    ``Twisted.Geo.Koszul.back_3131,
    ``Twisted.Geo.Koszul.back_0123,
    ``Twisted.Geo.Koszul.back_2301,
    ``Twisted.Geo.Koszul.gamma_back_20,
    ``Twisted.Geo.Koszul.gamma_back_21,
    ``Twisted.Geo.Koszul.gamma_back_22,
    ``Twisted.Geo.Koszul.gamma_back_23,
    ``Twisted.Geo.Koszul.gamma_back_30,
    ``Twisted.Geo.Koszul.gamma_back_31,
    ``Twisted.Geo.Koszul.gamma_back_32,
    ``Twisted.Geo.Koszul.gamma_back_33,
    ``Twisted.Geo.Koszul.at_two,
    ``Twisted.Geo.Koszul.at_four,
    ``Twisted.Geo.Koszul.gamma_back_00,
    ``Twisted.Geo.Koszul.gamma_back_01,
    ``Twisted.Geo.Koszul.gamma_back_10,
    ``Twisted.Geo.Koszul.gamma_back_11,
    ``Twisted.Geo.Koszul.gamma_back_02,
    ``Twisted.Geo.Koszul.gamma_back_03,
    ``Twisted.Geo.Koszul.gamma_back_12,
    ``Twisted.Geo.Koszul.gamma_back_13,
    ``Twisted.Geo.Koszul.gamma_raw_00,
    ``Twisted.Geo.Koszul.gamma_raw_01,
    ``Twisted.Geo.Koszul.gamma_raw_10,
    ``Twisted.Geo.Koszul.gamma_raw_11,
    ``Twisted.Geo.Koszul.tk_eq,
    ``Twisted.Geo.Koszul.physical_kernel,
    ``Twisted.Geo.Koszul.gamma_top,
    ``Twisted.Geo.Koszul.flat_cont,
    ``Twisted.Geo.Koszul.row_cont,
    ``Twisted.Geo.Koszul.flat_factor,
    ``Twisted.Geo.Koszul.row_factor,
    ``Twisted.Geo.Koszul.flat_value,
    ``Twisted.Geo.Koszul.E1_value,
    ``Twisted.Geo.Koszul.E2_value,
    ``Twisted.Geo.Koszul.G1_value,
    ``Twisted.Geo.Koszul.G2_value,
    ``Twisted.Geo.Koszul.flat_limit,
    ``Twisted.Geo.Koszul.row_limit,
    ``Twisted.Geo.Koszul.E1_limit,
    ``Twisted.Geo.Koszul.E2_limit,
    ``Twisted.Geo.Koszul.G1_limit,
    ``Twisted.Geo.Koszul.G2_limit,
    ``Twisted.Geo.Koszul.dir_affine,
    ``Twisted.Geo.Koszul.bracket_affine,
    ``Twisted.Geo.Koszul.linear_cont,
    ``Twisted.Geo.Koszul.curvature_cont,
    ``Twisted.Geo.Koszul.lower_raisedDir,
    ``Twisted.Geo.Koszul.raisedDir_derivative,
    ``Twisted.Geo.Koszul.metricPair_swap,
    ``Twisted.Geo.Koszul.lower_nested,
    ``Twisted.Geo.Koszul.lower_curvature,
    ``Twisted.Geo.Koszul.raised_leviCivita,
    ``Twisted.Geo.Koszul.leviCivita_unique,
    ``Twisted.Geo.Koszul.physical_connection,
    ``Twisted.Geo.regular_continuous,
    ``Twisted.Geo.radial_collars,
    ``Twisted.Geo.matched_bound,
    ``Twisted.Geo.geomQ_open,
    ``Twisted.Geo.geomQ_average,
    ``Twisted.Geo.comparison,
    ``Twisted.Geo.comparison_means,
    ``Twisted.Geo.mean_eq,
    ``Twisted.Geo.mean_both,
    ``Twisted.Geo.mean_all_small,
    ``Twisted.Geo.mean_sequence,
    ``Twisted.Geo.graphBlocks_eval,
    ``Twisted.Geo.graphBlocks_min,
    ``Twisted.Geo.graph_minimum,
    ``Twisted.Geo.Koszul.back_0223,
    ``Twisted.Geo.Koszul.back_0323,
    ``Twisted.Geo.Koszul.back_2123,
    ``Twisted.Geo.Koszul.back_3123,
    ``Twisted.Geo.Koszul.back_2302,
    ``Twisted.Geo.Koszul.back_2303,
    ``Twisted.Geo.Koszul.back_2321,
    ``Twisted.Geo.Koszul.back_2331,
    ``Twisted.Geo.Koszul.back_2323,
    ``Twisted.Geo.Koszul.back_2323_pos,
    ``Twisted.Geo.atR_lift,
    ``Twisted.Geo.extR,
    ``Twisted.Geo.exists_liftR,
    ``Twisted.Geo.D_lift,
    ``Twisted.Geo.U_lift,
    ``Twisted.Geo.L_lift,
    ``Twisted.Geo.M_lift,
    ``Twisted.Geo.D_add,
    ``Twisted.Geo.D_sub,
    ``Twisted.Geo.D_neg,
    ``Twisted.Geo.D_mul,
    ``Twisted.Geo.D_pow,
    ``Twisted.Geo.D_natCast,
    ``Twisted.Geo.D_zero,
    ``Twisted.Geo.D_one,
    ``Twisted.Geo.D_ofNat,
    ``Twisted.Geo.U_add,
    ``Twisted.Geo.U_sub,
    ``Twisted.Geo.U_neg,
    ``Twisted.Geo.U_mul,
    ``Twisted.Geo.U_pow,
    ``Twisted.Geo.U_natCast,
    ``Twisted.Geo.U_zero,
    ``Twisted.Geo.U_one,
    ``Twisted.Geo.U_ofNat,
    ``Twisted.Geo.L_add,
    ``Twisted.Geo.L_sub,
    ``Twisted.Geo.L_neg,
    ``Twisted.Geo.L_mul,
    ``Twisted.Geo.L_pow,
    ``Twisted.Geo.L_natCast,
    ``Twisted.Geo.L_zero,
    ``Twisted.Geo.L_one,
    ``Twisted.Geo.L_ofNat,
    ``Twisted.Geo.M_add,
    ``Twisted.Geo.M_sub,
    ``Twisted.Geo.M_neg,
    ``Twisted.Geo.M_mul,
    ``Twisted.Geo.M_pow,
    ``Twisted.Geo.M_natCast,
    ``Twisted.Geo.M_zero,
    ``Twisted.Geo.M_one,
    ``Twisted.Geo.M_ofNat,
    ``Twisted.Geo.D_U,
    ``Twisted.Geo.D_L,
    ``Twisted.Geo.D_M,
    ``Twisted.Geo.smooth_slice,
    ``Twisted.Geo.U_L,
    ``Twisted.Geo.U_M,
    ``Twisted.Geo.Koszul.adjusted_plane,
    ``Twisted.Geo.Koszul.test_planes,
    ``Twisted.Geo.Koszul.planes_lower,
    ``Twisted.Geo.Koszul.fiber_limit,
    ``Twisted.Geo.base_comparison,
    ``Twisted.Geo.base_bound,
    ``Twisted.Geo.base_matched,
    ``Twisted.Geo.radius,
    ``Twisted.Geo.open_levels,
    ``Twisted.Geo.one_band,
    ``Twisted.Geo.suffices_frequently,
    ``Twisted.Geo.roundLine_eq,
    ``Twisted.Geo.roundLine_pos,
    ``Twisted.Geo.minRatio_limit,
    ``Twisted.Geo.coefficient_eq,
    ``Twisted.Geo.coefficient_limit,
    ``Twisted.Geo.coefficient_average,
    ``Twisted.Geo.sectionMean_eq,
    ``Twisted.Geo.period_identity,
    ``Twisted.Geo.both_means,
    ``Twisted.Geo.level_zero,
    ``Twisted.Geo.level_one,
    ``Twisted.Geo.level_neg_one,
    ``Twisted.Geo.section_five,
    ``Twisted.Geo.round_comparison,
    ``Twisted.Geo.round_bound,
    ``Twisted.Geo.round_periods,
    ``Twisted.Geo.standard_of_family,
    ``Twisted.Boundary5.Reflected.kk_right,
    ``Twisted.Boundary5.Reflected.Tkk_right,
    ``Twisted.Boundary5.Reflected.a_right,
    ``Twisted.Boundary5.Reflected.b_right,
    ``Twisted.Boundary5.Reflected.c_right,
    ``Twisted.Boundary5.Reflected.d_right,
    ``Twisted.Boundary5.Reflected.kd_right,
    ``Twisted.Boundary5.Reflected.k_right,
    ``Twisted.Boundary5.Reflected.vkk_right,
    ``Twisted.Boundary5.Reflected.transport,
    ``Twisted.Boundary5.lieKK_right_jet,
    ``Twisted.Geo.sectionValues_eq,
    ``Twisted.Geo.minimum_attained,
    ``Twisted.Geo.actual_limit,
    ``Twisted.Geo.round_section,
    ``Twisted.Geo.explicit_means,
    ``Twisted.Geo.Change.MathAt.E1_shift,
    ``Twisted.Geo.Change.MathAt.E2_shift,
    ``Twisted.Geo.Change.MathAt.G2_shift,
    ``Twisted.Geo.Change.MathAt.negG1_shift,
    ``Twisted.Geo.Koszul.plucker,
    ``Twisted.Geo.Koszul.wedgeSquare_eq,
    ``Twisted.Geo.Koszul.sixEval_decomposable,
    ``Twisted.Geo.Koszul.sixSquare_gram,
    ``Twisted.Geo.leading_scale,
    ``Twisted.Geo.leading_pos,
    ``Twisted.Geo.Koszul.det_eventually,
    ``Twisted.Geo.Koszul.tk_skew,
    ``Twisted.Geo.Koszul.exchange_tk,
    ``Twisted.Boundary5.lieTT_zero,
    ``Twisted.Boundary5.lieTT_left,
    ``Twisted.Boundary5.lieTT_right,
    ``Twisted.Boundary5.lieTK_left,
    ``Twisted.Boundary5.lieTK_right,
    ``Twisted.Geo.frameVec_derivative,
    ``Twisted.Geo.readFrame_injective,
    ``Twisted.Geo.frameVec_T,
    ``Twisted.Geo.frameVec_K,
    ``Twisted.Geo.atlasMatrix_pullback,
    ``Twisted.Geo.atlasMatrix_h₁,
    ``Twisted.Geo.atlasMatrix_round,
    ``Twisted.Geo.atlasMatrix_family_of_round,
    ``Twisted.Geo.atlasMatrix_family,
    ``Twisted.Geo.Represents.regularEntry,
    ``Twisted.Geo.Represents.entry,
    ``Twisted.Geo.h₁_represents,
    ``Twisted.Geo.round_represents,
    ``Twisted.Geo.family_represents,
    ``Twisted.Geo.roundCylinder_compatible,
    ``Twisted.Geo.roundCylinder_symmetric,
    ``Twisted.Geo.roundCylinder_regular,
    ``Twisted.Geo.roundCylinder_definite,
    ``Twisted.Geo.Change.transport,
    ``Twisted.Geo.Koszul.numerator_limit,
    ``Twisted.Geo.Koszul.graph_limit,
    ``Twisted.Geo.Change.MathAt.of_weights]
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

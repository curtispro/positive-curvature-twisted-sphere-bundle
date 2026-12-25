import FamPolarRowsBase
import FamRaySlopes

/-! Coordinate entries of the tensor variation on arbitrary ordered vectors.
    All directional derivatives here take the frame fixed in the pencil parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.Metric10.PolarRows
open Atlas PacketChart Filter Topology
open CoreRow (R quad)

variable {g h b : Atlas.Tensor} (hg : IsMetric g b) (hh : Variation h) (c : Chart) (p : X)
include hg

private lemma linear_part (u v w z : X) :
    curvLin g c p u v w z = quad (lin (ddg g c p)) u v w z := by
  suffices he : curvLin g c p u v w z =
      quad (fun i j k l => curvLin g c p (e i) (e j) (e k) (e l)) u v w z by
    simp only [curvLin,secondD_basis hg,lin] at he ⊢
    exact he
  refine expand_four (curvLin g c p) ?_ ?_ ?_ ?_ u v w z
  all_goals intro a b d r
  · conv => lhs; rw [← sum_basis a]
    simp only [curvLin,secondD,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · conv => lhs; rw [← sum_basis b]
    simp only [curvLin,secondD,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · conv => lhs; rw [← sum_basis d]
    simp only [curvLin,secondD,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · conv => lhs; rw [← sum_basis r]
    simp only [curvLin,secondD,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem R4_quad (u v w z : X) :
    R4 g b c p u v w z = quad (curvature g b c p) u v w z := by
  rw [R4,linear_part hg,curvQuad_expand hg]
  simp only [quad,lin,curvature,← Finset.sum_add_distrib,← add_mul,add_sub_assoc]

include hh
lemma H_derivative (i j k l : I4) :
    HasDerivAt (fun s => R g h c p s i j k l) (H g h c p i j k l) 0 := by
  have hd : (matrixAt (family g h 0 0) c p).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c p)
    ext a d
    simp only [family_at_zero,Matrix.mul_apply,Matrix.one_apply]
    exact hg.inverse c p a d
  have hs := joint_curvature (s:=fun s : ℝ => s) (p:=fun _ => p) (n:=1) (x:=0)
    hg.variation hh zero_variation contDiffAt_id contDiffAt_const hd i j k l
  exact (hs.differentiableAt (by norm_num)).hasDerivAt

theorem R4_derivative (u v w z : X) :
    deriv (fun s => R4 (family g h 0 s) (inverseField (family g h 0 s)) c p u v w z) 0 =
      quad (H g h c p) u v w z := by
  obtain ⟨d,hd,hm⟩ := hg.open_family hh zero_variation
  have he : (fun s => R4 (family g h 0 s) (inverseField (family g h 0 s)) c p u v w z)
      =ᶠ[𝓝 0] fun s => quad (R g h c p s) u v w z := by
    filter_upwards [Metric.ball_mem_nhds 0 hd] with s hs
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
    exact R4_quad (hm s hs) c p u v w z
  rw [he.deriv_eq]
  apply HasDerivAt.deriv
  unfold quad
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.fun_sum
  intro l _
  exact ((((H_derivative hg hh c p i j k l).mul_const (u i)).mul_const (v j)).mul_const (w k)).mul_const (z l)

end Twisted.Metric10.PolarRows
end

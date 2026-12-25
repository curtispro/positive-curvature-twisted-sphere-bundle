import FamCoreBackGamma
/- Invertibility and the exact normal block at the center. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

variable (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)

include hx
lemma pol_at : pol a p c x = core a p c x := by
  ext i j
  rw [pol_expr,base_expr,norm2_zero hx,inner_zero hx,area_zero hx,inner_zero hx,area_zero hx]
  rw [scale_eq,fiberScale_eq]
  fin_cases i <;> fin_cases j <;>
    simp [core,RoundAtlas.extended,hx,innerF,Atlas.e] <;> ring

lemma pos : (matrixAt (pol a p) c x).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact pol_sym a p c x i j
  intro v hv
  have he : dotProduct (star v) (Matrix.mulVec (matrixAt (pol a p) c x) v) =
      eval (pol a p) c x v v := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,eval]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change v i * (pol a p c x i j * v j) = _
    ring
  have hf : eval (pol a p) c x v v = eval RoundAtlas.extended c x v v + stretchTerm a p c x v := by
    have h : (∑ i, v i • Atlas.e i) = v := by funext j; simp [Finset.sum_apply,Atlas.e]
    simp only [eval,pol_at a p c hx,core,add_mul,Finset.sum_add_distrib]
    congr 1
    unfold stretchTerm
    conv_rhs => rw [← h]
    simp only [sq,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he,hf]
  exact add_pos_of_pos_of_nonneg (RoundAtlas.definite c x v hv) (stretch_nonneg _ _ _ _ _)

lemma inverse (i j : I4) :
    (∑ k, pol a p c x i k*inverseField (pol a p) c x k j) = if i=j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (pos a p c hx).isUnit)
  have he := congrArg (fun M : Matrix I4 I4 ℝ => M i j) h
  simpa only [Matrix.mul_apply,Matrix.one_apply] using he

lemma normal_inv {m : I4} (hm : 2 ≤ m.val) (j : I4) :
    inverseField (pol a p) c x m j = (if m=j then 1 else 0) / scale c x := by
  have h := inverse a p c hx m j
  have he (k : I4) : pol a p c x m k = if m=k then scale c x else 0 := by
    rw [pol_at a p c hx]
    simp [core,baseZ_zero c x hm,RoundAtlas.extended,hx,scale_eq,fiberScale_eq,
      show ¬m<2 by intro hy;exact hm.not_gt hy]
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  rw [eq_div_iff (scale_pos c x).ne',mul_comm]
  exact h

lemma zero_inv {i : I4} (hi : i.val<2) (j : I4) :
    inverseField (pol a 0) c x i j = if i=j then Core.D c x^4 else 0 := by
  have h := inverse a 0 c hx i j
  have he (k : I4) : pol a 0 c x i k = if i=k then 1/Core.D c x^4 else 0 := by
    rw [pol_at a 0 c hx]
    have hi' : i<2 := hi
    simp [core,latitude,RoundAtlas.extended,hx,hi']
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  have := Core.D_pos c x
  field_simp at h
  rw [h]
  split <;> ring

end Twisted.Metric10.CoreBack
end

import FamPassKoszulDerivative

/-! Contractions in a general (possibly nonorthogonal) moving frame.
The determinant hypothesis concerns just the point of evaluation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology
open scoped ContDiff

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart} {M : Entries}
    (hg : IsMetric g h) (H : LocalFrame E B x) (hm : Reads g c E M x)
    (hd : (matrix M x).det ≠ 0)

def expand (E : Fields) (x : X) : X →ₗ[ℝ] X where
  toFun v := ∑ i, v i • E i x
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' s v := by simp [Finset.smul_sum,mul_smul]

theorem expand_eq (E : Fields) (x v : X) : expand E x v = ∑ i, v i • E i x := rfl

include hm in
theorem metric_expand (r : I4) (v : X) :
    coordinateForm g c x (E r x) (expand E x v) = (matrix M x).mulVec v r := by
  simp only [expand_eq,map_sum,map_smul,smul_eq_mul,coordinateForm_eval,hm.self_of_nhds,
    Matrix.mulVec,matrix,Matrix.of_apply,dotProduct,mul_comm]

include hm hd in
theorem expand_bijective : Function.Bijective (expand E x) := by
  have hi : Function.Injective (expand E x) := by
    intro u v he
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    funext i
    rw [← metric_expand hm,← metric_expand hm,he]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def raised (E : Fields) (B : Brackets) (M : Entries) (i j : I4) (x : X) :=
  ((matrix M x)⁻¹).mulVec (fun r => lower E B M i j r x)

include hg H hm hd in
theorem raised_eq (i j : I4) :
    expand E x (raised E B M i j x) = cov g h c E i j x := by
  apply hg.eq_of_pairings c x
  intro u
  obtain ⟨v,rfl⟩ := (expand_bijective hm hd).2 u
  conv_lhs => lhs; rw [expand_eq]
  conv_rhs => lhs; rw [expand_eq]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [metric_expand hm,cov_pair hg,← lower_eq hg H hm,raised,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]

include hg H hm hd in
theorem pair_cov (i j k l : I4) :
    pair E B M i j k l x = coordinateForm g c x (cov g h c E i j x) (cov g h c E k l x) := by
  rw [← raised_eq hg H hm hd i j,expand_eq]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,cov_pair hg,← lower_eq hg H hm,pair,raised,Matrix.mulVec,dotProduct,Finset.sum_mul]

include hg H hm hd in
theorem pair_eq (i j k l : I4) :
    pair E B M i j k l x =
      gammaPair g h c x (E i x) (E j x) (E k x) (E l x) +
      mixedGamma g c x (E i x) (E j x) (dir E k (E l) x) +
      mixedGamma g c x (E k x) (E l x) (dir E i (E j) x) +
      coordinateForm g c x (dir E i (E j) x) (dir E k (E l) x) := by
  rw [pair_cov hg H hm hd]
  simp only [cov,map_add,ContinuousLinearMap.add_apply,gammaVec_pair hg,
    gammaPair]
  rw [form_symm hg c x (gammaVec _ _ _ _ _ _) (dir E k (E l) x),gammaVec_pair hg]
  have hflip := gammaPair_flip hg c x (E i x) (E j x) (E k x) (E l x)
  unfold gammaPair at hflip
  rw [hflip]
  ring

end Twisted.Atlas.Moving
end


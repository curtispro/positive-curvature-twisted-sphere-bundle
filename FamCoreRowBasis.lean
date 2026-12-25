import FamCoreRowWedge
/- Contraction with the dual coframe and vanishing on the mixed block. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


def matrix (T : Four) (A : X →ₗ[ℝ] X) (r s : Six) :=
  quad T (A (Atlas.e (lead r))) (A (Atlas.e (tail r)))
    (A (Atlas.e (lead s))) (A (Atlas.e (tail s)))

lemma quad_pair (T : Four) (u v w z : X) :
    quad T u v w z = pair (fun i j => pair (T i j) w z) u v := by
  simp only [quad,pair,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma quad_wedge {T : Four} (hl : ∀ i j k l, T j i k l = -T i j k l)
    (hr : ∀ i j k l, T i j l k = -T i j k l) (A : X →ₗ[ℝ] X) (u v : X) :
    quad T (A u) (A v) (A u) (A v) = Weighted.form (matrix T A) (wedge u v) := by
  have hh (i j : I4) : pair (T j i) (A u) (A v) = -pair (T i j) (A u) (A v) := by
    simp only [pair,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hl i j]
    ring
  rw [quad_pair,pair_basis A hh,Weighted.form]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [pair_basis A (hr _ _) u v,matrix,quad_pair]
  conv_lhs => arg 1;rw [pair]
  conv_rhs => arg 2;ext;arg 1;arg 1;rw [pair]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma quad_odd {T : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * T i j k l = -T i j k l) (u v w z : X) :
    quad T (flip u) (flip v) (flip w) (flip z) = -quad T u v w z := by
  simp only [quad,flip_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination u i*v j*w k*z l*ht i j k l

lemma quad_scalar (T : Four) (u v w z : X) (a b c d : ℝ) :
    quad T (a • u) (b • v) (c • w) (d • z) = a*b*c*d*quad T u v w z := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma mixed_sign (i : Six) (hi : 2 ≤ i.val) :
    (-sign (lead i)) * (-sign (tail i)) = -1 := by
  fin_cases i <;> norm_num at hi <;> simp [sign,lead,tail]

lemma mixed_zero {T : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * T i j k l = -T i j k l)
    {A : X →ₗ[ℝ] X} (ha : ∀ i, flip (A (Atlas.e i)) = (-sign i) • A (Atlas.e i))
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) : matrix T A i j = 0 := by
  have he := quad_odd ht (A (Atlas.e (lead i))) (A (Atlas.e (tail i)))
    (A (Atlas.e (lead j))) (A (Atlas.e (tail j)))
  rw [ha,ha,ha,ha,quad_scalar,mul_assoc _ (-sign (lead j)),mixed_sign i hi,mixed_sign j hj] at he
  unfold matrix
  linarith

end Twisted.Metric10.CoreRow
end

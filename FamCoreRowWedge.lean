import FamCoreRowDerivative
/- The independent skew pairs in exactly the order used by Weighted.wedge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


def lead : Six → I4 := ![0,2,3,1,0,0]
def tail : Six → I4 := ![1,3,1,2,2,3]

abbrev Two := I4 → I4 → ℝ

def pair (T : Two) (u v : X) := ∑ i, ∑ j, T i j*u i*v j

lemma pair_skew {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T v u = -pair T u v := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht i j]
  ring

def transform (A : X →ₗ[ℝ] X) (T : Two) : Two :=
  fun i j => pair T (A (Atlas.e i)) (A (Atlas.e j))

lemma pair_transform (A : X →ₗ[ℝ] X) (T : Two) (u v : X) :
    pair (transform A T) u v = pair T (A u) (A v) := by
  have h (x : X) (i : I4) : A x i = ∑ j, x j * A (Atlas.e j) i := by
    have he : (∑ j, x j • Atlas.e j)=x := by ext; simp [Finset.sum_apply,Atlas.e]
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      (congrArg (fun y => A y i) he).symm
  rw [pair,pair]
  simp only [transform,pair,h u,h v,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma pair_six {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T u v = ∑ r, T (lead r) (tail r) * wedge u v r := by
  have hz (i : I4) : T i i=0 := by linarith only [ht i i]
  simp [pair,Six,Fin.sum_univ_succ,lead,tail,wedge,PureTrace.normalMinor,PureTrace.baseMinor,hz]
  rw [ht 0 1,ht 0 2,ht 0 3,ht 1 2,ht 3 1,ht 2 3]
  ring

lemma pair_basis (A : X →ₗ[ℝ] X) {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T (A u) (A v) =
      ∑ r, pair T (A (Atlas.e (lead r))) (A (Atlas.e (tail r))) * wedge u v r := by
  rw [← pair_transform]
  exact pair_six (T:=transform A T) (fun i j => pair_skew ht _ _) _ _

end Twisted.Metric10.CoreRow
end

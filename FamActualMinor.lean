import FamActualAdjustment
import FamPassRegular
import FamCoreRowWedge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)

def left (A : PointVec →ₗ[ℝ] PointVec) (i : Six) := A (Atlas.e (lead i))
def right (A : PointVec →ₗ[ℝ] PointVec) (i : Six) := A (Atlas.e (tail i))

theorem minor_axis (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec) (i j : Idx) :
    minor (A x) (A y) i j = ∑ a : Six, minor (left A a) (right A a) i j * wedge x y a := by
  let T := fun a b : Idx => Atlas.e i a * Atlas.e j b - Atlas.e j a * Atlas.e i b
  have h (a b : Idx) : T b a = -T a b := by unfold T; ring
  have eq (x y : PointVec) : Metric10.CoreRow.pair T x y = minor x y i j := by
    simp [Metric10.CoreRow.pair,T,Atlas.e,minor,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_ite]
  simp only [← eq]
  exact Metric10.CoreRow.pair_basis A h x y

theorem eval_axis (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec)
    (T : Idx → Idx → ℝ) :
    wedgeEval (A x) (A y) T =
      ∑ a : Six, wedgeEval (left A a) (right A a) T * wedge x y a := by
  unfold wedgeEval
  simp only [minor_axis A x y,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem eval_sum (x y : PointVec) (T : Six → Idx → Idx → ℝ) (d : Six → ℝ) :
    wedgeEval x y (fun i j => ∑ a : Six, T a i j * d a) =
      ∑ a : Six, wedgeEval x y (T a) * d a := by
  simp only [wedgeEval,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem six_formula (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec) (m : Pass.Packet) :
    wedgeSquare (A x) (A y) (Pass.curv m) =
      form (fun i j => Pass.pairing m (left A i) (right A i) (left A j) (right A j))
        (wedge x y) := by
  rw [wedgeSquare,eval_axis]
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [eval_axis A x y]
  rw [eval_sum _ _ (fun a k l => wedgeEval (left A a) (right A a) (Pass.curv m k l))
    (wedge x y),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

end Twisted.Actual
end

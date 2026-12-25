import FamRayScale
import FamEndFrameRead
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff

open Actual Atlas PacketChart Hopf.AngularCharts

def both (m : Mat6) (u v : Weighted.Six → ℝ) := ∑ i, ∑ j, m i j * u i * v j
def rotated (j : Bool) (m : Mat6) : Mat6 :=
  if j then fun i k => Probe.sign i * Probe.sign k * m (Probe.idx i) (Probe.idx k) else m

theorem pairing_formula (A : PointVec →ₗ[ℝ] PointVec) (x y u v : PointVec) (m : Pass.Packet) :
    Pass.pairing m (A x) (A y) (A u) (A v) =
      both (fun i j => Pass.pairing m (left A i) (right A i) (left A j) (right A j))
        (wedge x y) (wedge u v) := by
  rw [Pass.pairing,eval_axis]
  unfold both
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [eval_axis A u v]
  rw [eval_sum _ _ (fun a k l => wedgeEval (left A a) (right A a) (Pass.curv m k l))
    (wedge u v),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

theorem both_turn (j : Bool) (m : Mat6) (a b u v : PureTrace.V) :
    both (rotated j m) (wedge (EndFrame.frame j a) (EndFrame.frame j b))
      (wedge (EndFrame.frame j u) (EndFrame.frame j v)) =
      both m (wedge a b) (wedge u v) := by
  cases j
  · rfl
  let e := Equiv.ofBijective Probe.idx Probe.idx_bijective
  have hs (i : Weighted.Six) : Probe.sign i*Probe.sign i = 1 := by fin_cases i <;> norm_num [Probe.sign]
  unfold both
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun k => ?_
  simp only [rotated,EndFrame.frame,if_true,Probe.turn_signed]
  change _ = m (Probe.idx i) (Probe.idx k) * wedge a b (Probe.idx i) * wedge u v (Probe.idx k)
  calc
    _ = (Probe.sign i*Probe.sign i)*(Probe.sign k*Probe.sign k)*
      (m (Probe.idx i) (Probe.idx k)*wedge a b (Probe.idx i)*wedge u v (Probe.idx k)) := by ring
    _ = _ := by rw [hs,hs,one_mul,one_mul]

theorem wedge_axis (a : I4 → ℝ) (i r : Weighted.Six) :
    wedge (a (lead i) • Atlas.e (lead i)) (a (tail i) • Atlas.e (tail i)) r =
      if i = r then a (lead i) * a (tail i) else 0 := by
  fin_cases i <;> fin_cases r <;> norm_num [wedge,lead,tail,Atlas.e,PureTrace.normalMinor,
    PureTrace.baseMinor,Fin.ext_iff]

end Twisted.Inward
end

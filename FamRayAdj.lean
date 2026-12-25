import FamRayPencil
import FamRayDerivative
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

open ScaledBlocks (Mat perturbation axis scale)
def adj (R : Mat6) : Mat := Matrix.of fun i j =>
  R i.castSucc j.castSucc - (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨
    (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 2) then R 3 5 else 0)

theorem adj_symm (R : Mat6) (h : ∀ i j, R i j = R j i) (i j : Fin 5) :
    adj R i j = adj R j i := by
  simp only [adj,Matrix.of_apply]
  rw [h i.castSucc]
  congr 1
  split <;> split <;> first | rfl | omega

theorem adj_form (R : Mat6) (hs : ∀ i j, R i j = R j i) (v : Vec) :
    adjusted R v v = perturbation (adj R) v := by
  rw [adjusted_apply,add_self_div_two]
  simp [Actual.pair,perturbation,adj,Fin.sum_univ_succ,hs 5 3]
  ring

theorem adj_right (R : Mat6) (v : Vec) :
    adjusted R (Probe.undo v) (Probe.undo v) = adjusted (rotated true R) v v := by
  simp [adjusted_apply,Actual.pair,Probe.undo,rotated,Probe.idx,Probe.sign,Fin.sum_univ_succ]
  ring

theorem adj_upper (R : Mat6) (i j : Fin 5) (h : i ≤ j) :
    adj R i j = R i.castSucc j.castSucc -
      (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) then R 3 5 else 0) := by
  simp only [adj,Matrix.of_apply]
  have h' : ¬ (i = 1 ∧ j = 0) := by omega
  have h'' : ¬ (i = 4 ∧ j = 2) := by omega
  simp [h',h'']

theorem norm_symm (ε r x : ℝ) (o : Angular) (i j : Fin 5) :
    normalized ε r x o i j = normalized ε r x o j i := by
  fin_cases i <;> fin_cases j <;> rfl

def diagScale (f v : ℝ) : I4 → ℝ := ![1,f,v,1]

theorem prod_eq (f v : ℝ) (i : Fin 5) :
    prod (diagScale f v) i.castSucc = factors f v i := by
  fin_cases i <;> simp [prod,diagScale,lead,tail,factors]

theorem raised {f v : ℝ} {a : Point} {R : Mat6}
    (h : ∀ i j, a.raw i j = R i j * prod (diagScale f v) i * prod (diagScale f v) j)
    (i j : Fin 5) (hij : i ≤ j) :
    a.shifted i j = adj R i j * factors f v i * factors f v j := by
  rw [Point.shifted,adj_upper _ _ _ hij,h,h,prod_eq,prod_eq]
  split
  · next hz =>
      rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prod,diagScale,lead,tail,factors] <;> ring
  · simp

end Twisted.Inward
end

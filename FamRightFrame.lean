import FamMovingTail
/-! Transition from T,-V,-E,X on the right to the inward collar frame
N,-E,V,X. The two label conventions have opposite flat bivectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Weighted.Probe
open ScaledBlocks LabelExtension Filter Topology

def turn : PureTrace.V →ₗ[ℝ] PureTrace.V where
  toFun u := ![-u 0,u 2,-u 1,u 3]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro r u; funext i; fin_cases i <;> simp

def undo : Vec →ₗ[ℝ] Vec where
  toFun u := ![u 4,-u 2,u 1,u 3,-u 0]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro r u; funext i; fin_cases i <;> simp

def move (u : Vec) : Vec := ![-u 4,u 2,-u 1,u 3,u 0]

theorem move_undo (u : Vec) : move (undo u) = u := by
  funext i
  fin_cases i <;> simp [move,undo]

theorem undo_move (u : Vec) : undo (move u) = u := by
  funext i
  fin_cases i <;> simp [move,undo]

theorem wedge_turn (u v : PureTrace.V) :
    transverse (wedge (turn u) (turn v)) = move (transverse (wedge u v)) ∧
    wedge (turn u) (turn v) 5 = - wedge u v 5 := by
  constructor
  · funext i
    fin_cases i <;> simp [wedge,transverse,turn,move,PureTrace.normalMinor,
      PureTrace.baseMinor] <;> ring
  · simp [wedge,turn]; ring

theorem turn_metric (u v : PureTrace.V) : PureTrace.dot (turn u) (turn v) = PureTrace.dot u v := by
  simp [PureTrace.dot,turn]
  ring

def idx : Six → Six := ![4,2,1,3,0,5]
def sign : Six → ℝ := ![-1,1,-1,1,1,-1]

def right (p : Probe) : Probe where
  B := (p.B.comp undo).compl₂ undo
  H := fun i j => sign i*sign j*p.H (idx i) (idx j)
  fixed := p.fixed

theorem right_B (p : Probe) (u v : Vec) : p.right.B u v = p.B (undo u) (undo v) := rfl

theorem right_row (p : Probe) (v : Vec) :
    mixedRow p.right.H v = -mixedRow p.H (undo v) := by
  simp [mixedRow_apply,Fin.sum_univ_succ,right,idx,sign,undo,Fin.castSucc]
  ring

theorem right_definite (p : Probe) (h : p.definite) : p.right.definite := by
  intro v hv
  apply h (undo v)
  intro he
  apply hv
  rw [← move_undo v,he]
  funext i
  fin_cases i <;> simp [move]

theorem right_value (p : Probe) (h : p.definite) (hs : ∀ u v, p.B u v = p.B v u) :
    p.right.value = p.value := by
  have hp := exact_value p h hs
  have hr := exact_value p.right (right_definite p h) (fun u v => hs (undo u) (undo v))
  apply le_antisymm
  · obtain ⟨v,hv,he⟩ := hp.1
    refine hr.2 ⟨-move v,show -v 3 = 0 by simp [hv],?_⟩
    rw [right_B,right_row,map_neg,undo_move,map_neg,map_neg,map_neg,
      LinearMap.neg_apply,neg_neg,neg_neg]
    exact he
  · obtain ⟨v,hv,he⟩ := hr.1
    refine hp.2 ⟨-undo v,show -v 3 = 0 by exact neg_eq_zero.mpr (show v 3 = 0 from hv),?_⟩
    rw [right_B,right_row] at he
    simp only [map_neg,LinearMap.neg_apply,neg_neg]
    exact he

end Twisted.Weighted.Probe
end

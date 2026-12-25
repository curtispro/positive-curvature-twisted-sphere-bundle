import FamRightFrame
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Weighted.Probe
open ScaledBlocks LabelExtension Filter Topology

theorem turn_signed (u v : PureTrace.V) (i : Six) :
    wedge (turn u) (turn v) i = sign i * wedge u v (idx i) := by
  fin_cases i <;> simp [idx,sign,turn,wedge,PureTrace.normalMinor,PureTrace.baseMinor] <;> ring

theorem idx_bijective : Function.Bijective idx :=
  Function.Involutive.bijective (show Function.Involutive idx from by
    intro i; fin_cases i <;> rfl)

theorem right_form (p : Probe) (u v : PureTrace.V) :
    Weighted.form p.right.H (wedge (turn u) (turn v)) = Weighted.form p.H (wedge u v) := by
  let e := Equiv.ofBijective idx idx_bijective
  have hs (i : Six) : sign i * sign i = 1 := by fin_cases i <;> norm_num [sign]
  unfold Weighted.form
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  rw [turn_signed,turn_signed]
  change sign i * sign j * p.H (idx i) (idx j) * _ * _ =
    p.H (idx i) (idx j) * wedge u v (idx i) * wedge u v (idx j)
  calc
    _ = (sign i*sign i)*(sign j*sign j)*
      (p.H (idx i) (idx j) * wedge u v (idx i) * wedge u v (idx j)) := by ring
    _ = _ := by rw [hs,hs,one_mul,one_mul]

theorem right_regular {P : Domain → Probe} (h : Regular P) : Regular (right ∘ P) where
  pd _ hz := right_definite _ (h.pd _ hz)
  matrix u v n := h.matrix (undo u) (undo v) n
  row i j n := contDiffOn_const.mul (h.row (idx i) (idx j) n)
  fixed n := h.fixed n

def side (i : Bool) (p : Probe) := if i then p.right else p

theorem side_reg {P : Domain → Probe} (h : Regular P) (i : Bool) : Regular (side i ∘ P) := by
  cases i
  · exact h
  · exact right_regular h

theorem side_val (p : Probe) (h : p.definite) (hs : ∀ u v, p.B u v = p.B v u)
    (i : Bool) : (side i p).value = p.value := by
  cases i
  · rfl
  · exact p.right_value h hs

theorem side_symm (p : Probe) (hs : ∀ u v, p.B u v = p.B v u)
    (i : Bool) (u v : Vec) : (side i p).B u v = (side i p).B v u := by
  cases i
  · exact hs u v
  · exact hs (undo u) (undo v)

theorem side_fixed (p : Probe) (i : Bool) : (side i p).fixed = p.fixed := by cases i <;> rfl

end Twisted.Weighted.Probe
end

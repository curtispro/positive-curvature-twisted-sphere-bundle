import FamRightChange

/-! Curvature components can be read in the global coframe.
The shrinking weights are tested in the appropriate inward coframe. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Twisted.LeafChart
open Atlas Weighted Filter Topology LabelExtension Hopf Hopf.AngularCharts

structure Raw (d : Data) (c : Chart) (z : X) (p : Probe) where
  L : X →ₗ[ℝ] PureTrace.V
  metric : ∀ u v, PureTrace.dot (L u) (L v) = eval d.g c z u v
  back : ∀ u v, (z,u,v) ∈ unitFrames d.g c →
    let a := Weighted.transverse (wedge (L u) (L v))
    frameSection d.g d.h₁ 0 c (z,u,v) 0 = p.B a a
  first : ∀ u v, ∀ h : (z,u,v) ∈ unitFrames d.g c,
    deriv (N d.g d.h₁ (unitFrame d.g c (z,u,v) h)) 0 = form p.H (wedge (L u) (L v))

variable {d : Data} {p : Probe} {z : X} {c : Chart} {κ C η : ℝ}

def Raw.rotate (a : Raw d c z p) : Raw d c z p.right where
  L := Probe.turn.comp a.L
  metric u v := (Probe.turn_metric _ _).trans (a.metric u v)
  back u v h := by
    simp only [LinearMap.comp_apply,Probe.right_B,(Probe.wedge_turn _ _).1,Probe.undo_move]
    exact a.back u v h
  first u v h := by
    rw [a.first u v h,LinearMap.comp_apply,LinearMap.comp_apply,Probe.right_form]

def Raw.onSide (a : Raw d c z p) (i : Bool) : Raw d c z (Probe.side i p) := by
  cases i
  · exact a
  · exact a.rotate

structure Weights (κ C η : ℝ) (p : Probe) where
  x : ℝ
  w : ℝ
  radial : η ≤ x ∧ x ≤ 1
  weight : η ≤ w ∧ w ≤ 2
  blocks : Model κ x w (fun v => p.B v v)
  rows : Rows C x w p.H

def Weights.coframe (w : Weights κ C η p) (h : 0 < η) (a : Raw d c z p)
    (hz : Atlas.w z ≠ 0) : Coframe d.g d.h₁ κ C c z where
  basis := a.L
  metric := a.metric
  normal h := (hz h).elim
  x := w.x
  W₀ := w.w
  radius := ⟨h.le.trans w.radial.1,w.radial.2⟩
  weight := ⟨h.le.trans w.weight.1,w.weight.2⟩
  B v := p.B v v
  H := p.H
  blocks := w.blocks
  rows := w.rows
  curvature := a.back
  derivative := a.first

theorem Weights.control {R : ℝ} (w : Weights κ C η p) (h : 0 < η) (hp : p.definite)
    (hm : |p.fixed| ≤ R) : Probe.Controlled κ C R p :=
  ⟨hp,hm,w.x,w.w,⟨h.le.trans w.radial.1,w.radial.2⟩,
    ⟨h.le.trans w.weight.1,w.weight.2⟩,w.blocks,w.rows⟩

end Twisted.LeafChart
end

import FamRealMetricCover
import FamEndPatches

/-! The coframe on each inward end before the pole angle correction.
On the right the label and its tangent are mapped by the full gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Hopf.AngularCharts Glide Filter Topology Metric10 Weighted Schedule Spin
open TiltBound (depth)

def radial (j : Bool) (d : ℝ) := if j then -d else d
def frame (j : Bool) (v : PureTrace.V) := if j then Probe.turn v else v

def coords (a p ε r x : ℝ) (L : X → ℝ) (q : Label) (d : ℝ) (v : X) : PureTrace.V :=
  ![d,-(Real.sqrt (Background.fSquared x)*vert a p L q.val v),
    Real.sqrt (coeff ε r x)*beta a p q.val v,alpha a p q.val v]

variable {a p ε r t : ℝ} {G : Gluing a p}

theorem coform_at (h : Strict G) (ε r : ℝ) (ht : regular t) (j : Bool)
    (hx : depth j t ≤ 1) {s : ℝ → Label} {v : Params}
    (hd : HasDerivAt (fun w => (s w).val) v.2 0) (ho : 0 < orient G (t,(s 0).val)) :
    frame j (coform G ε r (t,(s 0).val) v) =
      coords a p ε r (depth j t) (l G j) (Q G j (s 0)) (radial j v.1) (dQ G j (s 0) v.2) := by
  cases j
  · obtain ⟨h₁,h₂⟩ := plane_left G ε r (z:=(t,(s 0).val)) ht ho hx v
    simp only [coords,frame,coform,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,depth,l,Q,dQ,radial,
      Bool.false_eq_true,if_false]
    rfl
  · have hh : 2 ≤ t := by change Real.pi-t ≤ 1 at hx; linarith [Real.pi_gt_three]
    obtain ⟨h₁,h₂⟩ := plane_right G ε r (z:=(t,(s 0).val)) ht ho hh v
    simp only [coords,frame,coform,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,depth,l,Q,dQ,radial,
      if_true,Probe.turn,Matrix.cons_val_zero,Matrix.cons_val_one,neg_neg,
      tran,vertical,LinearMap.comp_apply,G.restrict,h s v.2 hd]
    rfl

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
def data (Y : Adaptive u ρ B F) (n : ℕ) :=
  (Y.x n).tiltData (Adaptive.Active.bound Y n)

theorem basis (n : ℕ) (ε r : ℝ) (ht : regular t) (q : Label)
    (ho : Pass.OrientedAt Y n t q) (j : Bool) (hx : depth j t ≤ 1)
    {c : Chart} {x : X} (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (v : X) :
    let z := fderiv ℝ (inverseMap (e.A n) c) x v
    let G := data Y n
    frame j (e.basis n ε r c x v) = coords (u^2) (amplitude n) ε r (depth j t)
      (l G j) (Q G j q) (radial j z.1) (dQ G j q z.2) := by
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w x ≠ 0 := h.nonzero (q:=q) ht hp
  obtain ⟨s,hs,hd,_⟩ := read_path (e.diffeo n).2 c hw v
  have hh : s 0 = q := hs.trans (h.recover (q:=q) ht hw hp).2
  simp only [Adaptive.Active.basis,axes,if_neg hw,regBasis,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,h.inverseMap_recover (q:=q) ht hp]
  rw [← hh] at ho ⊢
  exact coform_at (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) ε r ht j hx
    (v:=fderiv ℝ (inverseMap (e.A n) c) x v) hd ho

end Twisted.EndFrame
end

import FamPassKoszulConstant

/-! Evaluation of the explicit pole tensor on the actual lifted fields.
The physical direction is rotated by the normal phase. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
open scoped ContDiff
variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip c.2 c x)
set_option quotPrecheck false
local notation "T" => (E e n c.2 c)
local notation "P" => (pole e n c.2 c)
local notation "D" => (radiusH e n c.2 c)
local notation "L" => (shift Y c.2 n)
local notation "G" => (data Y n)

theorem radiusH_eq (e : Y.Active) (n : ℕ) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) :
    radiusH e n c.2 c x = chartDepth c x := by
  rw [radiusH,pole_eq e n c.2 c hw,chartDepth_eq c hw]
  rfl

theorem strip_of_small (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (hs : chartDepth c x < 1) :
    strip c.2 c x := by
  rw [chartDepth_eq c hw] at hs
  exact ⟨hw,hs⟩

theorem angular_label {n : ℕ} (c : Chart) {x : X} (hw : Atlas.w x ≠ 0)
    (hs : chartDepth c x < 1/2) :
    (pole e n c.2 c x).2 = (Metric10.Q (data Y n) c.2 (inverseLabel (e.A n) c x hw)).val ∧
    label c x hw = spinI (-(shift Y c.2 n) (pole e n c.2 c x).2)
      (Metric10.Q (data Y n) c.2 (inverseLabel (e.A n) c x hw)) := by
  have he : Ends (e.A n) (data Y n) :=
    (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  rw [pole_eq e n c.2 c hw,← Metric10.end_label he c hw hs,Metric10.turn_at he]
  exact ⟨rfl,rfl⟩

include h hx in
theorem angular_E (hs : chartDepth c x < 1/2) (i : I4) :
    Lift.angular (u^2) (amplitude n) c x (T i x) = argH (-L (P x).2) i := by
  have he : Ends (e.A n) G :=
    (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  let v := T i x
  let z := fderiv ℝ (inverseMap (e.A n) c) x v
  let q := inverseLabel (e.A n) c x hx.1
  let q' := Metric10.Q G c.2 q
  let w' := Metric10.dQ G c.2 q z.2
  have hu : read (u^2) (amplitude n) L (P x).2 (fderiv ℝ P x v) = Atlas.e i :=
    C_E e h hx i
  rw [pole_eq e n c.2 c hx.1,pole_diff e n c.2 c hx.1,read_apply] at hu
  have ha : alpha (u^2) (amplitude n) q'.val w' = Atlas.e i 3 := congrFun hu 3
  have hb : beta (u^2) (amplitude n) q'.val w' = Atlas.e i 2 := congrFun hu 2
  obtain ⟨s,h₀,hd,_,h₁,h₂⟩ := Metric10.end_path (e.diffeo n).2 he c hx.1 hs v
  have hv := (Metric10.push_forms (s:=s) he c.2 hd).1
  rw [h₁,h₂,h₀] at hv
  change warp (u^2) (amplitude n) (label c x hx.1).val
      (Core.tangent (label c x hx.1).val (fderiv ℝ (ambientCoords c) x v).2) =
    Pole.rotate (-(2*Metric10.shift G c.2 q))
      ![alpha (u^2) (amplitude n) q'.val w',beta (u^2) (amplitude n) q'.val w'] at hv
  rw [ha,hb] at hv
  rw [pole_eq e n c.2 c hx.1]
  exact hv

theorem tangential_eval (n : ℕ) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0)
    (hs : chartDepth c x ≤ First9.width) (v w : X) :
    eval (e.first n) c x v w = chartDepth c x *
      Pass.pole (branchH c.2) (label c x hw) Pole.axis
        (Lift.angular (u^2) (amplitude n) c x v) (Lift.angular (u^2) (amplitude n) c x w) := by
  have he : e.first n c x = Lift.tangential (u^2) (amplitude n) c x :=
    funext fun i => funext fun j => Metric10.PolarFirst.chosen e n c hs i j
  have hv : eval (e.first n) c x v w =
      eval (Lift.tangential (u^2) (amplitude n)) c x v w := by simp only [eval,he]
  rw [hv,Lift.tangential,Kernel9.eval_add,Lift.eval_lift,Lift.eval_lift,
    Lift.valueAt,Lift.valueAt,dif_pos hw,dif_pos hw]
  have ht := hs.trans_lt First9.width_spec.2.1
  rw [chartDepth_eq c hw] at ht ⊢
  split at ht
  · next hc =>
      obtain ⟨h₁,h₂,_⟩ := Kernel9.right_profiles (t:=time c x) (by linarith)
      simp [h₁,h₂,branchH,hc,Pass.pole]
  · next hc =>
      obtain ⟨h₁,h₂,_⟩ := Kernel9.left_profiles ht
      simp [h₁,h₂,branchH,hc,Pass.pole]

include h hx in
theorem entryH_eval (hs : chartDepth c x ≤ First9.width) (i k : I4) :
    eval (e.first n) c x (T i x) (T k x) = D x * entryH e n c.2 c i k x := by
  have hu : chartDepth c x < 1/2 := by linarith [First9.width_spec.2.1]
  obtain ⟨h₁,h₂⟩ := angular_label e (n:=n) c hx.1 hu
  rw [tangential_eval e n c hx.1 hs,angular_E e h hx hu,angular_E e h hx hu,
    entryH,radiusH_eq e n c hx.1,h₂,h₁,angularH_eq]

end Twisted.EndFrame
end


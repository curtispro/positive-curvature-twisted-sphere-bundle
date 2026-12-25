import FamEndFrameAngular
import FamPassKoszulBase

/-! Smooth polar coordinates on a punctured affine chart. The physical
spin label is read before the angle correction at each pole. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open TiltBound (depth)
open Metric10 (dQ Q)
open scoped ContDiff

variable {a p : ℝ} (G : Gluing a p) (j : Bool)

def change (z : Params) : Params := (depth j z.1, if j then G.R z.2 else z.2)
theorem change_smooth : ContDiff ℝ ∞ (change G j) := by
  cases j
  · exact contDiff_id
  · exact (contDiff_const.sub contDiff_fst).prodMk
      ((contDiff_infty.mpr G.mapSmooth).comp contDiff_snd)

theorem change_eq (t : ℝ) (q : Label) :
    change G j (t,q.val) = (depth j t,(Q G j q).val) := by
  cases j
  · rfl
  · exact Prod.ext rfl (G.restrict q)

theorem change_diff (t : ℝ) (q : Label) (v : Params) :
    fderiv ℝ (change G j) (t,q.val) v = (radial j v.1,dQ G j q v.2) := by
  cases j
  · change fderiv ℝ (id : Params → Params) _ _ = _
    rw [fderiv_id]
    rfl
  · have h : HasFDerivAt (𝕜:=ℝ) (Prod.fst : Params → ℝ) _ (t,q.val) := hasFDerivAt_fst
    have h' : HasFDerivAt (𝕜:=ℝ) (Prod.snd : Params → X) _ (t,q.val) := hasFDerivAt_snd
    have hh := (h.const_sub Real.pi).prodMk
      ((((G.mapSmooth 1).differentiable le_rfl q.val).hasFDerivAt).comp (t,q.val) h')
    exact DFunLike.congr_fun hh.fderiv v

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
  (n : ℕ) (j : Bool) (c : Chart) {x : X}

def pole : X → Params := change (data Y n) j ∘ inverseMap (e.A n) c

theorem pole_smooth (hw : Atlas.w x ≠ 0) : ContDiffAt ℝ ∞ (pole e n j c) x :=
  (change_smooth _ _).contDiffAt.comp _ (inverseMap_smooth (e.diffeo n).2 c hw)

theorem pole_eq (hw : Atlas.w x ≠ 0) :
    pole e n j c x = (depth j (time c x),(Q (data Y n) j (inverseLabel (e.A n) c x hw)).val) := by
  rw [pole,Function.comp_apply,inverseMap_eq _ _ hw,change_eq]

theorem pole_diff (hw : Atlas.w x ≠ 0) (v : X) :
    let z := fderiv ℝ (inverseMap (e.A n) c) x v
    fderiv ℝ (pole e n j c) x v =
      (radial j z.1,dQ (data Y n) j (inverseLabel (e.A n) c x hw) z.2) := by
  rw [pole,fderiv_comp _ ((change_smooth _ _).differentiable (by simp) _)
    ((inverseMap_smooth (e.diffeo n).2 c hw).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,inverseMap_eq _ _ hw,change_diff]

theorem pole_tangent (hw : Atlas.w x ≠ 0) (v : X) :
    (pole e n j c x).2 ⬝ᵥ (fderiv ℝ (pole e n j c) x v).2 = 0 := by
  obtain ⟨s,hs,hd,_⟩ := Metric10.read_path (e.diffeo n).2 c hw v
  have h := Metric10.path_tangent (Metric10.dQ_path (data Y n) j hd)
  rw [hs] at h
  rw [pole_eq e n j c hw,pole_diff e n j c hw]
  exact h

theorem pole_read {t : ℝ} (ht : regular t) (q : Label)
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    pole e n j c x = (depth j t,(Q (data Y n) j q).val) := by
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  rw [pole,Function.comp_apply,h.inverseMap_recover (q:=q) ht hp,change_eq]

theorem pole_regular (hw : Atlas.w x ≠ 0) : regular (pole e n j c x).1 := by
  rw [pole_eq e n j c hw]
  cases j
  · exact time_regular c hw
  · exact Gauge9.reflected_regular (time_regular c hw)

def strip (j : Bool) (c : Chart) (x : X) : Prop := Atlas.w x ≠ 0 ∧ depth j (time c x) < 1

theorem strip_near (hx : strip j c x) : ∀ᶠ y in 𝓝 x, strip j c y := by
  have h : Continuous (depth j) := by unfold depth; cases j <;> simp <;> fun_prop
  exact (w_smooth.continuous.continuousAt.eventually_ne hx.1).and
    ((h.continuousAt.comp (time_smooth c hx.1).continuousAt).eventually (gt_mem_nhds hx.2))

end Twisted.EndFrame
end

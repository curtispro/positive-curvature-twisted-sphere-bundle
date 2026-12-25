import FamEndFrameLift
import FamPassKoszulRadial

/-! The four affine vector fields are mapped to N,A,V,U by the
differential of the inward coordinates. The unnormalized diagonal
entries are exactly 1, f², b and 1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open Weighted (Probe)
open scoped ContDiff

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
    {n : ℕ} {j : Bool} {c : Chart} {x : X}

structure Ready (Y : Adaptive u ρ B F) (n : ℕ) : Prop where
  orient : Pass.Oriented Y n
  positive : ∀ j (q : Label), 0 < den (shift Y j n) q.val

theorem ready_eventual (Y : Adaptive u ρ B F) : ∀ᶠ n in atTop, Ready Y n :=
  ((Pass.oriented_eventual Y).and (den_eventual Y)).mono fun _ h => ⟨h.1,h.2⟩

theorem shift_smooth (Y : Adaptive u ρ B F) (n : ℕ) (j : Bool) : ContDiff ℝ ∞ (shift Y j n) := by
  cases j
  · exact contDiff_infty.mpr (data Y n).leftSmooth
  · exact contDiff_infty.mpr (data Y n).rightSmooth

theorem shift_inv (Y : Adaptive u ρ B F) (n : ℕ) (j : Bool) (s : ℝ) (q : Label) :
    shift Y j n (flow (u^2) (amplitude n) s q).val = shift Y j n q.val := by
  cases j
  · exact (data Y n).leftInv s q
  · exact (data Y n).rightInv s q

variable (h : Ready Y n) (hx : strip j c x)
local notation "P" => (pole e n j c)
local notation "D" => (shift Y j n)

include h hx in
theorem E_smooth (i : I4) : ContDiffAt ℝ ∞ (E e n j c i) x :=
  lift_smooth _ (sq_pos_of_pos Y.hu) (shift_smooth Y n j) (pole_smooth e n j c hx.1)
    (injective e n j c h.orient hx) i

include h hx in
theorem C_E (i : I4) : C e n j c x (E e n j c i x) = Atlas.e i :=
  coframe_lift _ (injective e n j c h.orient hx) i

include h hx in
theorem E_pole (i : I4) : fderiv ℝ P x (E e n j c i x) = dirs (u^2) (amplitude n) D (P x).2 i := by
  let q := Metric10.Q (data Y n) j (inverseLabel (e.A n) c x hx.1)
  have hq : (P x).2 = q.val := congrArg Prod.snd (pole_eq e n j c hx.1)
  have ht := pole_tangent e n j c hx.1 (E e n j c i x)
  have hw : read (u^2) (amplitude n) D (P x).2 (fderiv ℝ P x (E e n j c i x)) = Atlas.e i :=
    C_E e h hx i
  rw [hq] at ht hw ⊢
  have hs := contDiff_infty.mp (shift_smooth Y n j) 1
  have hi := shift_inv Y n j
  exact read_unique (sq_pos_of_pos Y.hu) hs hi q (h.positive j q).ne' ht
    (dirs_tangent _ _ _ q i) (hw.trans (read_dirs (sq_pos_of_pos Y.hu) hs hi q
      (h.positive j q).ne' i).symm)

include h hx in
theorem E_frame (ε r : ℝ) (i : I4) :
    frame j (e.basis n ε r c x (E e n j c i x)) = scale ε r (P x).1 (Atlas.e i) := by
  rw [← scale_C e n j c h.orient hx,C_E e h hx]

theorem frame_dot (j : Bool) (v w : X) : PureTrace.dot (frame j v) (frame j w) = PureTrace.dot v w := by
  cases j
  · rfl
  · exact Probe.turn_metric _ _

theorem scale_dot (ε r : ℝ) {t : ℝ} (ht : regular t) (i k : I4) :
    PureTrace.dot (scale ε r t (Atlas.e i)) (scale ε r t (Atlas.e k)) =
      if i = k then (![1,Background.fSquared t,Metric10.coeff ε r t,1] i : ℝ) else 0 := by
  have hf := Real.mul_self_sqrt (Metric10.fs_pos ht).le
  have hb := Real.mul_self_sqrt (Metric10.coeff_pos ε r ht).le
  fin_cases i <;> fin_cases k <;> simp [PureTrace.dot,scale,Atlas.e,hf,hb]

include h hx in
theorem E_reads {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    Reads (e.background n ε r) c (E e n j c)
      (diag (Radial.lengths (fun z => Background.fSquared (P z).1)
        (fun z => Metric10.coeff ε r (P z).1))) x := by
  have hg := Metric10.normalized (sq_pos_of_pos Y.hu) (data Y n) (e.diffeo n).2 he hr h.orient
  filter_upwards [strip_near j c hx] with y hy i k
  have heq (v w : X) : PureTrace.dot (e.basis n ε r c y v) (e.basis n ε r c y w) =
      eval (e.background n ε r) c y v w := hg.metric _ _ _ _
  rw [← heq,← frame_dot j,E_frame e h hy,E_frame e h hy,scale_dot ε r (pole_regular e n j c hy.1)]
  fin_cases i <;> rfl

end Twisted.EndFrame
end

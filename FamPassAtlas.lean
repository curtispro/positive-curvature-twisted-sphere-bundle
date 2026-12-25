import FamPassPole

/-! The differential of the chosen chart on both physical collars, applied
to all four frame vectors. The identities are in the selected affine chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Hopf.AngularCharts
open Geo Geo.Koszul Pole End8
open scoped ContDiff

def frameCurve (q : Label) (i : Idx) (s : ℝ) : Label :=
  Classical.choose (path_label q i s)

theorem frameCurve_eq (t : ℝ) (q : Label) (i : Idx) (s : ℝ) :
    (frameCurve q i s).val = (framePath t q i s).2 := by
  rw [frameCurve,← Classical.choose_spec (path_label q i s)]
  fin_cases i <;> rfl

theorem curve_zero (q : Label) (i : Idx) : frameCurve q i 0 = q :=
  Subtype.ext ((frameCurve_eq 0 q i 0).trans (congrArg Prod.snd (framePath_zero _ _ _)))

theorem curve_hasDerivAt (t : ℝ) (q : Label) (i : Idx) :
    HasDerivAt (fun s => ((framePath t q i s).1,(frameCurve q i s).val))
      (frameVelocity q i) 0 := by
  simp_rw [frameCurve_eq t]
  exact framePath_hasDerivAt t q i

variable {a p t : ℝ} {A : ℝ → Label ≃ Label}
  (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
  (ht : regular t) (q : Label)

include hf hi ht in
theorem read_push (i : Idx) : Glide.pull A t q (Glide.push A t q (frameVelocity q i)) =
    frameVelocity q i :=
  (along_path hf hi (τ:=fun s => (framePath t q i s).1) (σ:=frameCurve q i)
    (curve_hasDerivAt t q i) ht (congrArg Prod.fst (framePath_zero _ _ _)) (curve_zero q i)).2

local notation "Cyl" => Glide.cylinder ha p hf hi

include ht in
theorem read_angular (i : Idx) {P : Atlas.X → Atlas.X}
    (hP : Differentiable ℝ P)
    (he : ∀ᶠ r in 𝓝 t, ∀ y : Label, (A r y).val = P y.val) :
    Lift.angular a p ((Cyl).chart t q) ((Cyl).point t q)
      (Glide.push A t q (frameVelocity q i)) =
        distorted a p (P q.val) (fderiv ℝ P q.val (frameVelocity q i).2) := by
  let τ s := (framePath t q i s).1
  have hτ : τ 0 = t := congrArg Prod.fst (framePath_zero _ _ _)
  have hq : A (τ 0) (frameCurve q i 0) = A t q := by rw [hτ,curve_zero]
  have hp := (along_path hf hi (τ:=τ) (σ:=frameCurve q i)
    (curve_hasDerivAt t q i) ht hτ (curve_zero q i)).1
  have hd : HasDerivAt (fun s => (τ s,(A (τ s) (frameCurve q i s)).val))
      ((frameVelocity q i).1, fderiv ℝ P q.val (frameVelocity q i).2) 0 := by
    apply ((framePath_hasDerivAt t q i).fst.prodMk (path_deriv q i hP)).congr_of_eventuallyEq
    have hc : Tendsto τ (𝓝 0) (𝓝 t) := by
      have h := (framePath_hasDerivAt t q i).continuousAt.fst
      exact hτ ▸ (show Tendsto τ (𝓝 0) (𝓝 (τ 0)) from h)
    filter_upwards [hc.eventually he] with s hs
    rw [hs,← frameCurve_eq 0]
    rw [hq,hτ,framePath_zero,framePath_zero,he.self_of_nhds]
  have hu := Lift.ambient_path (τ:=τ) (σ:=fun s => A (τ s) (frameCurve q i s))
    ht hτ hq hd hp
  have hv : Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)) =
      P q.val := (congrArg Prod.snd (Hopf.ambient_recover (q:=A t q) ht (.refl _ _))).trans
    (he.self_of_nhds q)
  change warp a p (Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)))
    (Core.tangent (Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)))
    (fderiv ℝ (Hopf.ambientCoords (Hopf.chart (A t q))) (Hopf.point (Hopf.ρ t) (A t q))
      (Glide.push A t q (frameVelocity q i))).2) = _
  rw [hu,hv]
  rfl

include ht in
theorem read_lift (s : Side) (i j : Idx) {P : Atlas.X → Atlas.X}
    (hP : Differentiable ℝ P)
    (he : profile s t ≠ 0 → ∀ᶠ r in 𝓝 t, ∀ y : Label, (A r y).val = P y.val) :
    Atlas.eval (Lift.lift a p (profile s) (pole s)) ((Cyl).chart t q) ((Cyl).point t q)
      (Glide.push A t q (frameVelocity q i)) (Glide.push A t q (frameVelocity q j)) =
        lifted a p s P i j (t,q.val) := by
  rw [Lift.eval_selected ha hf hi _ _ ht,lifted,evalPole]
  by_cases h : profile s t = 0
  · simp [h]
  rw [read_angular ha hf hi ht q i hP (he h),read_angular ha hf hi ht q j hP (he h),
    ← (he h).self_of_nhds q,poleTensor_eq,asContinuous_apply]
  rfl

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

include ht in
theorem poleMap_germ (n : ℕ) (s : Side) (h : profile s t ≠ 0) :
    ∀ᶠ r in 𝓝 t, ∀ y : Label, (e.A n r y).val = poleMap Y s n y.val := by
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  cases s
  · have hl : t < 1/2 := lt_of_not_ge fun h' => h (Kernel9.bMinus_zero h')
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds hl] with r hr hl'
    intro y
    exact congrArg Subtype.val (he.left r hr hl' y)
  · have hu : Real.pi-1/2 < t := lt_of_not_ge fun h' => h (Kernel9.bPlus_zero h')
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds hu] with r hr hu'
    intro y
    simp only [poleMap,spun,branch,rightMap_eq]
    exact congrArg Subtype.val (he.right r hr hu' y)

def axisVector (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) (i : Idx) :=
  Glide.push (e.A n) t q (frameVelocity q i)

include ht in
theorem axis_read (n : ℕ) (i : Idx) :
    Glide.pull (e.A n) t q (axisVector e n t q i) = frameVelocity q i :=
  read_push (e.diffeo n).1 (e.diffeo n).2 ht q i

include ht in
theorem pole_read (n : ℕ) (s : Side) (i j : Idx) :
    Atlas.eval (Lift.lift (u^2) (amplitude n) (profile s) (pole s))
      ((e.chart n).chart t q) ((e.chart n).point t q)
      (axisVector e n t q i) (axisVector e n t q j) = liftAt Y n s i j (t,q.val) :=
  read_lift (sq_pos_of_pos Y.hu) (e.diffeo n).1 (e.diffeo n).2 ht q s i j
    ((poleMap_smooth Y s n).differentiable (by simp)) (poleMap_germ ht e n s)

end Twisted.Pass
end

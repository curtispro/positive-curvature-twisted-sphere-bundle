import FamEndFrameAtlas

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Recover the six by six matrix of the actual probe, using unit
    vectors in the affine chart. The right collar carries the signed
    permutation of the six components. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Atlas PacketChart Hopf.AngularCharts Filter Topology Weighted Schedule Spin
open Metric10.CoreRow (lead tail Axes)
open Metric10.PolarRows (H coordinates R4_derivative)
open TiltBound (depth)
open EndFrame (Ready E strip)
open Background (fSquared)

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))

private lemma frame_smul (j : Bool) (s : ℝ) (v : X) :
    EndFrame.frame j (s • v) = s • EndFrame.frame j v := by
  cases j
  · rfl
  exact Probe.turn.map_smul s v

include hp ht h hx in
theorem unit_axes :
    ∃ W : Axes, (∀ i, EndFrame.frame j (C (W i)) = Atlas.e i) ∧
      coordinates (H g₀ g₁ c x) W = (Probe.side j p₀).H := by
  have h₁ : regular (depth j t) := by
    have hu := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at hu
    exact hu
  have hn (i : I4) : D i ≠ 0 := by
    have hf := Real.sqrt_pos.mpr (Metric10.fs_pos h₁)
    have hb := Real.sqrt_pos.mpr (Metric10.coeff_pos (ε n) (r n) h₁)
    fin_cases i <;> simp [diagScale,hf.ne',hb.ne']
  refine ⟨fun i => (D i)⁻¹ • T i x,?_,?_⟩
  · intro i
    rw [map_smul,frame_smul,axes e n ht q hp j h hx i ε r,inv_smul_smul₀ (hn i)]
  funext k l
  have ha := slopes e he hr n ht q hp j h hx k l
  unfold component at ha
  rw [R4_derivative (e.background_metric n (he n) (hr n)) (e.variation n)] at ha
  simp only [coordinates,Metric10.CoreRow.quad_scalar,ha,prod]
  field_simp [hn]

end Twisted.Inward

/-! Transfer the affine chart estimate to the actual probe on a closed
    collar, using a bounded affine representative adapted to its end. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Atlas Hopf Filter Topology Weighted Schedule Spin LeafChart
open Metric10.CoreRow (Axes)
open Metric10.PolarRows (H coordinates Ordinary ball)
open TiltBound (Valid depth width sample)

def ChartRows (u C δ : ℝ) : Prop :=
  ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < δ →
    ∀ W : Axes, (∀ i, EndFrame.frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) →
      Ordinary C (chartDepth c x) (coordinates (H (e.background n ε b) (e.first n) c x) W)

theorem ordinary_transfer {u C δ : ℝ} (hd : 0 < δ) (h : ChartRows u C δ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
      ∀ᶠ n in atTop, ∀ {ε : ℝ} (he : Valid ε), ∀ j t, regular t → depth j t ≤ a → ∀ q : Label,
        Ordinary C (depth j t) (Probe.side j (sample he e n (t,q.val))).H := by
  obtain ⟨b,hb,hb₁,hc⟩ := chart_margin
  refine ⟨min b (δ/2),lt_min hb (half_pos hd),(min_le_left _ _).trans_lt hb₁,?_⟩
  intro ρ B Q Y e
  filter_upwards [h e,EndFrame.ready_eventual Y] with n hn hr ε he j t ht hz q
  obtain ⟨c,x,hx,hp,hs,hj,h₁⟩ := bounded_chart e n ht q j hb₁ hc (hz.trans (min_le_left _ _))
  subst j
  obtain ⟨W,hW,h₂⟩ := unit_axes e (ε:=fun _ => ε) (width he) tol_pos n ht q hp c.2 hr hs
  have hδ : chartDepth c x < δ :=
    h₁.trans_lt ((hz.trans (min_le_right _ _)).trans_lt (half_lt_self hd))
  have hw := hn he (tol_pos n) c x hx hs.1 hδ W hW
  rw [h₁,h₂] at hw
  exact hw

end Twisted.Inward

/-! The three angular coefficients in the unscaled frame. The bound
comes from the original smooth pole tensors on the compact sphere.
Rotating either the frame or the normal angle costs no growing factor. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Glide End8 Filter Topology Schedule Spin
open scoped Pole

def branchH (j : Bool) : Side := if j then .plus else .minus
def argH (θ : ℝ) (i : I4) : Pole.Pair :=
  Pole.rotate (-(2*θ)) ![Atlas.e i 3,Atlas.e i 2]
def angularH (j : Bool) (L : X → ℝ) (i k : I4) (y : X) :=
  Pass.poleTensor (branchH j) (rotateI (-L y) y) Pole.axis (argH (-L y) i) (argH (-L y) k)

theorem angularH_eq (j : Bool) (L : X → ℝ) (i k : I4) (q : Label) :
    angularH j L i k q.val =
      Pass.pole (branchH j) (spinI (-L q.val) q) Pole.axis
        (argH (-L q.val) i) (argH (-L q.val) k) := by
  rw [angularH,show rotateI (-L q.val) q.val = (spinI (-L q.val) q).val from rfl,
    Pass.poleTensor_eq,Pole.asContinuous_apply]

theorem argH_smooth (i : I4) : ContDiff ℝ ∞ (fun θ => argH θ i) := by
  refine contDiff_pi.mpr fun l => ?_
  fin_cases l <;> simp [argH,Pole.rotate] <;> fun_prop

theorem angularH_smooth (j : Bool) {L : X → ℝ} (h : ContDiff ℝ ∞ L) (i k : I4) :
    ContDiff ℝ ∞ (angularH j L i k) := by
  have hv := ((Pass.poleTensor_smooth (branchH j)).comp
    (rotateI_smooth.comp (h.neg.prodMk contDiff_id))).clm_apply (contDiff_const (c:=Pole.axis))
  exact (hv.clm_apply ((argH_smooth i).comp h.neg)).clm_apply ((argH_smooth k).comp h.neg)

theorem argH_zero (θ : ℝ) (i : I4) (hi : i = 0 ∨ i = 1) : argH θ i = 0 := by
  funext m
  rcases hi with rfl|rfl <;> fin_cases m <;> simp [argH,Atlas.e,Pole.rotate]

theorem argH_norm (θ : ℝ) (i : I4) : argH θ i ∈ Metric.closedBall (0:Pole.Pair) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  fin_cases i <;> fin_cases l <;>
    simp [argH,Pole.rotate,Atlas.e,Real.norm_eq_abs,Real.abs_sin_le_one,Real.abs_cos_le_one]

theorem angularH_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j L i k (q : Label), |angularH j L i k q.val| ≤ C := by
  letI : CompactSpace Label := compact_labels
  let S := (Set.univ : Set Label) ×ˢ
    (Metric.closedBall (0:Pole.Pair) 1 ×ˢ Metric.closedBall (0:Pole.Pair) 1)
  have hc : IsCompact S := isCompact_univ.prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))
  let f := fun z : Label × Pole.Pair × Pole.Pair => fun j : Bool =>
    Pass.poleTensor (branchH j) z.1.val Pole.axis z.2.1 z.2.2
  have hf : Continuous f := by
    refine continuous_pi fun j => ?_
    exact ((((Pass.poleTensor_smooth (branchH j)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_const).clm_apply
        continuous_snd.fst).clm_apply continuous_snd.snd
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro j L i k q
  let z := (spinI (-L q.val) q,argH (-L q.val) i,argH (-L q.val) k)
  have hz : z ∈ S := ⟨Set.mem_univ _,argH_norm _ _,argH_norm _ _⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f z) j).trans ((hC z hz).trans (le_max_left _ _))

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) (n : ℕ) (j : Bool) (c : Chart) {x : X}

def radiusH (x : X) := (pole e n j c x).1
def entryH (i k : I4) (x : X) := angularH j (shift Y j n) i k (pole e n j c x).2

theorem entryH_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
      (e : Y.Active) n j c (x : X), Atlas.w x ≠ 0 → ∀ i k, |entryH e n j c i k x| ≤ C := by
  obtain ⟨C,hC,h⟩ := angularH_bound
  refine ⟨C,hC,?_⟩
  intro u ρ K F Y e n j c x hx i k
  rw [entryH,pole_eq e n j c hx]
  exact h _ _ _ _ _

end Twisted.EndFrame

/-! The angular coefficients are constant in inward depth. The first
variation in the radial block therefore has exactly zero second
radial derivative throughout the common strip. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Glide End8 Filter Topology Schedule Spin

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "D" => (radiusH e n j c)

include h hx in
theorem radiusH_scalar : Scalar T 0 x D 1 := by
  have hp := (pole_smooth e n j c hx.1).differentiableAt (by simp)
  refine ⟨hp.fst,?_⟩
  have H := congrArg Prod.fst (E_pole e h hx 0)
  unfold dir radiusH
  rw [hp.hasFDerivAt.fst.fderiv]
  exact H

include h hx in
theorem entryH_scalar (i k : I4) : Scalar T 0 x (entryH e n j c i k) 0 := by
  have hp := (pole_smooth e n j c hx.1).differentiableAt (by simp)
  have ha := (angularH_smooth j (shift_smooth Y n j) i k).differentiable (by simp)
  have hd := (ha (P x).2).hasFDerivAt.comp x hp.hasFDerivAt.snd
  refine ⟨hd.differentiableAt,?_⟩
  have H : (fderiv ℝ P x (T 0 x)).2 = 0 := congrArg Prod.snd (E_pole e h hx 0)
  unfold dir
  rw [show entryH e n j c i k = angularH j (shift Y j n) i k ∘ (fun y => (P y).2) from rfl,
    hd.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (angularH j (shift Y j n) i k) (P x).2 (fderiv ℝ P x (T 0 x)).2 = 0
  rw [H,map_zero]

variable {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
local notation "b" => (fun y => Metric10.coeff ε r (D y))

include h hx he hr in
theorem radial_derivative : dir T 0 b x = deriv (Metric10.coeff ε r) (D x) := by
  have ha := radiusH_scalar e h hx
  have hd := ((Metric10.coeff_smooth he hr).differentiable (by simp) (D x)).hasDerivAt
  have hf := hd.comp_hasFDerivAt x ha.diff.hasFDerivAt
  change fderiv ℝ (Metric10.coeff ε r ∘ D) x (T 0 x) = _
  rw [hf.fderiv]
  change deriv (Metric10.coeff ε r) (D x) * dir T 0 D x = _
  rw [ha.eq,mul_one]

include h hx he hr in
theorem radial_law {B : Brackets} (hE : LocalFrame T B x)
    (hB : ∀ᶠ y in 𝓝 x, Radial.Normal B y) :
    Radial.Law T B x b D (entryH e n j c 2 2) (entryH e n j c 2 3) (entryH e n j c 3 3) := by
  have hu := strip_near j c hx
  refine ⟨hE,hB,hu.mono (fun _ hy => radiusH_scalar e h hy),
    hu.mono (fun _ hy => entryH_scalar e h hy _ _),hu.mono (fun _ hy => entryH_scalar e h hy _ _),
    hu.mono (fun _ hy => entryH_scalar e h hy _ _),?_⟩
  exact (contDiff_infty.mp (Metric10.coeff_smooth he hr) 2).contDiffAt.comp
    (f:=D) x (contDiffAt_infty.mp (pole_smooth e n j c hx.1).fst 2)

end Twisted.EndFrame

/-! Evaluation of the explicit pole tensor on the actual lifted fields.
The physical direction is rotated by the normal phase. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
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

/-! Exterior differentiation after pullback by a smooth map from the
affine chart. The second derivatives of the map cancel by symmetry. -/
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology

def comm (F : Fields) (i j : I4) (x : X) := dir F i (F j) x - dir F j (F i) x

theorem comm_map {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Fields} {x : X} {Q : X → Y} (hf : ∀ i, DifferentiableAt ℝ (F i) x)
    (hQ : ContDiffAt ℝ 2 Q x) (i j : I4) :
    dir F i (dir F j Q) x - dir F j (dir F i Q) x = fderiv ℝ Q x (comm F i j x) := by
  have h := (hQ.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hd (a b : I4) :
      dir F a (dir F b Q) x =
        fderiv ℝ (fderiv ℝ Q) x (F a x) (F b x) + fderiv ℝ Q x (dir F a (F b) x) := by
    unfold dir
    rw [fderiv_clm_apply h (hf b)]
    simp [add_comm]
  rw [hd,hd,hQ.isSymmSndFDerivAt (by norm_num) (F i x) (F j x),
    add_sub_add_left_eq_sub,comm,map_sub]

structure One where
  f : X → X → ℝ
  add : ∀ x y v, f x (y+v) = f x y + f x v
  mul : ∀ x y (t : ℝ), f x (t • y) = t * f x y
  diff : Differentiable ℝ (Function.uncurry f)

namespace One
variable (w : One)
def exterior (x u v : X) :=
  deriv (fun s : ℝ => w.f (x + s • u) v) 0 - deriv (fun s : ℝ => w.f (x + s • v) u) 0

theorem sub (x u v : X) : w.f x (u-v) = w.f x u - w.f x v := by
  rw [eq_sub_iff_add_eq,← w.add,sub_add_cancel]

theorem position (x y u : X) :
    fderiv ℝ (Function.uncurry w.f) (x,y) (u,0) =
      deriv (fun s : ℝ => w.f (x + s • u) y) 0 := by
  have h : HasDerivAt (fun s : ℝ => (x+s • u,y)) (u,0) 0 := by
    exact (((hasDerivAt_id' _).smul_const u).const_add x |>.prodMk (hasDerivAt_const _ y)).congr_deriv
      (by simp)
  have h' := (w.diff ((x + (0:ℝ) • u),y)).hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def,zero_smul,add_zero] using h'.deriv.symm

theorem velocity (x y v : X) : fderiv ℝ (Function.uncurry w.f) (x,y) (0,v) = w.f x v := by
  have h : HasDerivAt (fun s : ℝ => (x,y+s • v)) (0,v) 0 := by
    exact ((hasDerivAt_const _ x).prodMk (((hasDerivAt_id' _).smul_const v).const_add y)).congr_deriv
      (by simp)
  have h' := (w.diff (x,(y + (0:ℝ) • v))).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Function.comp_def,zero_smul,add_zero,Function.uncurry_apply_pair,w.add,w.mul] at h'
  exact h'.unique (((hasDerivAt_id' _).mul_const (w.f x v)).const_add (w.f x y) |>.congr_deriv
    (by simp))

theorem both (x y u v : X) :
    fderiv ℝ (Function.uncurry w.f) (x,y) (u,v) =
      deriv (fun s : ℝ => w.f (x + s • u) y) 0 + w.f x v := by
  rw [show (u,v) = ((u,0) : X × X)+(0,v) by simp,map_add,position,velocity]

variable {F : Fields} {Q : X → X} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (F i) x) (hQ : ContDiffAt ℝ 2 Q x)

include hf hQ in
theorem transport (i j : I4) :
    dir F i (fun z => w.f (Q z) (dir F j Q z)) x =
      deriv (fun s : ℝ => w.f (Q x + s • dir F i Q x) (dir F j Q x)) 0 +
      w.f (Q x) (dir F i (dir F j Q) x) := by
  have hv : DifferentiableAt ℝ (dir F j Q) x :=
    ((hQ.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply (hf j)
  have h := (hQ.differentiableAt (by norm_num)).hasFDerivAt.prodMk hv.hasFDerivAt
  have he := (w.diff (Q x,dir F j Q x)).hasFDerivAt.comp x h
  exact (DFunLike.congr_fun he.fderiv (F i x)).trans (w.both _ _ _ _)

include hf hQ in
theorem formula (i j : I4) :
    dir F i (fun z => w.f (Q z) (dir F j Q z)) x -
    dir F j (fun z => w.f (Q z) (dir F i Q z)) x =
    w.exterior (Q x) (dir F i Q x) (dir F j Q x) +
      w.f (Q x) (fderiv ℝ Q x (comm F i j x)) := by
  rw [w.transport hf hQ,w.transport hf hQ,← comm_map hf hQ,w.sub,exterior]
  ring

end One
end Twisted.EndFrame

/-! Cartan equations for the three one-forms, including the exact
normal tilt correction. -/
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
section
variable {a : ℝ} (ha : 0 < a) (p : ℝ) {L : X → ℝ} (hl : ContDiff ℝ ∞ L)

def contact : One where
  f := alpha a p
  add := by intro x y v; simp [alpha,dotProduct_add,radialZ]; poly_close
  mul := by intro x y t; simp [alpha,dotProduct_smul,radialZ]; poly_close
  diff := ((smooth_alpha ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def transverse : One where
  f := beta a p
  add := by intro x y v; simp [beta,dotProduct_add,radialZ]; poly_close
  mul := by intro x y t; simp [beta,dotProduct_smul,radialZ]; poly_close
  diff := ((smooth_beta ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def connection : One where
  f := omega a p
  add := by intro x y v; simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; poly_close
  mul := by intro x y t; simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_smul]; poly_close
  diff := ((smooth_omega ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def tilted : One where
  f := vert a p L
  add := by intro x y v; simp [vert,omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; poly_close
  mul := by intro x y t; exact (forms_smul a p x y L t).2.2
  diff := by
    have hd := (hl.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
    have h : Differentiable ℝ (fun z : X × X => fderiv ℝ L z.1 z.2) :=
      (hd.comp (f:=Prod.fst) differentiable_fst).clm_apply (u:=Prod.snd) differentiable_snd
    have hw : ContDiff ℝ 1 (fun z : X × X => omega a p z.1 z.2) :=
      (smooth_omega ha 1).comp (f:=fun z : X × X => (p,z)) (contDiff_const.prodMk contDiff_id)
    exact ((hw.div_const 2).differentiable le_rfl).add h

include ha hl in
theorem tilted_deriv (x u v : X) :
    deriv (fun s : ℝ => vert a p L (x + s • u) v) 0 =
      deriv (fun s : ℝ => omega a p (x + s • u) v) 0 / 2 +
      fderiv ℝ (fderiv ℝ L) x u v := by
  have h : HasDerivAt (fun s : ℝ => x+s • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hw := ((connection ha p).diff _).hasFDerivAt.comp_hasDerivAt 0
    (h.prodMk (hasDerivAt_const _ v))
  have hd := ((hl.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h
  have he := (hw.div_const 2).add (hd.clm_apply (hasDerivAt_const _ v))
  have hm := he.deriv
  simp only [map_zero,add_zero,zero_smul,Function.comp_def] at hm
  exact hm.trans (by rw [One.position];rfl)

theorem tilted_eq (x u v : X) :
    (tilted ha p hl).exterior x u v = dOmega a p x u v / 2 := by
  change deriv (fun s : ℝ => vert a p L (x + s • u) v) 0 -
    deriv (fun s : ℝ => vert a p L (x + s • v) u) 0 = _
  rw [tilted_deriv ha p hl,tilted_deriv ha p hl,(contDiff_infty.mp hl 2).contDiffAt.isSymmSndFDerivAt
    (x:=x) (by norm_num) u v,dOmega]
  poly_close

theorem dir_const {G : Fields} {x : X} {f : X → ℝ} {a : ℝ}
    (h : ∀ᶠ z in 𝓝 x, f z = a) (i : I4) : dir G i f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => a := h
  unfold dir
  rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem One.constant (w : One) {F : Fields} {Q : X → X} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (F i) x) (hQ : ContDiffAt ℝ 2 Q x)
    (u : I4 → ℝ)
    (hw : ∀ᶠ z in 𝓝 x, ∀ i, w.f (Q z) (dir F i Q z) = u i) (i j : I4) :
    w.f (Q x) (fderiv ℝ Q x (comm F i j x)) =
      -w.exterior (Q x) (dir F i Q x) (dir F j Q x) := by
  have h := w.formula hf hQ i j
  have hz (i j : I4) :
      dir F i (fun z => w.f (Q z) (dir F j Q z)) x = 0 :=
    dir_const (a:=u j) (hw.mono fun _ h => h j) i
  rw [hz,hz] at h
  linarith only [h]
end

/-! The actual polar coframe and its directional components in a
punctured affine chart. -/
section
def radius (P : X → Params) (x : X) := (P x).1
def spin (P : X → Params) (x : X) := (P x).2

structure Polar (a p : ℝ) (L : X → ℝ) (P : X → Params) (F : Fields) (x : X) : Prop where
  ha : 0 < a
  smoothL : ContDiff ℝ ∞ L
  smoothP : ContDiffAt ℝ 2 P x
  smoothF : ∀ i, DifferentiableAt ℝ (F i) x
  near_unit : ∀ᶠ y in 𝓝 x, ∃ q : Label, spin P y = q.val
  tangent : ∀ v : X, spin P x ⬝ᵥ fderiv ℝ (spin P) x v = 0
  dual : ∀ᶠ y in 𝓝 x, ∀ i, coframe a p L P y (F i y) = Atlas.e i
  directions : ∀ᶠ y in 𝓝 x, ∀ i, fderiv ℝ P y (F i y) = dirs a p L (spin P y) i
  injective : Function.Injective (coframe a p L P x)

variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}

theorem read_diff (a p : ℝ) (L : X → ℝ) (hp : DifferentiableAt ℝ P x) (v : X) :
    coframe a p L P x v =
      ![fderiv ℝ (radius P) x v,
        -vert a p L (spin P x) (fderiv ℝ (spin P) x v),
        beta a p (spin P x) (fderiv ℝ (spin P) x v),
        alpha a p (spin P x) (fderiv ℝ (spin P) x v)] := by
  simp only [coframe,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,read_apply]
  unfold radius spin
  rw [hp.hasFDerivAt.fst.fderiv,hp.hasFDerivAt.snd.fderiv]
  rfl

namespace Polar
variable (R : Polar a p L P F x)
include R
theorem values : ∀ᶠ y in 𝓝 x, ∀ i,
    dir F i (radius P) y = Atlas.e i 0 ∧
    vert a p L (spin P y) (dir F i (spin P) y) = -Atlas.e i 1 ∧
    beta a p (spin P y) (dir F i (spin P) y) = Atlas.e i 2 ∧
    alpha a p (spin P y) (dir F i (spin P) y) = Atlas.e i 3 := by
  filter_upwards [R.dual,R.smoothP.eventually (by norm_num)] with y hy hp i
  have h := hy i
  rw [read_diff a p L (hp.differentiableAt (by norm_num))] at h
  exact ⟨congrFun h 0,neg_eq_iff_eq_neg.mp (congrFun h 1),congrFun h 2,congrFun h 3⟩

theorem dir_spin (i : I4) :
    dir F i (spin P) x = (dirs a p L (spin P x) i).2 := by
  unfold dir spin
  rw [(R.smoothP.differentiableAt (by norm_num)).hasFDerivAt.snd.fderiv]
  exact congrArg Prod.snd (R.directions.self_of_nhds i)

theorem speed : ∀ᶠ y in 𝓝 x, ∀ i,
    omega a p (spin P y) (dir F i (spin P) y) =
      ![0,-k L (spin P y),m a p L (spin P y),0] i := by
  filter_upwards [R.directions,R.smoothP.eventually (by norm_num),R.near_unit] with y hy hp hq i
  obtain ⟨q,hq⟩ := hq
  have hh : dir F i (spin P) y = (dirs a p L (spin P y) i).2 := by
    unfold dir spin
    rw [(hp.differentiableAt (by norm_num)).hasFDerivAt.snd.fderiv]
    exact congrArg Prod.snd (hy i)
  rw [hh,hq]
  fin_cases i
  · simp [dirs,omega,Coframe.i,Coframe.j,Coframe.k]
  · exact neg_eq_iff_eq_neg.mp (k_eq q a p L).symm
  · exact (m_eq q a p L).symm
  · exact omega_field _ _ _

end Polar
end

/-! The unnormalized structure coefficients for the inward basis.
They are computed on the punctured chart before taking derivatives. -/

open Inward.Point (bracket)

def structureTable (a p : ℝ) (L : X → ℝ) (P : X → Params) : Brackets :=
  fun i j r y => bracket (k L (spin P y)) (H a p (spin P y)) (m a p L (spin P y)) i j r

theorem signed (k H m : ℝ) (i j : I4) :
    let o : I4 → ℝ := ![0,-k,m,0]
    ![0,-H*(Atlas.e i 3 * Atlas.e j 2 - Atlas.e j 3 * Atlas.e i 2),
      -(-o i * Atlas.e j 3 + o j * Atlas.e i 3),
      -(o i * Atlas.e j 2 - o j * Atlas.e i 2)] = bracket k H m i j := by
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;> simp [Atlas.e] <;> rfl

namespace Polar
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}
  (R : Polar a p L P F x)
include R

theorem exterior (i j : I4) :
    let Q := spin P
    let u := dir F i Q x
    let v := dir F j Q x
    coframe a p L P x (comm F i j x) =
    ![0,dOmega a p (Q x) u v / 2,-dBeta a p (Q x) u v,-dAlpha a p (Q x) u v] := by
  have hv := R.values
  have hT (i j : I4) : dir F i (dir F j (radius P)) x = 0 :=
    dir_const (a:=Atlas.e j 0) (hv.mono fun _ h => (h j).1) i
  have h₁ := (tilted R.ha p R.smoothL).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => -Atlas.e i 1) (hv.mono fun _ h i => (h i).2.1) i j
  have h₂ := (EndFrame.transverse R.ha p).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => Atlas.e i 2) (hv.mono fun _ h i => (h i).2.2.1) i j
  have h₃ := (contact R.ha p).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => Atlas.e i 3) (hv.mono fun _ h i => (h i).2.2.2) i j
  have ht := comm_map R.smoothF (Q:=radius P) R.smoothP.fst i j
  rw [hT,hT,sub_zero] at ht
  rw [tilted_eq] at h₁
  dsimp only
  rw [read_diff a p L (R.smoothP.differentiableAt (by norm_num))]
  funext r
  fin_cases r
  · exact ht.symm
  · exact neg_eq_iff_eq_neg.mpr h₁
  · exact h₂
  · exact h₃

theorem cartan (i j : I4) :
    coframe a p L P x (comm F i j x) =
      bracket (k L (spin P x)) (H a p (spin P x)) (m a p L (spin P x)) i j := by
  obtain ⟨q,hq⟩ := R.near_unit.self_of_nhds
  have ht (r : I4) : q.val ⬝ᵥ dir F r (spin P) x = 0 := by rw [← hq]; exact R.tangent _
  have hα (r : I4) := (R.values.self_of_nhds r).2.2.2
  have hβ (r : I4) := (R.values.self_of_nhds r).2.2.1
  have hω (r : I4) := R.speed.self_of_nhds r
  rw [R.exterior]
  simp only [hq] at hα hβ hω ⊢
  rw [cartan_omega R.ha _ _ _ _ (ht i) (ht j),cartan_alpha R.ha _ _ _ _ (ht i) (ht j),
    cartan_beta R.ha _ _ _ _ (ht i) (ht j)]
  simp only [hα,hβ,hω]
  rw [← signed]
  dsimp only [H]
  have h (z y : ℝ) : -z*y/2 = -(z/2)*y := by poly_close
  rw [h]

theorem brackets : HasBrackets F (structureTable a p L P) x := by
  intro i j
  apply R.injective
  rw [map_sum]
  simp only [map_smul,R.dual.self_of_nhds]
  rw [← comm,R.cartan]
  funext r
  simp [Finset.sum_apply,Atlas.e,structureTable]

end Polar
end Twisted.EndFrame

/-! The actual frame has the inward brackets in a neighborhood of
every regular end point, including the radial normal identities. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide Schedule Spin Hopf.AngularCharts

variable {u ρ B : ℝ} {G : ℕ → ℝ → Prop} {Y : Adaptive u ρ B G} (e : Y.Active)
    {n : ℕ} {j : Bool} {c : Chart} {x : X}

def Z (n : ℕ) (j : Bool) (c : Chart) : Brackets :=
  structureTable (u^2) (amplitude n) (shift Y j n) (pole e n j c)

variable (h : Ready Y n) (hx : strip j c x)

include h hx in
theorem polar : Polar (u^2) (amplitude n) (shift Y j n) (pole e n j c) (E e n j c) x := by
  have he := strip_near j c hx
  have hp := pole_smooth e n j c hx.1
  refine ⟨sq_pos_of_pos Y.hu,shift_smooth Y n j,contDiffAt_infty.mp hp 2,
    fun i => (E_smooth e h hx i).differentiableAt (by simp),?_,?_,
    he.mono fun _ h' => C_E e h h',he.mono fun _ h' => E_pole e h h',
    injective e n j c h.orient hx⟩
  · filter_upwards [he] with y hy
    exact ⟨Metric10.Q (data Y n) j (inverseLabel (e.A n) c y hy.1),
      congrArg Prod.snd (pole_eq e n j c hy.1)⟩
  · intro v
    unfold spin
    rw [(hp.differentiableAt (by simp)).hasFDerivAt.snd.fderiv]
    exact pole_tangent e n j c hx.1 v

include h hx in
theorem E_local : LocalFrame (E e n j c) (Z e n j c) x :=
  ⟨fun i => contDiffAt_infty.mp (E_smooth e h hx i) 2,
    (strip_near j c hx).mono fun _ h' => (polar e h h').brackets⟩

theorem Z_normal (n : ℕ) (j : Bool) (c : Chart) (x : X) :
    Radial.Normal (Z e n j c) x := by
  intro i k
  fin_cases i <;> fin_cases k <;> exact ⟨rfl,rfl,rfl⟩

end Twisted.EndFrame

/-! The actual first tensor has the radial pencil form throughout the
inward strip. All components involving either normal axis vanish. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "D" => (radiusH e n j c)
local notation "A₀" => (entryH e n j c)

theorem entryH_zero_left (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (i k : I4) (hi : i = 0 ∨ i = 1) : (entryH e n j c) i k x = 0 := by
  simp [entryH,angularH,argH_zero _ i hi]

theorem entryH_zero_right (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (i k : I4) (hk : k = 0 ∨ k = 1) : (entryH e n j c) i k x = 0 := by
  simp [entryH,angularH,argH_zero _ k hk]

theorem entryH_symm (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (hw : Atlas.w x ≠ 0) (i k : I4) : (entryH e n j c) i k x = (entryH e n j c) k i x := by
  have ht (j : Bool) (y : Label) : Pole.TraceFreeSymm (Pass.pole (branchH j) y) := by
    cases j
    · exact tensorMinus_trace y
    · exact tensorPlus_trace y
  rw [entryH,entryH,pole_eq e n j c hw]
  simp only [angularH_eq]
  exact (ht j _).1 _ _ _

theorem horiz_eq (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (hw : Atlas.w x ≠ 0) (i k : I4) :
    (radiusH e n j c) x * (entryH e n j c) i k x = Radial.horiz (radiusH e n j c) ((entryH e n j c) 2 2) ((entryH e n j c) 2 3) ((entryH e n j c) 3 3) i k x := by
  by_cases hi : i = 0 ∨ i = 1
  · rw [entryH_zero_left e n j c x i k hi,mul_zero]
    rcases hi with rfl|rfl <;> fin_cases k <;> rfl
  by_cases hk : k = 0 ∨ k = 1
  · rw [entryH_zero_right e n j c x i k hk,mul_zero]
    rcases hk with rfl|rfl <;> fin_cases i <;> rfl
  have h₂ : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
  have h₃ : k = 2 ∨ k = 3 := by fin_cases k <;> simp_all
  rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;> try rfl
  rw [entryH_symm e n j c x hw 3 2]
  rfl

include h hx in
theorem first_reads_at (hj : j = c.2) (hs : D x ≤ First9.width) (i k : I4) :
    eval (e.first n) c x (T i x) (T k x) = Radial.horiz D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3) i k x := by
  subst j
  rw [radiusH_eq e n c hx.1] at hs
  rw [entryH_eval e h hx hs,horiz_eq e n c.2 c x hx.1]

include h hx in
theorem first_reads (hj : j = c.2) (hs : D x < First9.width) :
    Reads (e.first n) c T (Radial.horiz D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3)) x := by
  filter_upwards [strip_near j c hx,(radiusH_scalar e h hx).diff.continuousAt.eventually
    (gt_mem_nhds hs)] with y hy hy'
  exact first_reads_at e h hy hj hy'.le

include h hx in
theorem radial_polar (hj : j = c.2) (hs : D x < First9.width)
    {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    Radial.Polar (e.background n ε r) (e.first n) c T (Z e n j c) x
      (fun y => Background.fSquared (D y)) (fun y => Metric10.coeff ε r (D y))
      D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3) := by
  have ht := pole_regular e n j c hx.1
  exact ⟨e.background_metric n he hr,e.variation n,E_reads e h hx he hr,
    first_reads e h hx hj hs,radial_law e h hx he hr (E_local e h hx)
      (Eventually.of_forall (Z_normal e n j c)),(Metric10.fs_pos ht).ne',
      (Metric10.coeff_pos ε r ht).ne'⟩

end Twisted.EndFrame

/-! A pointwise bound uniform over all admissible cutoffs and positive widths.
The angle and angular derivatives do not enter this radial estimate. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology FamCollar
open Twisted.Profile (dot)
open Metric10 (coeff)

theorem first_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε, TiltBound.Valid ε → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ 1 →
      |FamCollar.first (χ ε r) x| ≤ A * FamCollar.weight ε r x := by
  have h₁ : Continuous Δ := continuous_iff_continuousAt.mpr fun x => (Δ_analytic x).continuousAt
  have h₂ : Continuous (dot Δ) :=
    continuous_iff_continuousAt.mpr fun x => (dotΔ_analytic x).continuousAt
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨4*|A|+|B|,by positivity,?_⟩
  intro ε he r hr x hx hx'
  have h := he.2 r x hr hx
  have h₃ : |Δ x| ≤ |A| := by rw [← Real.norm_eq_abs]; exact (hA x ⟨hx.le,hx'⟩).trans (le_abs_self _)
  have h₄ : |dot Δ x| ≤ |B| := by rw [← Real.norm_eq_abs]; exact (hB x ⟨hx.le,hx'⟩).trans (le_abs_self _)
  have h₅ : |4*χ ε r x+dot (χ ε r) x| ≤ 4*FamCollar.weight ε r x := by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) h.nonneg) h.increasing)]
    unfold FamCollar.weight ScaledBlocks.W
    linarith only [h.increasing,abs_nonneg (dot (dot (χ ε r)) x)]
  have h₆ : |χ ε r x| ≤ FamCollar.weight ε r x := by
    rw [abs_of_nonneg h.nonneg]
    unfold FamCollar.weight ScaledBlocks.W
    linarith only [h.increasing,abs_nonneg (dot (dot (χ ε r)) x)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₅ h₃ (abs_nonneg _) (by have := h.weight_nonneg; unfold FamCollar.weight; positivity))
    (mul_le_mul h₆ h₄ (abs_nonneg _) h.weight_nonneg)).trans_eq (by poly_close)

theorem log_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε, TiltBound.Valid ε → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ 1 →
      1/2 ≤ coeff ε r x ∧
      |deriv (coeff ε r) x / coeff ε r x| ≤ A * (x^3 * FamCollar.weight ε r x) := by
  obtain ⟨A,hA,h⟩ := first_bound
  refine ⟨2*A,by positivity,?_⟩
  intro ε he r hr x hx hx'
  have ht : regular x := ⟨hx,hx'.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hb : 1/2 ≤ coeff ε r x := by
    rw [Inward.coefficient ε r ht]
    exact RadialBlock.collar_lower hx.le hx' (he.2 r x hr hx).upper
  have hw : 0 ≤ FamCollar.weight ε r x := (he.2 r x hr hx).weight_nonneg
  have hb' : 0 < coeff ε r x := by linarith
  refine ⟨hb,?_⟩
  rw [(Inward.coeff_fit he.1 hr ht).2.1,abs_div,abs_of_pos hb',abs_mul,abs_neg,
    abs_of_pos (pow_pos hx 3),div_le_iff₀ hb']
  calc
    _ ≤ x^3 * (A * FamCollar.weight ε r x) :=
      mul_le_mul_of_nonneg_left (h ε he r hr x hx hx') (by positivity)
    _ = 2*A * (x^3 * FamCollar.weight ε r x) * (1/2) := by poly_close
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

def rowConstant (A C : ℝ) := (A+A^2)*C

theorem axial_bounds {A C x z b d P Q R : ℝ} (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hb : 1/2 ≤ b) (hd : |d| ≤ A*z) (hP : |P| ≤ C) (hQ : |Q| ≤ C) (hR : |R| ≤ C) :
    |((2*d*P - x*d^2*P)/4)/b| ≤ rowConstant A C*z ∧
    |(d*Q/4)/Real.sqrt b| ≤ rowConstant A C*z ∧
    |(Q^2/b + R^2)/4| ≤ C^2 := by
  have hC := (abs_nonneg _).trans hP
  have hb' : 0 < b := by linarith
  have hs : 1/2 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb'.le).mpr (by linarith)
  have hs' := Real.sqrt_pos.mpr hb'
  have hh : d^2 ≤ 2*A^2*z := by
    calc
      _ = |d|^2 := (sq_abs _).symm
      _ ≤ (A*z)^2 := pow_le_pow_left₀ (abs_nonneg _) hd _
      _ = A^2*z*z := by poly_close
      _ ≤ A^2*z*2 := mul_le_mul_of_nonneg_left hz' (by positivity)
      _ = _ := by poly_close
  have hp : 0 ≤ rowConstant A C*z := by unfold rowConstant;positivity
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hb',div_le_iff₀ hb',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg (sq_nonneg d),abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*(A*z))*C+(1*(2*A^2*z))*C := by gcongr
      _ = rowConstant A C*z*(1/2)*4 := by unfold rowConstant;poly_close
      _ ≤ _ := by gcongr
  · rw [abs_div,abs_of_pos hs',div_le_iff₀ hs',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      div_le_iff₀ (by norm_num : (0:ℝ) < 4),abs_mul]
    calc
      _ ≤ A*z*C := by gcongr
      _ ≤ rowConstant A C*z*(1/2)*4 := by
        unfold rowConstant
        nlinarith only [show 0 ≤ A*z*C by positivity,show 0 ≤ A^2*z*C by positivity]
      _ ≤ _ := by gcongr
  · rw [abs_of_nonneg (by positivity : 0 ≤ (Q^2/b+R^2)/4)]
    have hq : Q^2/b ≤ 2*C^2 := by
      rw [div_le_iff₀ hb']
      calc
        _ = |Q|^2 := (sq_abs _).symm
        _ ≤ C^2 := by gcongr
        _ = 2*C^2*(1/2) := by poly_close
        _ ≤ _ := by gcongr
    have hr : R^2 ≤ C^2 := by rw [← sq_abs];gcongr
    linarith [sq_nonneg C]

end Twisted.Atlas.Moving.Radial

/-! The actual radial row and the fixed coefficient, uniformly for
all the chosen schedules, all positive flattening widths, both poles
and every sufficiently small physical depth. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
open TiltBound (depth)

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "D" => (radiusH e n j c)
local notation "A₀" => (entryH e n j c)
variable {ε r : ℝ}

theorem select_chart (n : ℕ) (j : Bool) {t : ℝ} (ht : regular t) (q : Label)
    (hs : depth j t < 1) :
    ∃ c : Chart, ∃ x : X, SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x ∧
      strip j c x ∧ j = c.2 ∧ radiusH e n j c x = depth j t := by
  have ha := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hv := (ha.fixedMap_rep (q:=q) ht (overlap_refl _ _)).2
  let c := (((e.chart n).chart t q).1,j)
  let x := parameter c (t,(e.A n t q).val)
  have hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x :=
    parameter_rep (q:=e.A n t q) ht hv
  have hw := ha.nonzero (q:=q) ht hp
  have he := (ha.recover (q:=q) ht hw hp).1
  exact ⟨c,x,hp,⟨hw,by rw [he];exact hs⟩,rfl,congrArg Prod.fst (pole_read e n j c ht q hp)⟩

def RadialBounds (C R ε r z : ℝ) (g k : Atlas.Tensor) (c : Chart) (V : Fields) (x : X) :=
  let b := Metric10.coeff ε r z
  let w := FamCollar.weight ε r z
  let f := Radial.radial g k c V x
  |deriv (f 2 2) 0 / b| ≤ C*(z^3*w) ∧
    |deriv (f 2 3) 0 / Real.sqrt b| ≤ C*(z^3*w) ∧
    |deriv (f 3 2) 0 / Real.sqrt b| ≤ C*(z^3*w) ∧
    deriv (f 3 3) 0 = 0 ∧
    |deriv (deriv (f 3 3)) 0 / 2| ≤ R

include h hx in
theorem radial_bounds {A M : ℝ} (hA : 0 ≤ A)
    (he : TiltBound.Valid ε) (hr : 0 < r) (hj : j = c.2) (hs : D x < First9.width)
    (hb : 1/2 ≤ Metric10.coeff ε r (D x))
    (hd : |deriv (Metric10.coeff ε r) (D x) / Metric10.coeff ε r (D x)| ≤
      A*((D x)^3*FamCollar.weight ε r (D x))) (hM : ∀ i k, |A₀ i k x| ≤ M) :
    RadialBounds (Radial.rowConstant A M) (M^2) ε r (D x)
      (e.background n ε r) (e.first n) c T x := by
  have ht : regular (D x) := pole_regular e n j c hx.1
  have hu : D x ≤ 1 := by linarith [First9.width_spec.2.1]
  have hw := he.2 r (D x) hr ht.1
  have hw₀ : 0 ≤ FamCollar.weight ε r (D x) := hw.weight_nonneg
  have hz : D x ^ 3 * FamCollar.weight ε r (D x) ≤ 2 :=
    (mul_le_of_le_one_left hw₀ (pow_le_one₀ ht.1.le hu)).trans hw.bounded
  have hu' := Radial.axial_bounds hA ht.1.le hu (mul_nonneg (pow_nonneg ht.1.le 3) hw₀)
    hz hb hd (hM 2 2) (hM 2 3) (hM 3 3)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (radial_polar e h hx hj hs he.1 hr).derivatives
  rw [radial_derivative e h hx he.1 hr] at h₁ h₂ h₃
  dsimp only [RadialBounds]
  rw [h₁,h₂,h₃,h₅]
  exact ⟨hu'.1,hu'.2.1,hu'.2.1,h₄,hu'.2.2⟩

theorem uniform_radial :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
      (e : Y.Active) {n : ℕ}, Ready Y n → ∀ {ε r : ℝ}, TiltBound.Valid ε → 0 < r →
      ∀ {j : Bool} {c : Chart} {x : X}, strip j c x → j = c.2 →
      radiusH e n j c x < First9.width →
      RadialBounds C R ε r (radiusH e n j c x) (e.background n ε r) (e.first n) c (E e n j c) x := by
  obtain ⟨A,hA,h⟩ := Radial.log_bound
  obtain ⟨M,hM,h'⟩ := entryH_bound
  refine ⟨Radial.rowConstant A M,M^2,by unfold Radial.rowConstant;positivity,sq_nonneg _,?_⟩
  intro u ρ K F Y e n hn ε r he hr j c x hx hj hs
  have ht : regular (radiusH e n j c x) := pole_regular e n j c hx.1
  obtain ⟨hb,hd⟩ := h ε he r hr _ ht.1 (by linarith [First9.width_spec.2.1])
  exact radial_bounds e hn hx hA he hr hj hs hb hd (h' e n j c x hx.1)

end Twisted.EndFrame

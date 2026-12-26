import FamRayAdj

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! The four affine vector fields are mapped to N,A,V,U by the
differential of the inward coordinates. The unnormalized diagonal
entries are exactly 1, f², b and 1. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open Weighted (Probe)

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
  revert i k
  apply Twisted.forallFour <;> apply Twisted.forallFour <;> simp [PureTrace.dot,scale,Atlas.e,hf,hb]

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

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
section
open Actual Atlas PacketChart Hopf.AngularCharts

open ScaledBlocks (Mat perturbation axis scale)
open Twisted.Profile (dot)
open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)

theorem descale {R : Mat6} (hs : ∀ i j, R i j = R j i)
    {ε r z : ℝ} (he : 0 < ε) (hr : 0 < r) (hx : regular z)
    (hw : 0 < FamCollar.weight ε r z) (o : Angular) (m₁ m₂ : ℝ)
    (h : let d := diagScale (Real.sqrt (fSquared z)) (Real.sqrt (Metric10.coeff ε r z))
         ∀ i j, (radialJet ε r z o m₁ m₂).raw i j = R i j * prod d i * prod d j)
    (v : Vec) :
    adjusted R v v = scaled z (FamCollar.χ ε r z) (dot (FamCollar.χ ε r) z)
      (dot (dot (FamCollar.χ ε r)) z) o v := by
  let f := Real.sqrt (fSquared z)
  let b := Real.sqrt (Metric10.coeff ε r z)
  let w := FamCollar.weight ε r z
  have hf : 0 < f := Real.sqrt_pos.mpr (fs_pos hx)
  have hb : 0 < b := Real.sqrt_pos.mpr (coeff_pos ε r hx)
  have hf' (i : Fin 5) : factors f b i ≠ 0 := by
    fin_cases i <;> simp [factors,hf.ne',hb.ne']
  have hu (i j : Fin 5) (hij : i ≤ j) :
      adj R i j = normalized ε r z o i j * axis z w i * axis z w j := by
    apply mul_right_cancel₀ (hf' j)
    have H := (raised h i j hij).symm.trans (shifted_eq he hr hx hw o m₁ m₂ i j hij)
    change adj R i j * factors f b i * factors f b j =
      normalized ε r z o i j * (factors f b i * axis z w i) * (factors f b j * axis z w j) at H
    apply mul_right_cancel₀ (hf' i)
    linear_combination H
  have hall (i j : Fin 5) : adj R i j = normalized ε r z o i j * axis z w i * axis z w j := by
    rcases le_total i j with h|h
    · exact hu i j h
    rw [adj_symm R hs,hu j i h,norm_symm _ _ _ _ j i,mul_right_comm]
  rw [adj_form _ hs]
  change perturbation _ _ = perturbation (normalized ε r z o) (scale z w v)
  simp only [perturbation,hall,ScaledBlocks.axis_scale]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  poly_close

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

include hp h hx ht in
theorem axes (k : I4) (ε r : ℕ → ℝ) :
    EndFrame.frame j (e.basis n (ε n) (r n) c x (T k x)) =
      diagScale (Real.sqrt (fSquared (depth j t)))
        (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))) k • Atlas.e k := by
  rw [EndFrame.E_frame e h hx,EndFrame.pole_read e n j c ht q hp]
  funext l
  fin_cases k <;> fin_cases l <;> simp [EndFrame.scale,diagScale,Atlas.e]

include hp h hx ht in
theorem curve (k l : Weighted.Six) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x (T (lead k) x) (T (tail k) x)
         (T (lead l) x) (T (tail l) x) =
        rotated j (S s) k l * prod D k * prod D l :=
  frame_curve e he hr n ht q hp (h.orient _ _) j _ _ (fun i => axes e n ht q hp j h hx i ε r) k l

include ht in
theorem rotated_symm (k l : Weighted.Six) : U k l = U l k := by
  have hs (i k : Weighted.Six) : S 0 i k = S 0 k i := by
    rw [Actual.entries e he hr n ht q,Actual.entries e he hr n ht q]
    exact Leaf.curvature_symm (e.background_metric n (he n) (hr n)) _ _ _ _ _ _
  cases j
  · exact hs k l
  simp only [rotated,if_true]
  rw [hs,mul_comm (Probe.sign k)]
end

section
open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

include h hx in
theorem depth_grad (i : I4) :
    Scalar T i x (fun y => (P y).1) (if i = 0 then 1 else 0) := by
  have hp := (EndFrame.pole_smooth e n j c hx.1).differentiableAt (by simp)
  refine ⟨hp.fst,?_⟩
  unfold dir
  rw [hp.hasFDerivAt.fst.fderiv]
  change (fderiv ℝ P x (T i x)).1 = _
  rw [EndFrame.E_pole e h hx]
  fin_cases i <;> simp [EndFrame.dirs]

include h hx in
theorem first_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : I4) :
    Scalar T i x (fun y => f (P y).1) (if i = 0 then deriv f (P x).1 else 0) := by
  have hd := depth_grad e n j h hx i
  have hd' := hf.differentiable (by simp) (P x).1
  refine ⟨hd'.comp x hd.diff,?_⟩
  change fderiv ℝ (f ∘ fun y => (P y).1) x (T i x) = _
  have hh := hd.eq
  unfold dir at hh
  rw [fderiv_comp x (f:=fun y => (P y).1) hd' hd.diff,ContinuousLinearMap.comp_apply,hh]
  split
  · rfl
  · exact map_zero _

include h hx in
theorem second_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i k : I4) :
    Scalar T i x (dir T k (fun y => f (P y).1))
      (if i = 0 ∧ k = 0 then deriv (deriv f) (P x).1 else 0) := by
  have heq : dir T k (fun y => f (P y).1) =ᶠ[𝓝 x]
      fun y => if k = 0 then deriv f (P y).1 else 0 := by
    filter_upwards [EndFrame.strip_near j c hx] with y hy using
      (first_chain e n j h hy hf k).eq
  refine ⟨DifferentiableAt.congr_of_eventuallyEq ?_ heq,?_⟩
  · by_cases hk : k = 0
    · simp only [hk,if_true]
      exact (first_chain e n j h hx (contDiff_infty_iff_deriv.mp hf).2 i).diff
    · simp only [hk,if_false]
      exact differentiableAt_const _
  · rw [dir,heq.fderiv_eq]
    by_cases hk : k = 0
    · simp only [hk,if_true,and_true]
      exact (first_chain e n j h hx (contDiff_infty_iff_deriv.mp hf).2 i).eq
    · simp [hk]
end

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

local notation "b₀" => (fun y => Metric10.coeff (ε n) (r n) (Prod.fst (P y)))
local notation "F₀" => (fun y => fSquared (Prod.fst (P y)))
local notation "G₀" => (lengths F₀ b₀)

variable (o : Angular) (m v : ℝ)
local notation "a₀" => (radialJet (ε n) (r n) (Prod.fst (P x)) o m v)

theorem d_const {T₁ : Fields} {y : X} {i : I4} (d : ℝ) :
    Moving.Scalar T₁ i y (fun _ => d) 0 := ⟨differentiableAt_const _,by simp [dir]⟩

theorem dd_const {T₁ : Fields} {y : X} {i j : I4} (d : ℝ) :
    Moving.Scalar T₁ i y (dir T₁ j (fun _ => d)) 0 := by
  rw [show dir T₁ j (fun _ => d) = fun _ => 0 by funext z; exact (d_const _).eq]
  exact d_const _

include h hx he hr in
theorem makeJet (Z : Brackets) (hb : ∀ i j k, Z i j k x = (a₀).B i j k)
    (hd : ∀ i j k l, Moving.Scalar T i x (Z j k l) ((a₀).dB i j k l)) :
    (a₀).Jet T Z G₀ x := by
  refine ⟨?_,?_,?_,hb,hd⟩
  · intro i
    fin_cases i <;> rfl
  · intro i k
    have hf := first_chain e n j h hx Metric10.f_smooth i
    have hc := first_chain e n j h hx (Metric10.coeff_smooth (he n) (hr n)) i
    fin_cases k
    · simp [Point.dg,Radial.lengths,ite_apply]
      exact d_const _
    · simpa [Point.dg,Radial.lengths,ite_apply,radialJet] using hf
    · simpa [Point.dg,Radial.lengths,ite_apply,radialJet] using hc
    · simp [Point.dg,Radial.lengths,ite_apply]
      exact d_const _
  · intro i k l
    have hf := second_chain e n j h hx Metric10.f_smooth i k
    have hc := second_chain e n j h hx (Metric10.coeff_smooth (he n) (hr n)) i k
    fin_cases l
    · simp [Point.ddg,Radial.lengths,ite_apply]
      exact dd_const _
    · simpa [Point.ddg,Radial.lengths,ite_apply,radialJet] using hf
    · simpa [Point.ddg,Radial.lengths,ite_apply,radialJet] using hc
    · simp [Point.ddg,Radial.lengths,ite_apply]
      exact dd_const _
end Twisted.Inward

set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

local notation "b₀" => (fun y => Metric10.coeff (ε n) (r n) (Prod.fst (P y)))
local notation "F₀" => (fun y => fSquared (Prod.fst (P y)))
local notation "G₀" => (lengths F₀ b₀)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))
local notation "z₀" => (depth j t)
local notation "w₁" => (FamCollar.weight (ε n) (r n) z₀)
local notation "χ₁" => (FamCollar.χ (ε n) (r n))

theorem side_form (j : Bool) (M H : Mat6) (s : ℝ) (ξ : Vec) :
    (Probe.side j ⟨adjusted M,H,s⟩).B ξ ξ = adjusted (rotated j M) ξ ξ := by
  cases j
  · rfl
  · exact adj_right M ξ

include hp ht hx h in
theorem field_curvature (o : Angular) (m v : ℝ)
    (Z : Brackets) (hf : LocalFrame T Z x)
    (hb : ∀ i j k, Z i j k x = (radialJet (ε n) (r n) (P x).1 o m v).B i j k)
    (hd : ∀ i j k l, Moving.Scalar T i x (Z j k l) (Point.dB
      (radialJet (ε n) (r n) (P x).1 o m v) i j k l))
    (hw : 0 < w₁) (ξ : Vec) :
    (Probe.side j p₀).B ξ ξ =
      scaled z₀ (χ₁ z₀) (dot χ₁ z₀) (dot (dot χ₁) z₀) o ξ := by
  have hu : regular (P x).1 := EndFrame.pole_regular e n j c hx.1
  have hz : (P x).1 = z₀ := congrArg Prod.fst (EndFrame.pole_read e n j c ht q hp)
  have htz : regular z₀ := (congrArg regular hz).mp hu
  have hh := makeJet e he hr n j h hx o m v Z hb hd
  have hc := hh.component (e.background_metric n (he n) (hr n)) hf
    (EndFrame.E_reads e h hx (he n) (hr n)) (fs_pos hu) (coeff_pos (ε n) (r n) hu)
  have hm (k l : Weighted.Six) : (radialJet (ε n) (r n) z₀ o m v).raw k l =
      U k l * prod D k * prod D l := by
    have ha := (curve e he hr n ht q hp j h hx k l).self_of_nhds
    simp only [Atlas.family_at_zero] at ha
    have hch := hc (lead k) (tail k) (lead l) (tail l)
    rw [hz] at hch
    exact hch.symm.trans ha
  have ha : (Probe.side j p₀).B ξ ξ = adjusted U ξ ξ :=
    side_form j (S 0) (p₀).H (p₀).fixed ξ
  exact ha.trans (descale (rotated_symm e he hr n ht q j) (he n) (hr n) htz hw o m v hm ξ)

end Twisted.Inward

/-! Inverting the horizontal two by two block before differentiating.
All entries refer to unnormalized horizontal vectors. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology

def inverse (F b c d : ℝ) : Matrix I4 I4 ℝ :=
  let D := b*d-c^2
  !![1,0,0,0; 0,F⁻¹,0,0; 0,0,d/D,-c/D; 0,0,-c/D,b/D]

variable {E : Fields} {B : Brackets} {p : X} {F b c d : X → ℝ}
    (hF : F p ≠ 0) (hD : b p*d p-c p^2 ≠ 0)
local notation "M" => (block F b c d)

include hF hD in
theorem inv_block :
    matrix M p * inverse (F p) (b p) (c p) (d p) = 1 := by
  ext i j
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;>
    simp [matrix,block,inverse,Matrix.mul_apply,I4,Fin.sum_univ_succ,hF] <;>
    field_simp <;> poly_close

include hF hD in
theorem det_block : (matrix M p).det ≠ 0 := by
  have he := congrArg Matrix.det (inv_block hF hD)
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

def quotient (b c d u v h k : ℝ) :=
  (d*u*h - c*(u*k+v*h) + b*v*k)/(4*(b*d-c^2))

include hF hD in
theorem pair_block (E : Fields) (hn : Normal B p) (i j : I4)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    pair E B M 0 j i 0 p = quotient (b p) (c p) (d p)
      (dir E 0 (M i 2) p) (dir E 0 (M i 3) p) (dir E 0 (M j 2) p) (dir E 0 (M j 3) p) := by
  have ht (i : I4) : dir E 0 (M i 0) p = 0 := by simp [col_zero,dir]
  have ha (i : I4) (hi : i = 2 ∨ i = 3) : dir E 0 (M i 1) p = 0 := by
    rcases hi with rfl|rfl <;> simp [dir,block]
  rw [pair,Matrix.inv_eq_right_inv (inv_block hF hD)]
  simp only [sym_mid E hn,zero_sym E hn]
  simp [I4,Fin.sum_univ_succ,inverse,ht,ha i hi,ha j hj,quotient]
  field_simp
  poly_close

include hF hD in
theorem full_block (E : Fields) (hn : ∀ᶠ y in 𝓝 p, Normal B y) (i j : I4)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    fullFormula E B M 0 i 0 j p =
      -dir E 0 (dir E 0 (M i j)) p / 2 +
      quotient (b p) (c p) (d p) (dir E 0 (M i 2) p) (dir E 0 (M i 3) p)
        (dir E 0 (M j 2) p) (dir E 0 (M j 3) p) := by
  rw [formula_zero E F b c d hn,pair_block hF hD E hn.self_of_nhds i j hi hj]

end Twisted.Atlas.Moving.Radial

/-! Exact radial first derivatives and the fixed quadratic coefficient.
The determinant is differentiated as well as the two numerators. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology

variable (b d e x P Q R : ℝ)

def det (s : ℝ) := (b+s*(x*P))*(1+s*(x*R)) - (s*(x*Q))^2

def a44 (s : ℝ) :=
  -e/2 + quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (d+s*P) (s*Q) (d+s*P) (s*Q)

def a45 (s : ℝ) :=
  quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (d+s*P) (s*Q) (s*Q) (s*R)

def a55 (s : ℝ) :=
  quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (s*Q) (s*R) (s*Q) (s*R)

variable {b} (hb : b ≠ 0)
include hb in
theorem det_ne : ∀ᶠ s in 𝓝 (0:ℝ), det b x P Q R s ≠ 0 := by
  have hc : Continuous (det b x P Q R) := by unfold det; fun_prop
  exact hc.continuousAt.eventually_ne (by simpa [det])

theorem det_deriv :
    HasDerivAt (det b x P Q R) (x*P+b*(x*R)) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  exact ((((hs.mul_const (x*P)).const_add b).fun_mul
    ((hs.mul_const (x*R)).const_add 1)).fun_sub ((hs.mul_const (x*Q)).fun_pow 2)).congr_deriv
      (by norm_num)

include hb in
theorem a44_deriv :
    HasDerivAt (a44 b d e x P Q R) ((2*(d/b)*P - x*(d/b)^2*P)/4) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  have A := (hs.mul_const (x*P)).const_add b
  have C := hs.mul_const (x*Q)
  have D := (hs.mul_const (x*R)).const_add 1
  have u := (hs.mul_const P).const_add d
  have v := hs.mul_const Q
  have hn := (((D.fun_mul u).fun_mul u).fun_sub
    (C.fun_mul ((u.fun_mul v).fun_add (v.fun_mul u)))).fun_add ((A.fun_mul v).fun_mul v)
  have hd := (det_deriv (b:=b) x P Q R).const_mul 4
  refine ((hn.fun_div hd (by simp [det,hb])).const_add (-e/2)).congr_deriv ?_
  simp [det]
  field_simp
  poly_close

include hb in
theorem a45_deriv :
    HasDerivAt (a45 b d x P Q R) ((d/b)*Q/4) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  have A := (hs.mul_const (x*P)).const_add b
  have C := hs.mul_const (x*Q)
  have D := (hs.mul_const (x*R)).const_add 1
  have u := (hs.mul_const P).const_add d
  have v := hs.mul_const Q
  have w := hs.mul_const R
  have hn := (((D.fun_mul u).fun_mul v).fun_sub
    (C.fun_mul ((u.fun_mul w).fun_add (v.fun_mul v)))).fun_add ((A.fun_mul v).fun_mul w)
  have hd := (det_deriv (b:=b) x P Q R).const_mul 4
  refine (hn.fun_div hd (by simp [det,hb])).congr_deriv ?_
  simp [det]
  field_simp

def left55 (b x P Q R s : ℝ) :=
  ((1+s*(x*R))*Q*Q - s*(x*Q)*(Q*R+R*Q) + (b+s*(x*P))*R*R)/(4*det b x P Q R s)

theorem a55_fact (s : ℝ) : a55 b x P Q R s = s^2 * left55 b x P Q R s := by
  unfold a55 left55 quotient det
  rw [← mul_div_assoc]
  poly_close

include hb in
theorem left55_smooth : ContDiffAt ℝ 2 (left55 b x P Q R) 0 := by
  unfold left55 det
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by simp [hb])

include hb in
theorem a55_deriv :
    HasDerivAt (a55 b x P Q R) 0 0 := by
  rw [show a55 b x P Q R = _ from funext (a55_fact (b:=b) x P Q R)]
  refine (((hasDerivAt_id' (0:ℝ)).fun_pow 2).fun_mul
    ((left55_smooth x P Q R hb).differentiableAt (by norm_num)).hasDerivAt).congr_deriv ?_
  norm_num

include hb in
theorem a55_second :
    deriv (deriv (a55 b x P Q R)) 0 / 2 = (Q^2/b+R^2)/4 := by
  have h := left55_smooth x P Q R hb
  apply Pass.second_eq
  · rw [show a55 b x P Q R = _ from funext (a55_fact (b:=b) x P Q R)]
    exact (contDiffAt_id.pow 2).mul h
  have hh : left55 b x P Q R 0 = (Q^2/b+R^2)/4 := by
    simp [left55,det]
    field_simp
  rw [← hh]
  refine (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [a55_fact,mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]

end Twisted.Atlas.Moving.Radial

/-! The radial calculation uses three horizontal coefficients P,Q,R.
The physical horizontal variation is x times the symmetric matrix
with rows (P,Q), (Q,R). -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology

namespace Scalar
variable {E : Fields} {i : I4} {p : X} {f g : X → ℝ} {r s : ℝ}

theorem mul (hf : Scalar E i p f r) (hg : Scalar E i p g s) :
    Scalar E i p (fun y => f y * g y) (r*g p+f p*s) := by
  refine ⟨hf.diff.mul hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold dir
  rw [fderiv_fun_mul hf.diff hg.diff]
  simp
  ring

theorem const_mul (hf : Scalar E i p f r) (u : ℝ) :
    Scalar E i p (fun y => u * f y) (u*r) := by
  have h : Scalar E i p (fun _ => u) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa using h.mul hf

theorem const_add (hf : Scalar E i p f r) (u : ℝ) :
    Scalar E i p (fun y => u + f y) r := by
  have h : Scalar E i p (fun _ => u) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa using h.add hf

end Scalar

namespace Radial
variable {E : Fields} {B : Brackets} {p : X} {F b x P Q R : X → ℝ}
  {g k : Tensor} {a : Chart}

structure Law (E : Fields) (B : Brackets) (p : X) (b x P Q R : X → ℝ) : Prop where
  frame : LocalFrame E B p
  normal : ∀ᶠ y in 𝓝 p, Normal B y
  depth : ∀ᶠ y in 𝓝 p, Scalar E 0 y x 1
  horizP : ∀ᶠ y in 𝓝 p, Scalar E 0 y P 0
  horizQ : ∀ᶠ y in 𝓝 p, Scalar E 0 y Q 0
  horizR : ∀ᶠ y in 𝓝 p, Scalar E 0 y R 0
  regular : ContDiffAt ℝ 2 b p

theorem dir_eq {f g : X → ℝ} (i : I4) (he : f =ᶠ[𝓝 p] g) :
    dir E i f p = dir E i g p := by unfold dir; rw [he.fderiv_eq]

theorem rate (hx : Scalar E 0 p x 1) (hP : Scalar E 0 p P 0) (s : ℝ) :
    Scalar E 0 p (fun y => s*(x y*P y)) (s*P p) := by simpa using (hx.mul hP).const_mul s

theorem second_rate (hP : Scalar E 0 p P 0) {f : X → ℝ} {s : ℝ}
    (he : dir E 0 f =ᶠ[𝓝 p] fun y => s*P y) :
    dir E 0 (dir E 0 f) p = 0 := by rw [dir_eq _ he,(hP.const_mul s).eq,mul_zero]

namespace Law
variable (L : Law E B p b x P Q R)
include L

theorem jets (F : X → ℝ) (s : ℝ) :
    let m := pencil F b x P Q R s
    let D := dir (Y:=ℝ) E 0
    D (m 2 2) p = D b p+s*P p ∧ D (m 2 3) p = s*Q p ∧
      D (m 3 2) p = s*Q p ∧ D (m 3 3) p = s*R p ∧
      D (D (m 2 2)) p = D (D b) p ∧ D (D (m 2 3)) p = 0 ∧
      D (D (m 3 2)) p = 0 ∧ D (D (m 3 3)) p = 0 := by
  have hb : ∀ᶠ y in 𝓝 p, Scalar E 0 y b (dir E 0 b y) :=
    (L.regular.eventually (by norm_num)).mono fun _ h => ⟨h.differentiableAt (by norm_num),rfl⟩
  have h₂ : dir E 0 (fun y => b y+s*(x y*P y)) =ᶠ[𝓝 p] fun y => dir E 0 b y+s*P y := by
    filter_upwards [hb,L.depth,L.horizP] with y hy hx hP
    exact (hy.add (rate hx hP s)).eq
  have h₃ : dir E 0 (fun y => s*(x y*Q y)) =ᶠ[𝓝 p] fun y => s*Q y := by
    filter_upwards [L.depth,L.horizQ] with y hx hQ
    exact (rate hx hQ s).eq
  have h₄ : dir E 0 (fun y => 1+s*(x y*R y)) =ᶠ[𝓝 p] fun y => s*R y := by
    filter_upwards [L.depth,L.horizR] with y hx hR
    exact ((rate hx hR s).const_add 1).eq
  have hd : Scalar E 0 p (dir E 0 b) (dir E 0 (dir E 0 b) p) :=
    ⟨((L.regular.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply
      (L.frame.diff 0),rfl⟩
  have h₅ := (hd.add (L.horizP.self_of_nhds.const_mul s)).eq
  rw [mul_zero,add_zero] at h₅
  exact ⟨h₂.self_of_nhds,h₃.self_of_nhds,h₃.self_of_nhds,h₄.self_of_nhds,
    (dir_eq 0 h₂).trans h₅,second_rate L.horizQ.self_of_nhds h₃,
    second_rate L.horizQ.self_of_nhds h₃,second_rate L.horizR.self_of_nhds h₄⟩

end Law
end Radial
end Twisted.Atlas.Moving

/-! The actual derivatives at s = 0 of the ambient four-tensor.
No estimate on derivatives of inverse entries is required. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology

def radial (g k : Tensor) (a : Chart) (E : Fields) (p : X) (i j : I4) (s : ℝ) :=
  PacketChart.R4 (family g k 0 s) (inverseField (family g k 0 s)) a p
    (E 0 p) (E i p) (E 0 p) (E j p)

structure Polar (g k : Tensor) (a : Chart) (E : Fields) (B : Brackets) (p : X)
    (F b x P Q R : X → ℝ) : Prop where
  metric : IsMetric g (inverseField g)
  variation : Variation k
  lengths : Reads g a E (diag (Radial.lengths F b)) p
  horizontal : Reads k a E (horiz x P Q R) p
  law : Law E B p b x P Q R
  angular : F p ≠ 0
  transverse : b p ≠ 0

namespace Polar
variable {E : Fields} {B : Brackets} {p : X} {F b x P Q R : X → ℝ}
    {g k : Tensor} {a : Chart} (L : Polar g k a E B p F b x P Q R)
local notation "D" => (dir (Y:=ℝ) E 0)
local notation "r" => (radial g k a E p)
include L

theorem formulas :
    ∀ᶠ s in 𝓝 (0:ℝ),
      r 2 2 s = a44 (b p) (D b p) (D (D b) p) (x p) (P p) (Q p) (R p) s ∧
      r 2 3 s = a45 (b p) (D b p) (x p) (P p) (Q p) (R p) s ∧
      r 3 2 s = a45 (b p) (D b p) (x p) (P p) (Q p) (R p) s ∧
      r 3 3 s = a55 (b p) (x p) (P p) (Q p) (R p) s := by
  filter_upwards [Leaf.nearby L.metric L.variation,det_ne (x p) (P p) (Q p) (R p) L.transverse]
    with s hs hD
  let u := fun y => b y+s*(x y*P y)
  let v := fun y => s*(x y*Q y)
  let w := fun y => 1+s*(x y*R y)
  change u p*w p-v p^2 ≠ 0 at hD
  have hd := det_block (b:=u) (d:=w) (c:=v) L.angular hD
  have hr (i j : I4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :=
    (full_curvature hs L.law.frame (reads_pencil L.lengths L.horizontal s) hd 0 i 0 j).trans
      (full_block (b:=u) (d:=w) (c:=v) L.angular hD E L.law.normal i j hi hj)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := L.law.jets F s
  change D (block F u v w 2 2) p = _ at h₁
  change D (block F u v w 2 3) p = _ at h₂
  change D (block F u v w 3 2) p = _ at h₃
  change D (block F u v w 3 3) p = _ at h₄
  change D (D (block F u v w 2 2)) p = _ at h₅
  change D (D (block F u v w 2 3)) p = _ at h₆
  change D (D (block F u v w 3 2)) p = _ at h₇
  change D (D (block F u v w 3 3)) p = _ at h₈
  have h2 : (2:I4) = 2 ∨ (2:I4) = 3 := .inl rfl
  have h3 : (3:I4) = 2 ∨ (3:I4) = 3 := .inr rfl
  unfold radial
  rw [hr 2 2 h2 h2,hr 2 3 h2 h3,hr 3 2 h3 h2,hr 3 3 h3 h3,h₅,h₆,h₇,h₈,h₁,h₂,h₃,h₄]
  simp only [a44,a45,a55,u,v,w,neg_zero,zero_div,zero_add,quotient]
  refine ⟨trivial,trivial,?_,trivial⟩
  poly_close

theorem derivatives :
    deriv (r 2 2) 0 = (2*(D b p/b p)*P p - x p*(D b p/b p)^2*P p)/4 ∧
    deriv (r 2 3) 0 = (D b p/b p)*Q p/4 ∧
    deriv (r 3 2) 0 = (D b p/b p)*Q p/4 ∧
    deriv (r 3 3) 0 = 0 ∧
    deriv (deriv (r 3 3)) 0 / 2 = ((Q p)^2/b p+(R p)^2)/4 := by
  have h₁ := L.formulas.mono fun _ h => h.1
  have h₂ := L.formulas.mono fun _ h => h.2.1
  have h₃ := L.formulas.mono fun _ h => h.2.2.1
  have h₄ := L.formulas.mono fun _ h => h.2.2.2
  exact ⟨(a44_deriv _ _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₁ |>.deriv,
    (a45_deriv _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₂ |>.deriv,
    (a45_deriv _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₃ |>.deriv,
    (a55_deriv _ _ _ _ L.transverse).congr_of_eventuallyEq h₄ |>.deriv,
    (congrArg (fun u : ℝ => u / 2) (EventuallyEq.deriv_eq (EventuallyEq.deriv h₄))).trans
      (a55_second _ _ _ _ L.transverse)⟩

end Polar
end Twisted.Atlas.Moving.Radial

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

local notation "b₀" => (fun y => Metric10.coeff (ε n) (r n) (Prod.fst (P y)))
local notation "F₀" => (fun y => fSquared (Prod.fst (P y)))
local notation "G₀" => (lengths F₀ b₀)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))
local notation "z₀" => (depth j t)
local notation "w₁" => (FamCollar.weight (ε n) (r n) z₀)
local notation "χ₁" => (FamCollar.χ (ε n) (r n))

local notation "N" => (Probe.side j p₀)
local notation "ℛ" => (Radial.radial g₀ g₁ c T x)

theorem rotate_deriv (j : Bool) (S' : ℝ → Mat6) (k l : Weighted.Six)
    (A' : Weighted.Quadratic) (s' : ℝ) :
    deriv (fun s => rotated j (S' s) k l) 0 =
    (Probe.side j ⟨A',fun i m => deriv (fun s => S' s i m) 0,s'⟩).H k l := by
  cases j
  · rfl
  simp only [rotated,if_true,deriv_const_mul_field,Probe.side,Probe.right]

def component (g k : Atlas.Tensor) (c : Chart) (V : Fields) (p : X)
    (i j : Weighted.Six) (s : ℝ) :=
  let M := Atlas.family g k 0 s
  R4 M (inverseField M) c p (V (lead i) p) (V (tail i) p) (V (lead j) p) (V (tail j) p)

include hp ht h hx in
theorem slopes (k l : Weighted.Six) :
    deriv (component g₀ g₁ c T x k l) 0 = (N).H k l * prod D k * prod D l := by
  have h' : component g₀ g₁ c T x k l =ᶠ[𝓝 0]
      fun s => rotated j (S s) k l * prod D k * prod D l :=
    curve e he hr n ht q hp j h hx k l
  rw [h'.deriv_eq,deriv_mul_const_field,deriv_mul_const_field,
    rotate_deriv j S k l (p₀).B (p₀).fixed]
  rfl

include hp ht h hx in
theorem fixed :
    deriv (deriv (ℛ 3 3)) 0 / 2 = (p₀).fixed := by
  have h' : ℛ 3 3 =ᶠ[𝓝 0] fun s => S s 5 5 := by
    filter_upwards [curve e he hr n ht q hp j h hx 5 5] with s hs
    have hh (R : Mat6) : rotated j R 5 5 = R 5 5 := by
      cases j <;> simp [rotated,Probe.idx,Probe.sign]
    simp only [hh,prod,diagScale,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,
      Matrix.cons_val,Matrix.cons_val_zero,mul_one] at hs
    exact hs
  rw [h'.deriv.deriv_eq]
  have h0 : Atlas.e 0 = ![1,0,0,0] := by funext i; fin_cases i <;> rfl
  have h3 : Atlas.e 3 = ![0,0,0,1] := by funext i; fin_cases i <;> rfl
  simp only [Actual.six,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,h0,h3]
  rfl

end Twisted.Inward

/-! Coordinate entries of the tensor variation on arbitrary ordered vectors.
    All directional derivatives here take the frame fixed in the pencil parameter. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Metric10.PolarRows
open Atlas PacketChart Filter Topology
open CoreRow (R quad)

variable {g h b : Atlas.Tensor} (hg : IsMetric g b) (hh : Variation h) (c : Chart) (p : X)
include hg

private lemma linear_part (u v w z : X) :
    curvLin g c p u v w z = quad (lin (ddg g c p)) u v w z := by
  suffices he : curvLin g c p u v w z =
      quad (fun i j k l => curvLin g c p (e i) (e j) (e k) (e l)) u v w z by
    simp only [curvLin,secondD_basis hg] at he ⊢
    exact he
  refine expand_four (curvLin g c p) ?_ ?_ ?_ ?_ u v w z
  all_goals intro a b d r
  focus conv => lhs; rw [← sum_basis a]
  rotate_left
  focus conv => lhs; rw [← sum_basis b]
  rotate_left
  focus conv => lhs; rw [← sum_basis d]
  rotate_left
  focus conv => lhs; rw [← sum_basis r]
  all_goals
    simp only [curvLin,secondD,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    poly_close

theorem R4_quad (u v w z : X) :
    R4 g b c p u v w z = quad (curvature g b c p) u v w z := by
  rw [R4,linear_part hg,curvQuad_expand hg]
  simp only [quad,lin,curvature,← Finset.sum_add_distrib,← add_mul,add_sub_assoc]

include hh
lemma H_derivative (i j k l : I4) :
    HasDerivAt (fun s => R g h c p s i j k l) (H g h c p i j k l) 0 := by
  have hd : (matrixAt (family g h 0 0) c p).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c p)
    ext a d
    simp only [family_at_zero,Matrix.mul_apply,Matrix.one_apply]
    exact hg.inverse c p a d
  have hs := joint_curvature (s:=fun s : ℝ => s) (p:=fun _ => p) (n:=1) (x:=0)
    hg.variation hh zero_variation contDiffAt_id contDiffAt_const hd i j k l
  exact (hs.differentiableAt (by norm_num)).hasDerivAt

theorem R4_derivative (u v w z : X) :
    deriv (fun s => R4 (family g h 0 s) (inverseField (family g h 0 s)) c p u v w z) 0 =
      quad (H g h c p) u v w z := by
  obtain ⟨d,hd,hm⟩ := hg.open_family hh zero_variation
  have he : (fun s => R4 (family g h 0 s) (inverseField (family g h 0 s)) c p u v w z)
      =ᶠ[𝓝 0] fun s => quad (R g h c p s) u v w z := by
    filter_upwards [Metric.ball_mem_nhds 0 hd] with s hs
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
    exact R4_quad (hm s hs) c p u v w z
  rw [he.deriv_eq]
  apply HasDerivAt.deriv
  unfold quad
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.fun_sum fun l _ => ?_
  exact ((((H_derivative hg hh c p i j k l).mul_const (u i)).mul_const (v j)).mul_const (w k)).mul_const (z l)

end Twisted.Metric10.PolarRows

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

open Hopf

theorem chart_margin : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ c : Chart, ∀ x ∈ Metric.closedBall (0 : X) 1, chartDepth c x < Real.pi - a := by
  have H : ∀ᶠ a in 𝓝 (0:ℝ), ∀ c : Chart,
      ∀ x ∈ Metric.closedBall (0 : X) 1, chartDepth c x < Real.pi-a := by
    apply eventually_all.mpr
    intro c
    apply (isCompact_closedBall (0:X) 1).eventually_forall_of_forall_eventually
    intro y _
    have ht : chartDepth c y < Real.pi := by
      by_cases hw : Atlas.w y = 0
      · rw [chartDepth_zero _ hw]; exact Real.pi_pos
      exact (Metric10.depth_reg c hw).2
    have hc : Continuous (fun z : ℝ × X => chartDepth c z.2 - (Real.pi - z.1)) :=
      ((Metric10.depth_cont c).comp continuous_snd).sub (continuous_const.sub continuous_fst)
    have hlt : chartDepth c y - (Real.pi - (0:ℝ)) < 0 := by linarith
    have he := (hc.tendsto (0,y)).eventually (gt_mem_nhds hlt)
    exact he.mono fun z hz => sub_neg.mp hz
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < 1 :=
    by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with a ha ha' using ⟨ha,ha'⟩
  obtain ⟨a,⟨h₁,h₂⟩,h₃⟩ := (h₁.and (H.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,h₁,h₂,h₃⟩

include ht in
theorem bounded_chart {a : ℝ} (ha : a < 1)
    (hc : ∀ b : Chart, ∀ y ∈ Metric.closedBall (0 : X) 1, chartDepth b y < Real.pi-a)
    (hd : depth j t ≤ a) :
    ∃ c : Chart, ∃ x ∈ Metric.closedBall (0 : X) 1,
      SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x ∧ strip j c x ∧
        j = c.2 ∧ chartDepth c x = depth j t := by
  obtain ⟨b,y,hp,hy⟩ := bounded_representative ((e.chart n).chart t q) ((e.chart n).point t q)
  have hg := Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw := hg.nonzero (q:=q) ht hp
  have htime := (hg.recover (q:=q) ht hw hp).1
  have hb : chartDepth b y = depth b.2 t := by rw [chartDepth_eq _ hw,htime]; rfl
  have hj : j = b.2 := by
    have hu := hc b y hy
    rw [hb] at hu
    cases j <;> cases he' : b.2 <;> simp [he',depth] at hu hd ⊢ <;> linarith
  exact ⟨b,y,hy,hp,⟨hw,by rw [htime]; exact hd.trans_lt ha⟩,hj,by rw [hb,hj]⟩

end Twisted.Inward

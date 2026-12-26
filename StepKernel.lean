import Section6

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-!
# Sections 5 and 9. Round first variation in the linear kernel

The actual round spin action has a deck shift after time π. Integrating
over this half-period gives a right inverse to the flow derivative on odd
data. Applying the inverse twice cancels the radial second derivative of
the XX entry. The tensor construction keeps the purely tangential lift
separate from the smoothly supported radial correction.
-/
namespace Twisted.Kernel9
open MeasureTheory Filter Topology
open Hopf

/-- For the round flow the half-period shift is the antipodal deck map. -/
def Odd (F : Label → ℝ) : Prop := ∀ q, F (spin Real.pi q) = -F q

theorem odd_iff_antipodal {F : Label → ℝ} :
    Odd F ↔ ∀ q p : Label, p.val = -q.val → F p = -F q := by
  constructor
  · intro h q p hp
    rw [show p = spin Real.pi q from Subtype.ext (hp.trans (spin_half q).symm)]
    exact h q
  · intro h q
    exact h q _ (spin_half q)

/-- The factor is the inverse of the round return multiplier minus one. -/
def primitive (F : Label → ℝ) (q : Label) : ℝ :=
  -(∫ t in (0:ℝ)..Real.pi, F (spin t q)) / 2

def U (F : Label → ℝ) : Label → ℝ := primitive (primitive F)

variable {F Fm Fp : Label → ℝ}

theorem primitive_continuous (h : Continuous F) : Continuous (primitive F) := by
  have hs : Continuous (fun z : Label × ℝ => (z.2,z.1)) :=
    continuous_snd.prodMk continuous_fst
  have hr := spin_continuous.comp hs
  have hc := h.comp hr
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun q t => F (spin t q)) hc 0 Real.pi).neg.div_const 2

theorem Odd.primitive_odd (h : Odd F) : Odd (primitive F) := by
  intro q
  have he (t : ℝ) : F (spin t (spin Real.pi q)) = -F (spin t q) := by
    rw [← spin_add, add_comm, spin_add,h]
  simp only [primitive,he,intervalIntegral.integral_neg]
  ring

theorem primitive_translate (F : Label → ℝ) (q : Label) :
    (fun s => primitive F (spin s q)) =
      fun s => -TimeFTC.moving (fun t => F (spin t q)) 0 Real.pi s / 2 := by
  funext s
  unfold primitive TimeFTC.moving
  simp only [← spin_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => F (spin t q)) s]

/-- The identity holds at every starting time. No transverse
differentiability of the prescribed functions is used. -/
theorem primitive_hasDerivAt (hc : Continuous F) (ho : Odd F) (q : Label) (s : ℝ) :
    HasDerivAt (fun t => primitive F (spin t q)) (F (spin s q)) s := by
  rw [primitive_translate]
  have h : Continuous (fun t => F (spin t q)) :=
    cylinder.continuous_orbit_value hc q
  apply ((TimeFTC.moving_deriv h 0 Real.pi s).neg.div_const 2).congr_deriv
  simp only [spin_add,ho (spin s q),spin_zero]
  ring

theorem along_primitive (hc : Continuous F) (ho : Odd F) :
    along spin (primitive F) = F := by
  funext q
  exact (primitive_hasDerivAt hc ho q 0).deriv.trans (congrArg F (spin_zero q))

theorem U_hasDerivAt (hc : Continuous F) (ho : Odd F) (q : Label) (s : ℝ) :
    HasDerivAt (fun t => U F (spin t q)) (primitive F (spin s q)) s :=
  primitive_hasDerivAt (primitive_continuous hc) ho.primitive_odd q s

theorem along_U (hc : Continuous F) (ho : Odd F) :
    along spin (U F) = primitive F :=
  along_primitive (primitive_continuous hc) ho.primitive_odd

theorem along_twice_U (hc : Continuous F) (ho : Odd F) :
    along spin (along spin (U F)) = F := by rw [along_U hc ho,along_primitive hc ho]

def SmoothLabel (F : Label → ℝ) : Prop :=
  ∃ f : Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ ∀ q : Label, f q.val = F q

theorem SmoothLabel.continuous (h : SmoothLabel F) : Continuous F := by
  obtain ⟨f,hf,he⟩ := h
  rw [← funext he]
  exact (hf 0).continuous.comp continuous_subtype_val

theorem SmoothLabel.primitive_smooth (h : SmoothLabel F) : SmoothLabel (primitive F) := by
  obtain ⟨f,hf,he⟩ := h
  let G : ℝ × Atlas.X → ℝ := fun p => f (rotate p.1 p.2)
  have hg (n : ℕ) : ContDiff ℝ n G := (hf n).comp (rotate_smooth n)
  refine ⟨fun x => -(∫ t in (0:ℝ)..Real.pi, G (t,x)) / 2,?_,?_⟩
  · intro n
    exact (smooth_label_integral 0 Real.pi n hg).neg.div_const 2
  · intro q
    have hh (t : ℝ) : G (t,q.val) = F (spin t q) := he (spin t q)
    simp only [hh,primitive]

theorem SmoothLabel.U_smooth (h : SmoothLabel F) : SmoothLabel (U F) :=
  h.primitive_smooth.primitive_smooth

/-- The two bands are disjoint since the left profile vanishes from
1/2 onwards and the right one vanishes up to π-1/2. -/
def bMinus (t : ℝ) : ℝ := t * Real.smoothTransition (2-4*t)
def bPlus (t : ℝ) : ℝ := bMinus (Real.pi-t)

theorem bMinus_smooth : ContDiff ℝ ∞ bMinus := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => 2-4*t) := by fun_prop
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp hs)

theorem bPlus_smooth : ContDiff ℝ ∞ bPlus :=
  bMinus_smooth.comp (contDiff_const.sub contDiff_id)

theorem bMinus_left {t : ℝ} (ht : t ≤ 1/4) : bMinus t = t := by
  rw [bMinus, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-4*t),mul_one]

theorem bMinus_zero {t : ℝ} (ht : 1/2 ≤ t) : bMinus t = 0 := by
  rw [bMinus, Real.smoothTransition.zero_of_nonpos (by linarith : 2-4*t ≤ 0),mul_zero]

theorem bPlus_right {t : ℝ} (ht : Real.pi-1/4 ≤ t) : bPlus t = Real.pi-t :=
  bMinus_left (by linarith)

theorem bPlus_zero {t : ℝ} (ht : t ≤ Real.pi-1/2) : bPlus t = 0 :=
  bMinus_zero (by linarith)

def secondD (b : ℝ → ℝ) := deriv (deriv b)

theorem secondD_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (secondD b) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hb).2).2

theorem secondD_zero {b : ℝ → ℝ} {t : ℝ} {a : ℝ}
    (h : deriv b =ᶠ[𝓝 t] fun _ => a) : secondD b t = 0 :=
  h.deriv_eq.trans (deriv_const _ _)

theorem secondD_const {b : ℝ → ℝ} {t c : ℝ} (h : b =ᶠ[𝓝 t] fun _ => c) :
    secondD b t = 0 :=
  secondD_zero (a := 0) (h.deriv.mono (fun x hx => hx.trans (deriv_const x c)))

theorem left_profiles {t : ℝ} (ht : t < 1/4) :
    bMinus t = t ∧ bPlus t = 0 ∧ secondD bMinus t = 0 ∧ secondD bPlus t = 0 := by
  have hm : bMinus =ᶠ[𝓝 t] id := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact bMinus_left hx.le
  have hp : bPlus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact bPlus_zero (by linarith [Real.pi_gt_three, show x < 1/4 from hx])
  refine ⟨hm.self_of_nhds,hp.self_of_nhds,secondD_zero (a := 1) ?_,secondD_const hp⟩
  filter_upwards [hm.deriv] with x hx
  exact hx.trans (hasDerivAt_id x).deriv

theorem right_profiles {t : ℝ} (ht : Real.pi-1/4 < t) :
    bMinus t = 0 ∧ bPlus t = Real.pi-t ∧ secondD bMinus t = 0 ∧ secondD bPlus t = 0 := by
  have hm : bMinus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact bMinus_zero (by linarith [Real.pi_gt_three,show Real.pi-1/4 < x from hx])
  have hp : bPlus =ᶠ[𝓝 t] (fun x => Real.pi-x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact bPlus_right hx.le
  refine ⟨hm.self_of_nhds,hp.self_of_nhds,secondD_const hm,secondD_zero (a := -1) ?_⟩
  filter_upwards [hp.deriv] with x hx
  exact hx.trans ((hasDerivAt_id' x).const_sub Real.pi).deriv

def kXX (Fm Fp : Label → ℝ) : FieldOnCylinder :=
  fun t q => bMinus t * Fm q + bPlus t * Fp q

def kTX : FieldOnCylinder := fun _ _ => 0

def kTT (Fm Fp : Label → ℝ) : FieldOnCylinder :=
  fun t q => -secondD bMinus t * U Fm q - secondD bPlus t * U Fp q

theorem left_collar (Fm Fp : Label → ℝ) {t : ℝ} (ht : t < 1/4) (q : Label) :
    kXX Fm Fp t q = t * Fm q ∧ kTX t q = 0 ∧ kTT Fm Fp t q = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := left_profiles ht
  simp [kXX,kTX,kTT,ha,hb,hc,hd]

theorem right_collar (Fm Fp : Label → ℝ) {t : ℝ} (ht : Real.pi-1/4 < t) (q : Label) :
    kXX Fm Fp t q = (Real.pi-t) * Fp q ∧ kTX t q = 0 ∧ kTT Fm Fp t q = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := right_profiles ht
  simp [kXX,kTX,kTT,ha,hb,hc,hd]

theorem kXX_smooth (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) : SmoothField (kXX Fm Fp) := by
  obtain ⟨f,hf,ef⟩ := hm
  obtain ⟨g,hg,eg⟩ := hp
  refine ⟨fun z => bMinus z.1 * f z.2 + bPlus z.1 * g z.2,?_,?_⟩
  · intro n
    exact (((contDiff_infty.mp bMinus_smooth n).comp contDiff_fst).mul
      ((hf n).comp contDiff_snd)).add (((contDiff_infty.mp bPlus_smooth n).comp contDiff_fst).mul
        ((hg n).comp contDiff_snd))
  · intro t q
    simp only [ef,eg,kXX]

theorem kTT_smooth (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) : SmoothField (kTT Fm Fp) := by
  obtain ⟨f,hf,ef⟩ := hm.U_smooth
  obtain ⟨g,hg,eg⟩ := hp.U_smooth
  refine ⟨fun z => -secondD bMinus z.1 * f z.2 - secondD bPlus z.1 * g z.2,?_,?_⟩
  · intro n
    have hl := contDiff_infty.mp (secondD_smooth bMinus_smooth) n
    have hr := contDiff_infty.mp (secondD_smooth bPlus_smooth) n
    exact (((hl.comp contDiff_fst).neg).mul ((hf n).comp contDiff_snd)).sub
      ((hr.comp contDiff_fst).mul ((hg n).comp contDiff_snd))
  · intro t q
    simp only [ef,eg,kTT]

theorem kXX_derivative (Fm Fp : Label → ℝ) (q : Label) (t : ℝ) :
    HasDerivAt (fun x => kXX Fm Fp x q)
      (deriv bMinus t * Fm q + deriv bPlus t * Fp q) t :=
  (((bMinus_smooth.differentiable (by simp) t).hasDerivAt).mul_const (Fm q)).fun_add
    (((bPlus_smooth.differentiable (by simp) t).hasDerivAt).mul_const (Fp q))

theorem kXX_second (Fm Fp : Label → ℝ) (q : Label) (t : ℝ) :
    secondD (fun x => kXX Fm Fp x q) t =
      secondD bMinus t * Fm q + secondD bPlus t * Fp q := by
  have he : deriv (fun x => kXX Fm Fp x q) =
      fun y => deriv bMinus y * Fm q + deriv bPlus y * Fp q :=
    funext (fun y => (kXX_derivative Fm Fp q y).deriv)
  unfold secondD
  rw [he]
  have h₁ := (contDiff_infty_iff_deriv.mp bMinus_smooth).2.differentiable (by simp) t
  have h₂ := (contDiff_infty_iff_deriv.mp bPlus_smooth).2.differentiable (by simp) t
  exact ((h₁.hasDerivAt.mul_const (Fm q)).fun_add (h₂.hasDerivAt.mul_const (Fp q))).deriv

theorem along_combination {Gm Gp : Label → ℝ} (a b : ℝ)
    (hm : ∀ q : Label, HasDerivAt (fun s => Fm (spin s q)) (Gm (spin 0 q)) 0)
    (hp : ∀ q : Label, HasDerivAt (fun s => Fp (spin s q)) (Gp (spin 0 q)) 0) :
    along spin (fun q => -a * Fm q - b * Fp q) =
      fun q => -a * Gm q - b * Gp q := by
  funext q
  have hd := (((hm q).const_mul (-a)).fun_sub ((hp q).const_mul b)).deriv
  rw [spin_zero] at hd
  exact hd

theorem kTT_second (hm : Continuous Fm) (hom : Odd Fm)
    (hp : Continuous Fp) (hop : Odd Fp) (t : ℝ) (q : Label) :
    along spin (along spin (kTT Fm Fp t)) q =
      -secondD bMinus t * Fm q - secondD bPlus t * Fp q := by
  unfold kTT
  rw [along_combination (Fm := U Fm) (Fp := U Fp) (Gm := primitive Fm) (Gp := primitive Fp)
    _ _ (fun x => U_hasDerivAt hm hom x 0) (fun x => U_hasDerivAt hp hop x 0)]
  exact congrFun (along_combination (Fm := primitive Fm) (Fp := primitive Fp)
    (Gm := Fm) (Gp := Fp) _ _ (fun x => primitive_hasDerivAt hm hom x 0)
    (fun x => primitive_hasDerivAt hp hop x 0)) q

variable {k : Atlas.Tensor}

open Atlas

/-- The two covectors in the round plane, in arbitrary atlas representatives. -/
inductive Direction where
  | radial
  | angular
  | first
  | second

def form (d : Direction) (c : Chart) (p : X) : X →ₗ[ℝ] ℝ where
  toFun v := match d with
    | .radial => (chartComponent c p v).dt
    | .angular => (chartComponent c p v).α
    | .first => -(chartComponent c p v).γL
    | .second => (chartComponent c p v).βL
  map_add' u v := by cases d <;> simp [chartComponent,coframe,σ₁,σ₂,σ₃] <;> poly_close
  map_smul' a v := by cases d <;> simp [chartComponent,coframe,σ₁,σ₂,σ₃] <;> poly_close

theorem form_change (l : Direction) {c d : Chart} {p : X} (hw : w p ≠ 0)
    (h : overlap c d p) (v : X) :
    form l d (chartChange c d p) (fderiv ℝ (chartChange c d) p v) = form l c p v := by
  cases l
  · exact congrArg Background.Components.dt (chartComponent_change hw h v)
  · exact congrArg Background.Components.α (chartComponent_change hw h v)
  · exact congrArg (fun x => -x.γL) (chartComponent_change hw h v)
  · exact congrArg Background.Components.βL (chartComponent_change hw h v)

theorem form_contract (l : X →ₗ[ℝ] ℝ) (v : X) :
    (∑ i : I4, l (Pi.single i 1) * v i) = l v := by
  have hu : (∑ i : I4, v i • (Pi.single i 1 : X)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg l hu

def value (f : FieldOnCylinder) (c : Chart) (p : X) : ℝ :=
  if h : w p ≠ 0 then f (time c p) (label c p h) else 0

def pair (d e : Direction) (f : FieldOnCylinder) : Tensor :=
  fun c p i j => value f c p * form d c p (Pi.single i 1) * form e c p (Pi.single j 1)

theorem eval_pair (d e : Direction) (f : FieldOnCylinder) (c : Chart) (p u v : X) :
    eval (pair d e f) c p u v = value f c p * form d c p u * form e c p v := by
  rw [← form_contract _ u, ← form_contract _ v]
  unfold eval
  rw [Finset.mul_sum _ _ (value f c p), Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold pair
  ring

theorem pair_symm (d e : Direction) (f : FieldOnCylinder) (c : Chart) (p : X) (i j : I4) :
    pair d e f c p i j = pair e d f c p j i := by unfold pair; ring

theorem eval_change (l m : Direction) (f : FieldOnCylinder) {c d : Chart} {p : X}
    (h : overlap c d p) (u v : X) :
    eval (pair l m f) c p u v = eval (pair l m f) d (chartChange c d p)
      (fderiv ℝ (chartChange c d) p u) (fderiv ℝ (chartChange c d) p v) := by
  rw [eval_pair,eval_pair]
  have hw := Hopf.regular_iff h.samePoint
  by_cases hp : w p ≠ 0
  · have hl : label c p hp = label d (chartChange c d p) (hw.mp hp) :=
      Subtype.ext (labelValue_eq h.samePoint)
    rw [form_change l hp h,form_change m hp h,value,value,dif_pos hp,dif_pos (hw.mp hp),
      time_eq h.samePoint,hl]
  · simp only [value,dif_neg hp,dif_neg (mt hw.mpr hp),zero_mul]

theorem pair_compatible (l m : Direction) (f : FieldOnCylinder) : Compatible (pair l m f) := by
  constructor
  · intro a b p hz u v
    have he : chartChange (a,b) (!a,b) = changeBase b := by
      funext x; cases a <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using eval_change l m f (samePoint_iff_change.mp (SamePoint.base a b p hz)).1 u v
  · intro a b p hw u v
    have he : chartChange (a,b) (a,!b) = changeFiber := by
      funext x; cases b <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using eval_change l m f (samePoint_iff_change.mp (SamePoint.fiber a b p hw)).1 u v

theorem eval_add (g h : Tensor) (c : Chart) (p u v : X) :
    eval (g+h) c p u v = eval g c p u v + eval h c p u v := by
  simp only [eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem compatible_add {g h : Tensor} (hg : Compatible g) (hh : Compatible h) :
    Compatible (g + h) := by
  constructor
  · intro a b p hz u v
    rw [eval_add, eval_add, hg.1 _ _ _ hz, hh.1 _ _ _ hz]
  · intro a b p hw u v
    rw [eval_add, eval_add, hg.2 _ _ _ hw, hh.2 _ _ _ hw]

theorem value_selected (f : FieldOnCylinder) {t : ℝ} (ht : regular t) (q : Label) :
    value f (cylinder.chart t q) (cylinder.point t q) = f t q := by
  have hw := point_nonzero (ρ_pos ht) q
  have he := recover (q := q) ht hw (SamePoint.refl _ _)
  change value f (chart q) (point (ρ t) q) = _
  rw [value,dif_pos hw,he.1,he.2]

theorem form_X (d : Direction) {t : ℝ} (ht : regular t) (q : Label) :
    form d (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q) =
      match d with | .angular => (1:ℝ) | _ => 0 := by
  have he : chartComponent (chart q) (point (ρ t) q) (cylinder.X t q) = ⟨0,1,0,0,0,0⟩ := by
    rw [chartComponent_selected ht]
    simpa using flatPair t q 0 1 ht
  change form d (chart q) (point (ρ t) q) _ = _
  cases d <;> simp [form,he]

/-- Round T,K,I,J coefficients of a symmetric bilinear form. -/
structure Coeffs where
  tt : FieldOnCylinder
  tk : FieldOnCylinder
  ti : FieldOnCylinder
  tj : FieldOnCylinder
  kk : FieldOnCylinder
  ki : FieldOnCylinder
  kj : FieldOnCylinder
  ii : FieldOnCylinder
  ij : FieldOnCylinder
  jj : FieldOnCylinder

def cross (d e : Direction) (f : FieldOnCylinder) : Tensor := pair d e f + pair e d f

/-- Tensor on the regular locus. We give the cores zero values here. Global smoothness
of a particular lift requires its own collar argument. -/
def Coeffs.tensor (a : Coeffs) : Tensor :=
  pair .radial .radial a.tt + cross .radial .angular a.tk +
  cross .radial .first a.ti + cross .radial .second a.tj +
  pair .angular .angular a.kk + cross .angular .first a.ki + cross .angular .second a.kj +
  pair .first .first a.ii + cross .first .second a.ij + pair .second .second a.jj

theorem Coeffs.compatible (a : Coeffs) : Compatible a.tensor := by
  exact compatible_add
    (compatible_add (compatible_add (compatible_add (compatible_add
    (compatible_add (compatible_add (compatible_add (compatible_add
    (pair_compatible .radial .radial a.tt)
    (compatible_add (pair_compatible .radial .angular a.tk) (pair_compatible .angular .radial a.tk)))
    (compatible_add (pair_compatible .radial .first a.ti) (pair_compatible .first .radial a.ti)))
    (compatible_add (pair_compatible .radial .second a.tj) (pair_compatible .second .radial a.tj)))
    (pair_compatible .angular .angular a.kk))
    (compatible_add (pair_compatible .angular .first a.ki) (pair_compatible .first .angular a.ki)))
    (compatible_add (pair_compatible .angular .second a.kj) (pair_compatible .second .angular a.kj)))
    (pair_compatible .first .first a.ii))
    (compatible_add (pair_compatible .first .second a.ij) (pair_compatible .second .first a.ij)))
    (pair_compatible .second .second a.jj)

theorem cross_symm (d e : Direction) (f : FieldOnCylinder) (c : Chart) (p : X) (i j : I4) :
    cross d e f c p i j = cross d e f c p j i := by
  simp only [cross, Pi.add_apply]
  rw [pair_symm d e f c p i j, pair_symm e d f c p i j, add_comm]

theorem Coeffs.symmetry (a : Coeffs) (c : Chart) (p : X) (i j : I4) :
    a.tensor c p i j = a.tensor c p j i := by
  simp only [tensor,Pi.add_apply,cross_symm _ _ _ c p i j,pair_symm _ _ _ c p i j]

def Coeffs.ofMixed (Fm Fp : Label → ℝ) (ti tj ki kj ii jj : FieldOnCylinder) : Coeffs :=
  ⟨kTT Fm Fp, kTX, ti, tj, kXX Fm Fp, ki, kj, ii, fun _ _ => 0, jj⟩

theorem form_smooth (d : Direction) (c : Chart) {p : X} (hw : w p ≠ 0) (v : X) :
    ContDiffAt ℝ ∞ (fun x => form d c x v) p := by
  have hc : ContDiffAt ℝ ∞ (ambientCoords c) p := coord_smooth c hw
  have hd := (hc.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
  have h₁ (i : I4) := (contDiff_apply ℝ ℝ i).contDiffAt.comp p (labelValue_smooth c hw)
  have h₂ (i : I4) := (contDiff_apply ℝ ℝ i).contDiffAt.comp p hd.snd
  cases d
  · exact hd.fst
  · exact (((((h₁ 3).neg.mul (h₂ 0)).add ((h₁ 2).mul (h₂ 1))).sub
      ((h₁ 1).mul (h₂ 2))).add ((h₁ 0).mul (h₂ 3)))
  · simp only [form,LinearMap.coe_mk,AddHom.coe_mk,chartComponent,coframe,neg_neg]
    exact (((((h₁ 1).neg.mul (h₂ 0)).add ((h₁ 0).mul (h₂ 1))).add
      ((h₁ 3).mul (h₂ 2))).sub ((h₁ 2).mul (h₂ 3)))
  · exact (((((h₁ 2).neg.mul (h₂ 0)).sub ((h₁ 3).mul (h₂ 1))).add
      ((h₁ 0).mul (h₂ 2))).add ((h₁ 1).mul (h₂ 3)))

theorem value_smooth {f : FieldOnCylinder} (hf : SmoothField f)
    (c : Chart) {p : X} (hw : w p ≠ 0) : ContDiffAt ℝ ∞ (value f c) p := by
  obtain ⟨G,hG,he⟩ := hf
  have hs := (contDiff_infty.mpr hG).contDiffAt.comp p (coord_smooth c hw)
  apply hs.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [value,dif_pos hy,← he]
  rfl

theorem pair_smooth_regular (d e : Direction) {f : FieldOnCylinder} (hf : SmoothField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => pair d e f c y i j) p :=
  ((value_smooth hf c hp).mul (form_smooth d c hp (Pi.single i 1))).mul
    (form_smooth e c hp (Pi.single j 1))

end Twisted.Kernel9

/-! Fourier reconstruction on the three exceptional levels of the spin flow. -/
namespace Twisted.Level8
open Interpolation

inductive Orbit where
  | meridian
  | north
  | south
  deriving DecidableEq

def level : Orbit → ℝ
  | .meridian => 0
  | .north => 1
  | .south => -1

def c : Orbit → ℝ
  | .meridian => Real.sqrt 2/2
  | .north => 1
  | .south => 0

def s : Orbit → ℝ
  | .meridian => Real.sqrt 2/2
  | .north => 0
  | .south => 1

structure Euler (o : Orbit) (q : Label) (φ x : ℝ) : Prop where
  re : q.val 0 = c o * Real.cos (φ+x)
  im : q.val 3 = c o * Real.sin (φ+x)
  j : q.val 2 = s o * Real.cos (φ-x)
  i : q.val 1 = -s o * Real.sin (φ-x)

theorem Euler.spin {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x) (t : ℝ) :
    Euler o (Hopf.spin t q) φ (x+t) := by
  have hs : φ-(x+t) = φ-x-t := by poly_close
  constructor <;> simp only [Hopf.spin, Hopf.rotate, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Hopf.gen0, Hopf.gen1, Hopf.gen2, Hopf.gen3, h.re,h.im,h.j,h.i,
    hs, ← add_assoc φ x, Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add] <;> poly_close

theorem polar (u v r : ℝ) (hr : 0 ≤ r) (he : u^2 + v^2 = r^2) :
    ∃ θ : ℝ, u = r*Real.cos θ ∧ v = r*Real.sin θ := by
  let z : ℂ := ⟨u,v⟩
  have hz : ‖z‖ = r := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (u*u+v*v) = r
    rw [← sq, ← sq, he, Real.sqrt_sq hr]
  by_cases h : z = 0
  · have hu : u = 0 := congrArg Complex.re h
    have hv : v = 0 := congrArg Complex.im h
    have hr' : r = 0 := by rw [← hz,h,norm_zero]
    exact ⟨0,by simp [hu,hr'],by simp [hv,hr']⟩
  refine ⟨z.arg,?_,?_⟩
  · rw [Complex.cos_arg h,← hz,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  · rw [Complex.sin_arg,← hz,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem euler_of_level {q : Label} {o : Orbit} (hq : roundClairaut q = level o) :
    ∃ φ x, Euler o q φ x := by
  have hu := q.property
  simp [Fin.sum_univ_succ] at hu
  change (q.val 0)^2 + ((q.val 1)^2 + ((q.val 2)^2 + (q.val 3)^2)) = 1 at hu
  unfold roundClairaut at hq
  have ha : q.val 0 ^ 2 + q.val 3 ^ 2 = c o ^ 2 := by
    cases o <;> simp only [c,level] at * <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : q.val 2 ^ 2 + (-q.val 1)^2 = s o ^ 2 := by
    cases o <;> simp only [s,level] at * <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨a,ha₁,ha₂⟩ := polar _ _ _ (by cases o <;> simp [c]; positivity) ha
  obtain ⟨b,hb₁,hb₂⟩ := polar _ _ _ (by cases o <;> simp [s]; positivity) hb
  refine ⟨(a+b)/2,(a-b)/2,?_⟩
  have hp : (a+b)/2+(a-b)/2 = a := by poly_close
  have hm : (a+b)/2-(a-b)/2 = b := by poly_close
  constructor <;> simp only [hm,hp] <;> linarith

theorem euler_of_special {q : Label} (hq : special q) :
    ∃ o φ x, Euler o q φ x := by
  rcases hq with h|h|h
  · exact ⟨.meridian,euler_of_level h⟩
  · exact ⟨.north,euler_of_level h⟩
  · exact ⟨.south,euler_of_level h⟩

def freq (j : Fin 8) : ℝ := 7 - 2*(j.val:ℝ)

def series (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (w : Fin 10 → ℚ) :=
  match o with
  | .meridian => (∑ j : Fin 8, (w ⟨j.val,by omega⟩:ℝ) *
      Real.cos (ℓ*φ + freq j*x)) / Real.sqrt 2
  | .north => (w 8:ℝ) * Real.cos (ℓ*φ + ℓ*x)
  | .south => (w 9:ℝ) * Real.cos (ℓ*φ - ℓ*x)

def Y₂ (o : Orbit) (φ x : ℝ) :=
  Real.sqrt 2 * series o φ x 3 (normalized 3 coeff3) +
    series o φ x 1 (normalized 1 coeff1)

def θ : Orbit → ℝ → ℝ → ℝ
  | .meridian, φ, x => 3*φ+x
  | .north, φ, x => φ+x
  | .south, φ, x => x-φ

theorem table (o : Orbit) (φ x : ℝ) : Y₂ o φ x = Real.cos (θ o φ x) := by
  have he₃ : normalized 3 coeff3 = fun i => (target3 i : ℚ) := funext three
  have he₁ : normalized 1 coeff1 = fun i => (target1 i : ℚ) := funext one
  unfold Y₂
  rw [he₃,he₁]
  cases o
  · simp only [series,θ]
    rw [Fin.sum_univ_eight,Fin.sum_univ_eight]
    norm_num [target3,target1,freq]
    field_simp
  · norm_num [series,θ,target3,target1]
  · norm_num [series,θ,target3,target1]
    rw [show φ - x = -(x-φ) from by poly_close,Real.cos_neg]

theorem Y₂_flow (o : Orbit) (φ x t : ℝ) :
    Y₂ o φ (x+t) = Real.cos (t+θ o φ x) := by
  rw [table]
  congr 1
  cases o <;> simp only [θ] <;> ring

def Y₁ (o : Orbit) (φ x : ℝ) :=
  (-Y₂ o φ (x + Real.pi/4 + Real.pi/2) - Y₂ o φ (x + Real.pi/4)) / Real.sqrt 2

theorem Y₁_flow (o : Orbit) (φ x t : ℝ) :
    Y₁ o φ (x+t) = Real.sin (t + θ o φ x) := by
  have hh : Real.sqrt 2 ≠ 0 := by positivity
  unfold Y₁
  rw [Y₂_flow o φ (x+t+Real.pi/4) (Real.pi/2),table o φ (x+t+Real.pi/4)]
  have he : θ o φ (x+t+Real.pi/4) = (t+θ o φ x) + Real.pi/4 := by
    cases o <;> simp only [θ] <;> poly_close
  rw [he, Real.cos_add (Real.pi/2),Real.cos_pi_div_two,Real.sin_pi_div_two,
    Real.sin_add (t+θ o φ x),Real.cos_add (t+θ o φ x),Real.cos_pi_div_four,Real.sin_pi_div_four]
  field_simp
  poly_close

end Twisted.Level8

/-!
# The low-frequency round input in Section 8

In the degree n representation the coefficient of z^(n-j) w^j is
the coefficient of X^j after setting z = 1, w = X. This gives an
ordinary polynomial model for both columns of the quaternion matrix.
-/

namespace Twisted.End8
open Interpolation Polynomial
open Complex (I)

def generatorI (x : Atlas.X) : Atlas.X := ![-x 1,x 0,x 3,-x 2]

def rotateI (u : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos u • x + Real.sin u • generatorI x

theorem rotateI_sq (u : ℝ) (x : Atlas.X) :
    (∑ i, rotateI u x i ^ 2) = ∑ i, x i ^ 2 := by
  have h1 : (rotateI u x 0)^2 + (rotateI u x 1)^2 = x 0^2 + x 1^2 := by
    simpa [rotateI,generatorI,sub_eq_add_neg] using Hopf.rotate_pair u (x 0) (x 1)
  have h2 : (rotateI u x 3)^2 + (rotateI u x 2)^2 = x 3^2 + x 2^2 := by
    simpa [rotateI,generatorI,sub_eq_add_neg] using Hopf.rotate_pair u (x 3) (x 2)
  simp only [Fin.sum_univ_succ]
  change (rotateI u x 0)^2 + ((rotateI u x 1)^2 + ((rotateI u x 2)^2 +
      ((rotateI u x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [h1,h2]

def spinI (u : ℝ) (q : Label) : Label := ⟨rotateI u q.val,(rotateI_sq u q.val).trans q.property⟩

def Z (x : Atlas.X) : Polynomial ℂ :=
  C ((x 0 : ℂ) + I*x 3) + C ((x 2 : ℂ) + I*x 1) * X

def W (x : Atlas.X) : Polynomial ℂ :=
  C (-(x 2 : ℂ) + I*x 1) + C ((x 0 : ℂ) - I*x 3) * X

def rep (ℓ n : ℕ) (v : ℕ → ℂ) (x : Atlas.X) : ℂ :=
  (∑ j ∈ Finset.range (n+1), C (v j) * Z x ^ (n-j) * W x ^ j).coeff ((n-ℓ)/2)

def input (t : Term) (j : ℕ) : ℂ := (binomCoeff t.n (exponent t) j : ℂ)

def f (ℓ : ℕ) (t : Term) (x : Atlas.X) := rep ℓ t.n (input t) x

def scale (ℓ : ℕ) : ℂ := if ℓ = 3 then (Real.sqrt 2 : ℂ) else 1

def coefficient (ℓ : ℕ) (t : Term) : ℂ :=
  ((if ℓ = 3 then coeff3 t else coeff1 t : ℤ) : ℂ) / (vectorScale : ℂ)

def weighted (ℓ : ℕ) (t : Term) (x : Atlas.X) : ℂ :=
  (8 / I) * scale ℓ * coefficient ℓ t * f ℓ t x

def ambient (ℓ : ℕ) (x : Atlas.X) : ℂ :=
  (terms.map (fun t => weighted ℓ t x)).sum

def F (ℓ : ℕ) (q : Label) : ℂ := ambient ℓ q.val

def minus (q : Label) : ℝ := (F 3 q + F 1 q).re

def plus (q : Label) : ℝ :=
  (minus (Hopf.spin (Real.pi/2) q) - minus q) / Real.sqrt 2

private theorem sign_cast (j : ℕ) : (signPow j : ℂ) = (-1 : ℂ)^j := by
  simp [signPow,neg_one_pow_eq_ite,Nat.even_iff]

theorem coeff_one_sub_X (j k : ℕ) :
    ((1-X)^j : Polynomial ℂ).coeff k = (-1:ℂ)^k * (j.choose k : ℂ) := by
  have e : (1-X : Polynomial ℂ) = C (-1 : ℂ) * (X + C (-1)) := by simp; poly_close
  rw [e,mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,← pow_add]
  by_cases hk : k ≤ j
  · rw [show j + (j-k) = k + 2*(j-k) by omega, pow_add,pow_mul]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private theorem folded (L : List ℕ) (f : ℕ → ℤ) :
    L.foldr (fun i acc => f i + acc) 0 = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, List.map_cons,List.sum_cons,ih]

theorem binom_coeff (n j r : ℕ) (hj : j ≤ n) :
    ((1+X)^(n-j) * (1-X)^j : Polynomial ℂ).coeff r = (binomCoeff n (n-j) r : ℂ) := by
  let f : ℕ → ℤ := fun i => signPow (r-i) * Int.ofNat
    (Nat.choose (n-j) i * Nat.choose (n-(n-j)) (r-i))
  have hb : binomCoeff n (n-j) r = ∑ i ∈ Finset.range (r+1), f i := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range, ← folded]
    rfl
  rw [hb, Int.cast_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff_one_add_X_pow,coeff_one_sub_X,f,Int.cast_mul,sign_cast,
    Nat.sub_sub_self hj,Int.ofNat_eq_coe,Int.cast_natCast,Nat.cast_mul]
  poly_close

theorem spinI_zero (q : Label) : spinI 0 q = q := by
  apply Subtype.ext
  simp [spinI,rotateI]

@[simp] theorem gen0 (x : Atlas.X) : generatorI x 0 = -x 1 := rfl
@[simp] theorem gen1 (x : Atlas.X) : generatorI x 1 = x 0 := rfl
@[simp] theorem gen2 (x : Atlas.X) : generatorI x 2 = x 3 := rfl
@[simp] theorem gen3 (x : Atlas.X) : generatorI x 3 = -x 2 := rfl

theorem spinI_add (u v : ℝ) (q : Label) : spinI (u+v) q = spinI u (spinI v q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spinI,rotateI,Real.sin_add,Real.cos_add] <;> poly_close

theorem spinI_half (q : Label) : spinI Real.pi q = Hopf.spin Real.pi q := by
  apply Subtype.ext
  simp [spinI,rotateI,Hopf.spin_half]

theorem quarter_spinI (u : ℝ) (q : Label) :
    Hopf.spin (Real.pi/2) (spinI u q) = spinI (-u) (Hopf.spin (Real.pi/2) q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spinI,rotateI,Hopf.spin,Hopf.rotate] <;> poly_close

theorem rotateI_smooth : ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => rotateI z.1 z.2) := by
  have h : ContDiff ℝ ∞ generatorI := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [generatorI] <;> fun_prop
  exact (contDiff_fst.cos.smul contDiff_snd).add (contDiff_fst.sin.smul (h.comp contDiff_snd))

theorem spinI_continuous : Continuous (fun z : ℝ × Label => spinI z.1 z.2) :=
  (rotateI_smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun p : ℝ × Label => (p.1,p.2.val))).subtype_mk _

private def SmoothPoly (P : Atlas.X → Polynomial ℂ) : Prop :=
  ∀ j, ContDiff ℝ ∞ (fun x => (P x).coeff j)

private theorem SmoothPoly.mul {P Q : Atlas.X → Polynomial ℂ}
    (hP : SmoothPoly P) (hQ : SmoothPoly Q) : SmoothPoly (fun x => P x * Q x) := by
  intro j
  simp only [coeff_mul]
  exact ContDiff.sum (f := fun (y : ℕ × ℕ) x => (P x).coeff y.1 * (Q x).coeff y.2)
    (fun y _ => (hP y.1).mul (hQ y.2))

private theorem SmoothPoly.pow {P : Atlas.X → Polynomial ℂ}
    (hP : SmoothPoly P) (n : ℕ) : SmoothPoly (fun x => P x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ => contDiff_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hP

private theorem linear_smooth {a b : Atlas.X → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    SmoothPoly (fun x => C (a x) + C (b x) * X) := by
  intro j
  simp only [coeff_add,coeff_C,coeff_C_mul_X]
  split_ifs <;> first | exact ha.add contDiff_const | exact contDiff_const.add hb |
    exact contDiff_const | exact ha.add hb

private theorem coord_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x : Atlas.X => (x i : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)

private theorem Z_smooth : SmoothPoly Z :=
  linear_smooth ((coord_smooth 0).add (contDiff_const.mul (coord_smooth 3)))
    ((coord_smooth 2).add (contDiff_const.mul (coord_smooth 1)))

private theorem W_smooth : SmoothPoly W :=
  linear_smooth ((coord_smooth 2).neg.add (contDiff_const.mul (coord_smooth 1)))
    ((coord_smooth 0).sub (contDiff_const.mul (coord_smooth 3)))

theorem rep_smooth (ℓ n : ℕ) (v : ℕ → ℂ) : ContDiff ℝ ∞ (rep ℓ n v) := by
  unfold rep
  simp only [finset_sum_coeff]
  apply ContDiff.sum
  intro j _
  have hC : SmoothPoly (fun _ => C (v j)) := fun _ => contDiff_const
  exact ((hC.mul (Z_smooth.pow (n-j))).mul (W_smooth.pow j)) ((n-ℓ)/2)

theorem ambient_smooth (ℓ : ℕ) : ContDiff ℝ ∞ (ambient ℓ) := by
  have h (L : List Term) : ContDiff ℝ ∞ (fun x => (L.map (fun t => weighted ℓ t x)).sum) := by
    induction L with
    | nil => exact contDiff_const
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (contDiff_const.mul (rep_smooth ℓ t.n (input t))).add ih
  exact h terms

theorem F_continuous (ℓ : ℕ) : Continuous (F ℓ) :=
  (ambient_smooth ℓ).continuous.comp continuous_subtype_val

theorem minus_smooth : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = minus q :=
  ⟨_,Complex.reCLM.contDiff.comp ((ambient_smooth 3).add (ambient_smooth 1)),fun _ => rfl⟩

private theorem phase_smooth {m : Label → ℝ}
    (h : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = m q) :
    ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label,
      f q.val = (m (Hopf.spin (Real.pi/2) q) - m q) / Real.sqrt 2 := by
  obtain ⟨f,hf,he⟩ := h
  have hs : ContDiff ℝ ∞ (Hopf.rotate (Real.pi/2)) := by
    apply contDiff_infty.mpr
    intro n
    exact (Hopf.rotate_smooth n).comp (f := fun x : Atlas.X => (Real.pi/2,x))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨fun x => (f (Hopf.rotate (Real.pi/2) x) - f x) / Real.sqrt 2,
    ((hf.comp hs).sub hf).div_const _,?_⟩
  intro q
  rw [← he,← he]
  rfl

theorem plus_smooth : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = plus q :=
  phase_smooth (m := minus) minus_smooth

theorem minus_continuous : Continuous minus := by
  obtain ⟨f,h,he⟩ := minus_smooth
  exact (h.continuous.comp continuous_subtype_val).congr he

theorem plus_continuous : Continuous plus := by
  obtain ⟨f,h,he⟩ := plus_smooth
  exact (h.continuous.comp continuous_subtype_val).congr he

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem input_product {t : Term} (ht : t ∈ terms) (P Q : Polynomial ℂ) :
    (∑ j ∈ Finset.range (t.n+1), C (input t j) * P ^ (t.n-j) * Q ^ j) =
    (P+Q)^(exponent t) * (P-Q)^(t.n - exponent t) := by
  have h : (t.n,exponent t) ∈ [(3,0),(3,3),(5,0),(5,1),(5,4),(5,5),(7,1),(7,2),(7,5),(7,6)] := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  simp only [List.mem_cons,List.not_mem_nil,or_false, Prod.mk.injEq] at h
  unfold input
  rcases h with ⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩
  all_goals
    rw [ha,hn]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,map_intCast]
    norm_num [binomCoeff,
      signPow,Nat.choose,List.range_succ,List.foldr_append]
    poly_close

theorem Z_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) = C (Real.cos u : ℂ) * Z x + C ((Real.sin u : ℂ)*I) * W x := by
  have hi : (C I : Polynomial ℂ)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [Z,W,rotateI]
  ring_nf
  simp only [hi]
  poly_close

theorem W_rotateI (u : ℝ) (x : Atlas.X) :
    W (rotateI u x) = C (Real.cos u : ℂ) * W x + C ((Real.sin u : ℂ)*I) * Z x := by
  have hi : (C I : Polynomial ℂ)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [Z,W,rotateI]
  ring_nf
  simp only [hi]
  poly_close

theorem Z_add_W_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) + W (rotateI u x) = C (Complex.exp (u*I)) * (Z x + W x) := by
  rw [Z_rotateI,W_rotateI,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,map_add]
  ring

theorem Z_sub_W_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) - W (rotateI u x) = C (Complex.exp ((-u : ℝ)*I)) * (Z x - W x) := by
  rw [Z_rotateI,W_rotateI,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_mul,map_add,map_neg]
  poly_close

theorem exponent_weight {t : Term} (ht : t ∈ terms) :
    (exponent t : ℤ) - ((t.n - exponent t : ℕ) : ℤ) = t.r := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem char_eq {t : Term} (ht : t ∈ terms) (u : ℝ) :
    Complex.exp (u*I) ^ exponent t * Complex.exp ((-u : ℝ)*I) ^ (t.n - exponent t) =
    Complex.exp (↑((t.r:ℝ)*u)*I) := by
  have he : (exponent t : ℂ) - ((t.n - exponent t : ℕ) : ℂ) = (t.r : ℂ) := by
    exact_mod_cast exponent_weight ht
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_intCast,← he]
  congr 1
  ring

theorem f_spinI (ℓ : ℕ) {t : Term} (ht : t ∈ terms) (u : ℝ) (q : Label) :
    f ℓ t (spinI u q).val = Complex.exp (↑((t.r:ℝ)*u)*I) * f ℓ t q.val := by
  unfold f rep
  rw [input_product ht,input_product ht]
  simp only [spinI,Z_add_W_rotateI,Z_sub_W_rotateI,mul_pow]
  rw [mul_mul_mul_comm,← map_pow,← map_pow,← map_mul,char_eq ht,coeff_C_mul]

theorem weighted_spinI (ℓ : ℕ) {t : Term} (ht : t ∈ terms) (u : ℝ) (q : Label) :
    weighted ℓ t (spinI u q).val =
      Complex.exp (↑((t.r:ℝ)*u)*I) * weighted ℓ t q.val := by
  rw [weighted,weighted,f_spinI ℓ ht]
  ring

end Twisted.End8

/-!
# The degree-wise operator in Section 8

A vector v lists the coefficients of z^(n-j) w^j in order of increasing j.
The first n+1 entries are the homogeneous polynomial. When looking up a
neighbor outside that range, the infinitesimal generator uses zero.
The group element i and the infinitesimal action along i are distinct.
-/

namespace Twisted.Spectral8
open Interpolation
open Complex (I)

abbrev Vector := ℕ → ℂ

def weight (n j : ℕ) : ℂ := (n : ℂ) - 2 * j

def K (n : ℕ) (v : Vector) : Vector :=
  fun j => I * weight n j * v j

def invK (n : ℕ) (v : Vector) : Vector :=
  fun j => v j / (I * weight n j)

def Qi (n : ℕ) (v : Vector) : Vector :=
  fun j => I ^ n * v (n-j)

def Iop (n : ℕ) (v : Vector) : Vector :=
  fun j => I * ((j+1 : ℕ) * (if j < n then v (j+1) else 0) +
    (n+1-j : ℕ) * (if j = 0 then 0 else v (j-1)))

def Y (n : ℕ) (v : Vector) : Vector :=
  let u := invK n (invK n v)
  fun j => K n (K n (Qi n u - Iop n u)) j / 8

theorem weight_sq (n j : ℕ) : weight n j ^ 2 = (weightSq n j : ℂ) := by
  unfold weightSq weight
  rcases le_total (2*j) n with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]
    push_cast
    rfl
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    push_cast
    poly_close

theorem K_sq (n : ℕ) (v : Vector) (j : ℕ) :
    K n (K n v) j = -(weightSq n j : ℂ) * v j := by
  unfold K
  rw [← weight_sq]
  linear_combination weight n j ^ 2 * v j * Complex.I_sq

theorem invK_sq (n : ℕ) (v : Vector) (j : ℕ) :
    invK n (invK n v) j = -(v j / (weightSq n j : ℂ)) := by
  unfold invK
  rw [div_div, ← sq, mul_pow, Complex.I_sq, weight_sq, neg_one_mul,div_neg_eq_neg_div]

theorem audit {t : Term} (ht : t ∈ terms) :
    exactQuotient vectorScale t.d3 = true ∧
    exactQuotient vectorScale t.d1 = true ∧
    exactQuotient meridianScale (2 ^ ((t.n - 1) / 2)) = true ∧
    ∀ j ≤ t.n, exactQuotient pScale (weightSq t.n j) = true := by
  have h := List.all_eq_true.mp denominatorAudit t ht
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1.1.2,h.1.1.2,h.1.2,fun j hj => h.2 j (Nat.lt_succ_iff.mpr hj)⟩

theorem unscale {m d : ℕ} (h : exactQuotient m d = true) :
    ((m / d : ℕ) : ℂ) = (m : ℂ) / d := by
  simp only [exactQuotient,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.1
  exact (eq_div_iff hd).mpr (by exact_mod_cast h.2)

theorem power_I {t : Term} (ht : t ∈ terms) :
    I ^ t.n = I * (signPow ((t.n - 1)/2) : ℂ) := by
  have h : t.n = 3 ∨ t.n = 5 ∨ t.n = 7 := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h with h|h|h <;> rw [h] <;> norm_num [signPow,pow_succ,Complex.I_mul_I]

def input (t : Term) : Vector :=
  fun k => (binomCoeff t.n (exponent t) k : ℂ)

theorem weight_ne {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    weight t.n j ≠ 0 := by
  have h := (audit ht).2.2.2 j hj
  simp only [exactQuotient,Bool.and_eq_true,bne_iff_ne] at h
  have hn : (weightSq t.n j : ℂ) ≠ 0 := by exact_mod_cast h.1
  intro hz
  rw [← weight_sq,hz] at hn
  simp at hn

theorem K_invK {t : Term} (ht : t ∈ terms) (v : Vector) {j : ℕ} (hj : j ≤ t.n) :
    K t.n (invK t.n v) j = v j :=
  mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (weight_ne ht hj))

theorem invK_invK_input {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    invK t.n (invK t.n (input t)) j = -((pScaled t j : ℂ) / pScale) := by
  rw [invK_sq,pScaled,if_pos hj,Int.cast_mul,Int.ofNat_eq_coe,Int.cast_natCast,
    unscale ((audit ht).2.2.2 j hj),input]
  have h : (pScale : ℂ) ≠ 0 := by norm_num [pScale]
  simp only [div_eq_mul_inv]
  field_simp

theorem Y_input {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    Y t.n (fun k => (binomCoeff t.n (exponent t) k : ℂ)) j =
      (I / 8) * ((zScaled t j : ℂ) / pScale) := by
  let v := invK t.n (invK t.n (input t))
  have h₁ : (if j < t.n then v (j+1) else 0) = -((pScaled t (j+1) : ℂ) / pScale) := by
    split
    next h => exact invK_invK_input ht h
    next h => simp [pScaled,show ¬ j+1 ≤ t.n by omega]
  have h₂ : (if j = 0 then 0 else v (j-1)) =
      -(((if j = 0 then 0 else pScaled t (j-1) : ℤ) : ℂ) / pScale) := by
    split
    next => simp
    next => exact invK_invK_input ht (by omega)
  have h₃ : v (t.n-j) = -((pScaled t (t.n-j) : ℂ) / pScale) :=
    invK_invK_input ht (by omega)
  change K t.n (K t.n (Qi t.n v - Iop t.n v)) j / 8 = _
  rw [K_sq,Pi.sub_apply,Qi,Iop,h₁,h₂,h₃,power_I ht]
  simp only [zScaled,Int.cast_mul,Int.cast_sub,Int.ofNat_eq_coe,Int.cast_natCast]
  poly_close

/-- The coefficient in the Y image of one weighted summand of F. -/
def weightedY (ℓ : ℕ) (t : Term) (j : ℕ) : ℂ :=
  (8/I) * End8.scale ℓ * End8.coefficient ℓ t * Y t.n (End8.input t) j

theorem weightedY_eq (ℓ : ℕ) {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    weightedY ℓ t j = End8.scale ℓ * End8.coefficient ℓ t *
      ((zScaled t j : ℂ) / pScale) := by
  have hy : Y t.n (End8.input t) j = (I / 8) * ((zScaled t j : ℂ) / pScale) :=
    Y_input ht hj
  rw [weightedY,hy]
  field_simp

/-- The first eight rows use the extra √2 meridian normalization. -/
def column (ℓ : ℕ) (row : Fin 10) (t : Term) : ℂ :=
  let off := (7-t.n) / 2
  if row.val < 8 then
    if off ≤ row.val ∧ row.val ≤ off + t.n then
      let j := row.val - off
      (signPow j : ℂ) * (binomCoeff t.n (t.n-j) ((t.n-ℓ)/2) : ℂ) *
        weightedY ℓ t j / (2 ^ ((t.n-1)/2))
    else 0
  else if row.val = 8 then weightedY ℓ t ((t.n - ℓ)/2)
  else
    let j := (t.n+ℓ)/2
    (signPow j : ℂ) * weightedY ℓ t j

theorem column_eq {ℓ : ℕ} (row : Fin 10) {t : Term} (ht : t ∈ terms) (hℓ : ℓ ≤ t.n) :
    column ℓ row t = End8.scale ℓ * ((entry ℓ row t : ℂ) *
      ((if ℓ = 3 then coeff3 t else coeff1 t : ℤ) : ℂ) / (commonScale : ℂ)) := by
  have hp : (pScale : ℂ) ≠ 0 := by norm_num [pScale]
  have hm : (meridianScale : ℂ) ≠ 0 := by norm_num [meridianScale]
  have hv : (vectorScale : ℂ) ≠ 0 := by norm_num [vectorScale]
  have he := unscale (audit ht).2.2.1
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  simp only [column,entry,commonScale,Int.ofNat_eq_coe,Nat.cast_mul]
  split
  · split
    · next hh =>
        rw [weightedY_eq _ ht (by omega), End8.coefficient]
        simp only [Int.cast_mul,Int.cast_natCast,he]
        field_simp
    · simp
  · split
    · rw [weightedY_eq _ ht (by omega), End8.coefficient]
      simp only [Int.cast_mul,Int.cast_natCast]
      field_simp
    · rw [weightedY_eq _ ht (by omega), End8.coefficient]
      simp only [Int.cast_mul,Int.cast_natCast]
      field_simp

end Twisted.Spectral8

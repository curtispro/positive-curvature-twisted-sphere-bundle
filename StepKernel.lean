import Twisted

/-!
# Sections 5 and 9. Round first variation in the linear kernel

The actual round spin action has a deck shift after time π. Integrating
over this half-period gives a right inverse to the flow derivative on odd
data. Applying the inverse twice cancels the radial second derivative of
the XX entry. The tensor construction keeps the purely tangential lift
separate from the smoothly supported radial correction.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Kernel9
open MeasureTheory Filter Topology
open scoped ContDiff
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

theorem U_continuous (h : Continuous F) : Continuous (U F) :=
  primitive_continuous (primitive_continuous h)

theorem Odd.U_odd (h : Odd F) : Odd (U F) := h.primitive_odd.primitive_odd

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
    along spin (along spin (U F)) = F := by
  rw [along_U hc ho,along_primitive hc ho]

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

theorem disjoint (t : ℝ) : bMinus t = 0 ∨ bPlus t = 0 := by
  rcases le_total (1/2) t with h | h
  · exact Or.inl (bMinus_zero h)
  · exact Or.inr (bPlus_zero (by linarith [Real.pi_gt_three]))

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

theorem kTT_support (Fm Fp : Label → ℝ) : InteriorSupport (kTT Fm Fp) := by
  refine ⟨1/4,by norm_num,?_⟩
  intro t q ht
  exact ht.elim (fun h => (left_collar Fm Fp h q).2.2)
    (fun h => (right_collar Fm Fp (by linarith) q).2.2)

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

structure Entries (k : Atlas.Tensor) (Fm Fp : Label → ℝ) : Prop where
  xx : ∀ t q, regular t → cylinder.pull k cylinder.X cylinder.X t q = kXX Fm Fp t q
  tx : ∀ t q, regular t → cylinder.pull k cylinder.T cylinder.X t q = kTX t q
  tt : ∀ t q, regular t → cylinder.pull k cylinder.T cylinder.T t q = kTT Fm Fp t q

variable {k : Atlas.Tensor}

theorem Entries.kernel (h : Entries k Fm Fp) (hm : Continuous Fm) (hom : Odd Fm)
    (hp : Continuous Fp) (hop : Odd Fp) (t : ℝ) (q : Label) (ht : regular t) :
    cylinder.lin k t q = 0 := by
  have hx : (fun r => cylinder.pull k cylinder.X cylinder.X r q) =ᶠ[𝓝 t]
      (fun r => kXX Fm Fp r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact h.xx r q hr
  have hmixed : (fun r => along cylinder.φ (cylinder.pull k cylinder.T cylinder.X r) q)
      =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have he : cylinder.pull k cylinder.T cylinder.X r = fun _ => 0 :=
      funext (fun p => h.tx r p hr)
    rw [he]
    exact deriv_const _ _
  have he : cylinder.pull k cylinder.T cylinder.T t = kTT Fm Fp t :=
    funext (fun p => h.tt t p ht)
  unfold Cylinder.lin
  rw [hmixed.deriv_eq,deriv_const,hx.deriv.deriv_eq,he]
  change 0 - secondD (fun r => kXX Fm Fp r q) t / 2 -
    along spin (along spin (kTT Fm Fp t)) q / 2 = 0
  rw [kXX_second,kTT_second hm hom hp hop]
  ring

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
  map_add' u v := by cases d <;> simp [chartComponent,coframe,σ₁,σ₂,σ₃] <;> ring
  map_smul' a v := by cases d <;> simp [chartComponent,coframe,σ₁,σ₂,σ₃] <;> ring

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

theorem form_T (d : Direction) {t : ℝ} (ht : regular t) (q : Label) :
    form d (cylinder.chart t q) (cylinder.point t q) (cylinder.T t q) =
      match d with | .radial => (1:ℝ) | _ => 0 := by
  have he : chartComponent (chart q) (point (ρ t) q) (cylinder.T t q) = ⟨1,0,0,0,0,0⟩ := by
    rw [chartComponent_selected ht]
    simpa using flatPair t q 1 0 ht
  change form d (chart q) (point (ρ t) q) _ = _
  cases d <;> simp [form,he]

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

set_option maxHeartbeats 600000 in
theorem Coeffs.pull_entries (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    cylinder.pull a.tensor cylinder.T cylinder.T t q = a.tt t q ∧
    cylinder.pull a.tensor cylinder.T cylinder.X t q = a.tk t q ∧
    cylinder.pull a.tensor cylinder.X cylinder.X t q = a.kk t q := by
  simp [tensor,cross,Cylinder.pull,eval_add,eval_pair,value_selected _ ht,form_T _ ht,form_X _ ht]

theorem Coeffs.entries (a : Coeffs) (Fm Fp : Label → ℝ) (htt : a.tt = kTT Fm Fp)
    (htk : a.tk = kTX) (hkk : a.kk = kXX Fm Fp) : Entries a.tensor Fm Fp := by
  constructor
  · intro t q ht
    rw [(a.pull_entries t q ht).2.2, hkk]
  · intro t q ht
    rw [(a.pull_entries t q ht).2.1, htk]
  · intro t q ht
    rw [(a.pull_entries t q ht).1, htt]

def Coeffs.ofMixed (Fm Fp : Label → ℝ) (ti tj ki kj ii jj : FieldOnCylinder) : Coeffs :=
  ⟨kTT Fm Fp, kTX, ti, tj, kXX Fm Fp, ki, kj, ii, fun _ _ => 0, jj⟩

theorem ofMixed_entries (Fm Fp : Label → ℝ) (ti tj ki kj ii jj : FieldOnCylinder) :
    Entries (Coeffs.ofMixed Fm Fp ti tj ki kj ii jj).tensor Fm Fp :=
  Coeffs.entries _ Fm Fp rfl rfl rfl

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

theorem value_zero_near_core {f : FieldOnCylinder} (hf : InteriorSupport f)
    (c : Chart) {p : X} (hw : w p = 0) : ∀ᶠ y in 𝓝 p, value f c y = 0 := by
  obtain ⟨a,ha,hf⟩ := hf
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show chartDepth c p < a by
    rwa [chartDepth_zero c hw]))] with y hy
  by_cases h : w y ≠ 0
  · rw [value,dif_pos h]
    apply hf
    change chartDepth c y < a at hy
    rw [chartDepth_eq c h] at hy
    split at hy
    · right; linarith
    · exact Or.inl hy
  · rw [value,dif_neg h]

theorem pair_smooth (d e : Direction) {f : FieldOnCylinder} (hf : SmoothField f)
    (hs : InteriorSupport f) (c : Chart) (i j : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => pair d e f c p i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : w p ≠ 0
  · exact contDiffAt_infty.mp (((value_smooth hf c hp).mul
      (form_smooth d c hp (Pi.single i 1))).mul (form_smooth e c hp (Pi.single j 1))) n
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [value_zero_near_core hs c (not_ne_iff.mp hp)] with y hy
    simp [pair,hy]

def correction (Fm Fp : Label → ℝ) : Tensor := pair .radial .radial (kTT Fm Fp)

theorem correction_variation (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) :
    Variation (correction Fm Fp) :=
  ⟨pair_smooth _ _ (kTT_smooth hm hp) (kTT_support Fm Fp),
    pair_symm _ _ _, pair_compatible _ _ _⟩

/-- The scalar coefficients extend smoothly in the product coordinates.
This condition is independent of regularity in the charts at the two cores. -/
structure Coeffs.Smooth (a : Coeffs) : Prop where
  tt : SmoothField a.tt
  tk : SmoothField a.tk
  ti : SmoothField a.ti
  tj : SmoothField a.tj
  kk : SmoothField a.kk
  ki : SmoothField a.ki
  kj : SmoothField a.kj
  ii : SmoothField a.ii
  ij : SmoothField a.ij
  jj : SmoothField a.jj

theorem ofMixed_smooth (hm : SmoothLabel Fm) (hp : SmoothLabel Fp)
    {ti tj ki kj ii jj : FieldOnCylinder} (hti : SmoothField ti) (htj : SmoothField tj)
    (hki : SmoothField ki) (hkj : SmoothField kj) (hii : SmoothField ii) (hjj : SmoothField jj) :
    (Coeffs.ofMixed Fm Fp ti tj ki kj ii jj).Smooth := by
  have h0 : SmoothField (fun _ _ => 0) := ⟨fun _ => 0,fun _ => contDiff_const,fun _ _ => rfl⟩
  exact ⟨kTT_smooth hm hp, h0, hti, htj, kXX_smooth hm hp, hki, hkj, hii, h0, hjj⟩

theorem pair_smooth_regular (d e : Direction) {f : FieldOnCylinder} (hf : SmoothField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => pair d e f c y i j) p :=
  ((value_smooth hf c hp).mul (form_smooth d c hp (Pi.single i 1))).mul
    (form_smooth e c hp (Pi.single j 1))

theorem cross_smooth_regular (d e : Direction) {f : FieldOnCylinder} (hf : SmoothField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => cross d e f c y i j) p :=
  (pair_smooth_regular d e hf c hp i j).add (pair_smooth_regular e d hf c hp i j)

theorem Coeffs.Smooth.regular {a : Coeffs} (h : a.Smooth) (c : Chart)
    {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => a.tensor c y i j) p := by
  have htt := pair_smooth_regular .radial .radial h.tt c hp i j
  have htk := cross_smooth_regular .radial .angular h.tk c hp i j
  have hti := cross_smooth_regular .radial .first h.ti c hp i j
  have htj := cross_smooth_regular .radial .second h.tj c hp i j
  have hkk := pair_smooth_regular .angular .angular h.kk c hp i j
  have hki := cross_smooth_regular .angular .first h.ki c hp i j
  have hkj := cross_smooth_regular .angular .second h.kj c hp i j
  have hii := pair_smooth_regular .first .first h.ii c hp i j
  have hij := cross_smooth_regular .first .second h.ij c hp i j
  have hjj := pair_smooth_regular .second .second h.jj c hp i j
  exact (((((((((htt.add htk).add hti).add htj).add hkk).add hki).add hkj).add hii).add hij).add hjj)

theorem Coeffs.Smooth.variation {a : Coeffs} (h : a.Smooth)
    (hcore : ∀ c p, w p = 0 → ∀ i j, ContDiffAt ℝ ∞ (fun y => a.tensor c y i j) p) :
    Variation a.tensor := by
  refine ⟨?_,a.symmetry,a.compatible⟩
  intro c i j n
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hw : w p = 0
  · exact contDiffAt_infty.mp (hcore c p hw i j) n
  · exact contDiffAt_infty.mp (h.regular c hw i j) n

end Twisted.Kernel9
end

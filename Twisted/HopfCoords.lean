import Twisted.TimeFTC

noncomputable section
set_option autoImplicit false

/-!
# Coordinates of the regular Hopf cylinder

Write q as a unit pair of complex numbers (a,b), using the orientation in
which right multiplication by i rotates both entries in the same direction.
On the finite fiber charts the map to ℂ² forgets the projective direction.
Away from the zero section it recovers this direction and the spin label.
-/
namespace Twisted.Hopf
open Atlas
open scoped ContDiff

def a (q : Label) : ℂ := ⟨q.val 0,q.val 1⟩
def b (q : Label) : ℂ := ⟨q.val 2,-q.val 3⟩

theorem unit (q : Label) : Complex.normSq (a q) + Complex.normSq (b q) = 1 := by
  have hu := q.property
  simp [Fin.sum_univ_succ] at hu
  change q.val 0 ^ 2 + (q.val 1 ^ 2 + (q.val 2 ^ 2 + q.val 3 ^ 2)) = 1 at hu
  simp only [a,b,Complex.normSq_apply]
  convert hu using 1
  poly_close

theorem b_ne {q : Label} (h : a q = 0) : b q ≠ 0 := by
  intro hz
  simpa [h,hz] using unit q

theorem eq_of_pair {p q : Label} (ha : a p = a q) (hb : b p = b q) : p = q := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact congrArg Complex.re ha
  · exact congrArg Complex.im ha
  · exact congrArg Complex.re hb
  · exact neg_injective (congrArg Complex.im hb : -(p.val 3) = -(q.val 3))

def chart (q : Label) : Atlas.Chart :=
  if a q = 0 then (true,false) else (false,false)

def point (ρ : ℝ) (q : Label) : Atlas.X :=
  if a q = 0 then Atlas.pack (a q / b q) (ρ * b q)
  else Atlas.pack (b q / a q) (ρ * a q)

theorem chart_fiber (q : Label) : (chart q).2 = false := by
  unfold chart
  split <;> rfl

theorem point_nonzero {r : ℝ} (hr : 0 < r) (q : Label) : w (point r q) ≠ 0 := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold point
  split
  next h => rw [pack_w]; exact mul_ne_zero hr' (b_ne h)
  next h => rw [pack_w]; exact mul_ne_zero hr' h

def blowdown (c : Bool) (p : X) : ℂ × ℂ :=
  if c then (z p * w p, w p) else (w p, z p * w p)

theorem blowdown_change (c : Bool) (p : X) (h : z p ≠ 0) :
    blowdown (!c) (changeBase false p) = blowdown c p := by
  cases c <;> simp [blowdown, changeBase, pack_z, pack_w, h]

theorem blowdown_eq {c d : Bool} {p q : X}
    (h : SamePoint (c,false) p (d,false) q) :
    blowdown c p = blowdown d q := by
  by_cases he : c = d
  · subst d
    rw [samePoint_in_chart.mp h]
  obtain ⟨ho, hc⟩ := samePoint_iff_change.mp h
  have hd : d = !c := by cases c <;> cases d <;> simp_all
  have hq : changeBase false p = q := by
    simpa only [chartChange, acrossBase, acrossFiber, if_pos rfl, if_neg he] using hc
  rw [← hq, hd, blowdown_change c p (ho.1 he)]

theorem blowdown_point (r : ℝ) (q : Label) :
    blowdown (chart q).1 (point r q) = ((r:ℂ) * a q, (r:ℂ) * b q) := by
  by_cases h : a q = 0
  · simp [chart, point, h, blowdown, pack_z, pack_w]
  simp only [chart, point, if_neg h, blowdown, Bool.false_eq_true, pack_z, pack_w, if_false]
  rw [mul_left_comm, div_mul_cancel₀ _ h]

theorem blowdown_norm (r : ℝ) (q : Label) :
    Complex.normSq ((r:ℂ) * a q) + Complex.normSq ((r:ℂ) * b q) = r^2 := by
  rw [Complex.normSq_mul, Complex.normSq_mul, ← mul_add, unit q, mul_one,
    Complex.normSq_ofReal, sq]

theorem injective {r s : ℝ} {p q : Label} (hr : 0<r) (hs : 0<s)
    (h : Atlas.SamePoint (chart p) (point r p) (chart q) (point s q)) :
    r=s ∧ p=q := by
  have he : SamePoint ((chart p).1,false) (point r p) ((chart q).1,false) (point s q) := by
    have ch (l : Label) : ((chart l).1,false) = chart l := Prod.ext rfl (chart_fiber l).symm
    rw [ch p, ch q]
    exact h
  have hb := blowdown_eq he
  rw [blowdown_point, blowdown_point, Prod.mk.injEq] at hb
  have hrs : r=s := (sq_eq_sq₀ hr.le hs.le).mp (by
    rw [← blowdown_norm r p, ← blowdown_norm s q, hb.1, hb.2])
  subst s
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  exact ⟨rfl,eq_of_pair (mul_left_cancel₀ hr' hb.1) (mul_left_cancel₀ hr' hb.2)⟩

/-- Within either fixed base chart we can differentiate the corresponding
rational expression, even where the chosen representative switches charts. -/
theorem first {q : Label} (ha : a q ≠ 0) (r : ℝ) :
    SamePoint (chart q) (point r q) (false,false) (pack (b q/a q) (r*a q)) := by
  simp only [chart, point, if_neg ha]
  exact .refl _ _

theorem second {q : Label} (hb : b q ≠ 0) (r : ℝ) :
    SamePoint (chart q) (point r q) (true,false) (pack (a q/b q) (r*b q)) := by
  by_cases ha : a q = 0
  · simp only [chart, point, if_pos ha]
    exact .refl _ _
  let p := pack (b q/a q) (r*a q)
  have hz : z p ≠ 0 := by rw [show z p = b q/a q from pack_z _ _]; exact div_ne_zero hb ha
  have he : changeBase false p = pack (a q/b q) (r*b q) := by
    simp only [p, changeBase, pack_z, pack_w, Bool.false_eq_true, if_false, inv_div]
    rw [mul_left_comm, div_mul_cancel₀ _ ha]
  rw [← he]
  exact (first ha r).trans (.base false false p hz)

/-- A regular point admits a representative with finite fiber coordinate. -/
def affine (c : Chart) (p : X) : X := if c.2 then changeFiber p else p

theorem affine_rep (c : Chart) {p : X} (hw : w p ≠ 0) :
    SamePoint c p (c.1,false) (affine c p) := by
  rcases c with ⟨u,_|_⟩
  · exact .refl _ _
  · exact .fiber u true p hw

theorem affine_ne (c : Chart) {p : X} (hw : w p ≠ 0) : w (affine c p) ≠ 0 := by
  unfold affine
  split
  · exact fiber_preserves_fiber p hw
  · exact hw

def vector (c : Chart) (p : X) := blowdown c.1 (affine c p)

def square (v : ℂ × ℂ) : ℝ := Complex.normSq v.1 + Complex.normSq v.2

def radius (c : Chart) (p : X) : ℝ := Real.sqrt (square (vector c p))

theorem square_pos (c : Chart) {p : X} (hw : w p ≠ 0) : 0 < square (vector c p) := by
  have hp := Complex.normSq_pos.mpr (affine_ne c hw)
  unfold vector blowdown
  split
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) hp
  · exact add_pos_of_pos_of_nonneg hp (Complex.normSq_nonneg _)

theorem radius_pos (c : Chart) {p : X} (hw : w p ≠ 0) : 0 < radius c p :=
  Real.sqrt_pos.mpr (square_pos c hw)

def unspin (x y : ℂ) : X := ![x.re, x.im, y.re, -y.im]

def labelValue (c : Chart) (p : X) : X :=
  unspin ((vector c p).1 / radius c p) ((vector c p).2 / radius c p)

theorem labelValue_unit (c : Chart) {p : X} (hw : w p ≠ 0) :
    ∑ i, labelValue c p i ^ 2 = 1 := by
  have h (x y : ℂ) : ∑ i, unspin x y i ^ 2 = Complex.normSq x + Complex.normSq y := by
    simp [Fin.sum_univ_succ, unspin, Complex.normSq_apply]
    poly_close
  rw [labelValue, h, Complex.normSq_div, Complex.normSq_div, ← add_div,
    Complex.normSq_ofReal, ← sq, radius, Real.sq_sqrt (square_pos c hw).le]
  exact div_self (square_pos c hw).ne'

def label (c : Chart) (p : X) (hw : w p ≠ 0) : Label :=
  ⟨labelValue c p, labelValue_unit c hw⟩

theorem scaled_label (c : Chart) {p : X} (hw : w p ≠ 0) :
    (radius c p : ℂ) * a (label c p hw) = (vector c p).1 ∧
    (radius c p : ℂ) * b (label c p hw) = (vector c p).2 := by
  have h := Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne'
  have hb : b (label c p hw) = (vector c p).2 / radius c p := by
    apply Complex.ext <;> simp [b, label, labelValue, unspin]
  rw [hb]
  exact ⟨mul_div_cancel₀ _ h, mul_div_cancel₀ _ h⟩

theorem surjective (c : Chart) {p : X} (hw : w p ≠ 0) :
    SamePoint (chart (label c p hw)) (point (radius c p) (label c p hw)) c p := by
  apply SamePoint.trans _ (affine_rep c hw).symm
  have hr := Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne'
  have hn := affine_ne c hw
  obtain ⟨h1,h2⟩ := scaled_label c hw
  unfold vector blowdown at h1 h2
  cases h : c.1
  · rw [h] at h1 h2
    simp only [Bool.false_eq_true, if_false] at h1 h2
    have ha : a (label c p hw) ≠ 0 := fun hz => hn (by rw [← h1,hz,mul_zero])
    have he : b (label c p hw) / a (label c p hw) = z (affine c p) := by
      apply (div_eq_iff ha).mpr
      apply mul_left_cancel₀ hr
      rw [h2, mul_left_comm, h1]
    simpa only [he, h1, unpack] using first ha (radius c p)
  · rw [h] at h1 h2
    simp only [if_true] at h1 h2
    have hb : b (label c p hw) ≠ 0 := fun hz => hn (by rw [← h2,hz,mul_zero])
    have he : a (label c p hw) / b (label c p hw) = z (affine c p) := by
      apply (div_eq_iff hb).mpr
      apply mul_left_cancel₀ hr
      rw [h1, mul_left_comm, h2]
    simpa only [he, h2, unpack] using second hb (radius c p)

def time (c : Chart) (p : X) : ℝ := 2 * Real.arctan (radius c p)

theorem time_regular (c : Chart) {p : X} (hw : w p ≠ 0) : regular (time c p) := by
  unfold regular time
  constructor
  · exact mul_pos (by norm_num) (Real.arctan_pos.mpr (radius_pos c hw))
  · linarith [Real.arctan_lt_pi_div_two (radius c p)]

theorem tan_time (c : Chart) (p : X) : Real.tan (time c p / 2) = radius c p := by
  rw [time, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.tan_arctan]

theorem cover (c : Chart) {p : X} (hw : w p ≠ 0) :
    SamePoint (chart (label c p hw)) (point (Real.tan (time c p / 2)) (label c p hw)) c p := by
  rw [tan_time]
  exact surjective c hw

theorem recover {c : Chart} {p : X} {t : ℝ} {q : Label}
    (ht : regular t) (hw : w p ≠ 0)
    (h : SamePoint (chart q) (point (Real.tan (t / 2)) q) c p) :
    time c p = t ∧ label c p hw = q := by
  have hlo : 0 < t/2 := half_pos ht.1
  have hhi : t/2 < Real.pi/2 := by linarith [ht.2]
  have hr := Real.tan_pos_of_pos_of_lt_pi_div_two hlo hhi
  obtain ⟨hr',hq⟩ := injective (radius_pos c hw) hr ((surjective c hw).trans h.symm)
  refine ⟨?_, hq⟩
  rw [time, hr', Real.arctan_tan (by linarith [Real.pi_pos]) hhi]
  poly_close

/-- The squared radii extend to the axes in their respective fiber charts. -/
theorem radius_sq (c : Chart) (p : X) :
    radius c p ^ 2 = (1 + Complex.normSq (z (affine c p))) * Complex.normSq (w (affine c p)) := by
  rw [radius, Real.sq_sqrt (show 0 ≤ square (vector c p) from
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  unfold vector blowdown
  split <;> simp only [square, Complex.normSq_mul] <;> ring

theorem radius_sq_finite (u : Bool) (p : X) :
    (radius (u,false) p)^2 = (1 + Complex.normSq (z p)) * Complex.normSq (w p) :=
  radius_sq (u,false) p

theorem radius_inv_sq_recip (u : Bool) (p : X) :
    (radius (u,true) p)⁻¹ ^ 2 = Complex.normSq (w p) / (1 + Complex.normSq (z p)) := by
  rw [inv_pow, radius_sq]
  simp only [affine, if_true, changeFiber, pack_z, pack_w, Complex.normSq_inv, mul_inv_rev,
    inv_inv, div_eq_mul_inv]

theorem time_recip {c : Chart} {p : X} (hw : w p ≠ 0) :
    Real.pi - time c p = 2 * Real.arctan (radius c p)⁻¹ := by
  rw [Real.arctan_inv_of_pos (radius_pos c hw), time]
  ring

theorem affine_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (affine c) p := by
  rcases c with ⟨u,_|_⟩
  · exact contDiffAt_id
  · exact changeFiber_smooth hw

theorem vector_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (vector c) p := by
  have ha := affine_smooth c hw
  have hz := z_smooth.contDiffAt.comp p ha
  have hf := w_smooth.contDiffAt.comp p ha
  unfold vector blowdown
  by_cases he : c.1 = true
  · simp only [if_pos he]
    exact (hz.mul hf).prodMk hf
  · simp only [if_neg he]
    exact hf.prodMk (hz.mul hf)

theorem normSq_smooth : ContDiff ℝ ∞ Complex.normSq := by
  simp only [show ⇑Complex.normSq = fun x => x.re*x.re + x.im*x.im from
    funext Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem radius_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (radius c) p := by
  have hv := vector_smooth c hw
  have h : ContDiffAt ℝ ∞ (fun x => square (vector c x)) p :=
    (normSq_smooth.contDiffAt.comp p hv.fst).add (normSq_smooth.contDiffAt.comp p hv.snd)
  exact h.sqrt (square_pos c hw).ne'

theorem time_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (time c) p :=
  contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p (radius_smooth c hw))

theorem labelValue_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (labelValue c) p := by
  have hv := vector_smooth c hw
  have hr : ContDiffAt ℝ ∞ (fun x => (radius c x : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (radius_smooth c hw)
  have hr' := hr.inv (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne')
  unfold labelValue
  simp only [div_eq_mul_inv]
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p (hv.fst.mul hr')
  · exact Complex.imCLM.contDiff.contDiffAt.comp p (hv.fst.mul hr')
  · exact Complex.reCLM.contDiff.contDiffAt.comp p (hv.snd.mul hr')
  · exact (Complex.imCLM.contDiff.contDiffAt.comp p (hv.snd.mul hr')).neg

/-- Being off the two cores does not depend on the representative. -/
theorem regular_iff {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    w p ≠ 0 ↔ w q ≠ 0 := by
  induction h with
  | refl => rfl
  | base u v p hz => exact (base_preserves_fiber v p hz).symm
  | fiber u v p hw => exact iff_of_true hw (fiber_preserves_fiber p hw)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem vector_zero {c : Chart} {p : X} (hw : w p = 0) : vector c p = 0 := by
  unfold vector blowdown affine
  split <;> split <;> simp [hw, changeFiber, pack_w]

theorem vector_eq {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    vector c p = vector d q := by
  by_cases hw : w p ≠ 0
  · exact blowdown_eq ((affine_rep c hw).symm.trans
      (h.trans (affine_rep d ((regular_iff h).mp hw))))
  · rw [vector_zero (not_ne_iff.mp hw), vector_zero (not_ne_iff.mp (mt (regular_iff h).mpr hw))]

theorem radius_eq {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    radius c p = radius d q := by rw [radius, radius, vector_eq h]

theorem time_eq {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    time c p = time d q := by rw [time, time, radius_eq h]

theorem labelValue_eq {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    labelValue c p = labelValue d q := by rw [labelValue, labelValue, vector_eq h, radius_eq h]

theorem nonzero_of_samePoint {c : Chart} {p : X} {t : ℝ} {q : Label} (ht : regular t)
    (h : SamePoint (chart q) (point (Real.tan (t / 2)) q) c p) : w p ≠ 0 :=
  (regular_iff h).mp (point_nonzero
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1) (by linarith [ht.2])) q)

theorem coord_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (time c x, labelValue c x)) p :=
  (time_smooth c hw).prodMk (labelValue_smooth c hw)

/-- Ambient coordinates for the inverse parametrization. The label
component is an actual vector in ℝ⁴, so derivatives are ordinary Fréchet
derivatives. -/
def ambientCoords (c : Chart) (p : X) : ℝ × X := (time c p, labelValue c p)

def primary (u : Bool) (x : X) : ℂ := if u then ⟨x 2, -x 3⟩ else z x

theorem primary_smooth (u : Bool) : ContDiff ℝ ∞ (primary u) := by
  cases u
  · exact z_smooth
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_apply ℝ ℝ 2).prodMk (contDiff_apply ℝ ℝ 3).neg)

theorem scaled_primary (c : Chart) {p : X} (hw : w p ≠ 0) :
    (radius c p : ℂ) * primary c.1 (labelValue c p) = w (affine c p) ∧
    (radius c p : ℂ) * primary (!c.1) (labelValue c p) = z (affine c p) * w (affine c p) := by
  obtain ⟨h1,h2⟩ := scaled_label c hw
  unfold vector blowdown at h1 h2
  cases h : c.1
  · rw [h] at h1 h2
    exact ⟨h1,h2⟩
  · rw [h] at h1 h2
    exact ⟨h2,h1⟩

theorem primary_ne (c : Chart) {p : X} (hw : w p ≠ 0) :
    primary c.1 (labelValue c p) ≠ 0 := by
  intro hz
  apply affine_ne c hw
  rw [← (scaled_primary c hw).1, hz, mul_zero]

/-- Parametrization in a fixed chart, extended in the ambient label variables. -/
def parameter (c : Chart) (x : ℝ × X) : X :=
  let y := (Real.tan (x.1/2) : ℂ) * primary c.1 x.2
  pack (primary (!c.1) x.2 / primary c.1 x.2) (if c.2 then y⁻¹ else y)

theorem parameter_ambientCoords (c : Chart) {p : X} (hw : w p ≠ 0) :
    parameter c (ambientCoords c p) = p := by
  obtain ⟨h1,h2⟩ := scaled_primary c hw
  have he : primary (!c.1) (labelValue c p) / primary c.1 (labelValue c p) =
      z (affine c p) := by
    apply (div_eq_iff (primary_ne c hw)).mpr
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne')
    rw [h2,mul_left_comm,h1]
  simp only [parameter, ambientCoords, he, tan_time, h1]
  rcases c with ⟨u,_|_⟩
  · exact unpack p
  · exact fiber_twice p

private theorem assemble_smooth {f g : ℝ × X → ℂ} {x : ℝ × X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => pack (f y) (g y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hf
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hf
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hg
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hg

theorem parameter_smooth (c : Chart) {x : ℝ × X}
    (ht : regular x.1) (hn : primary c.1 x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (parameter c) x := by
  have hlo := half_pos ht.1
  have hhi : x.1/2 < Real.pi/2 := by linarith [ht.2]
  have hcos := Real.cos_pos_of_mem_Ioo (x := x.1/2) ⟨by linarith [Real.pi_pos], hhi⟩
  have h0 := Complex.ofReal_ne_zero.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two hlo hhi).ne'
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ × X => (Real.tan (y.1/2) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((Real.contDiffAt_tan.mpr hcos.ne').comp x (contDiffAt_fst.div_const 2))
  have hp := ((primary_smooth c.1).comp (contDiff_snd (E := ℝ))).contDiffAt (x := x)
  have hq := ((primary_smooth (!c.1)).comp (contDiff_snd (E := ℝ))).contDiffAt (x := x)
  unfold parameter
  simp only [div_eq_mul_inv]
  by_cases hv : c.2 = true
  · simp only [if_pos hv]
    exact assemble_smooth (hq.mul (hp.inv hn)) ((hr.mul hp).inv (mul_ne_zero h0 hn))
  · simp only [if_neg hv]
    exact assemble_smooth (hq.mul (hp.inv hn)) (hr.mul hp)

open Filter
open scoped Topology

theorem parameter_fderiv_leftInverse (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.LeftInverse (fderiv ℝ (parameter c) (ambientCoords c p))
      (fderiv ℝ (ambientCoords c) p) := by
  have hc : ContDiffAt ℝ ∞ (ambientCoords c) p := coord_smooth c hw
  have hp := parameter_smooth c (x := ambientCoords c p) (time_regular c hw) (primary_ne c hw)
  have he : parameter c ∘ ambientCoords c =ᶠ[𝓝 p] id :=
    (w_smooth.continuous.continuousAt.eventually_ne hw).mono
      fun _ h => parameter_ambientCoords c h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (hp.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    fderiv_id] at hd
  intro v
  exact congrArg (fun L : X →L[ℝ] X => L v) hd

theorem ambientCoords_fderiv_injective (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.Injective (fderiv ℝ (ambientCoords c) p) :=
  (parameter_fderiv_leftInverse c hw).injective

/-!
# Round spin cylinder on the odd bundle

On each regular orbit write a label as a unit complex pair (a,b). The two
finite fiber charts have base coordinates b/a and a/b. To differentiate
at a label, keep its chart fixed for nearby labels even if the rule that
selects a chart would switch to the other chart.
-/

open scoped ComplexConjugate
open Complex (I)
open Atlas (pack)

theorem a_spin (s : ℝ) (q : Label) :
    a (spin s q) = Real.cos s * a q + Real.sin s * (I * conj (b q)) := by
  apply Complex.ext <;> simp [a,b,spin,rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem b_spin (s : ℝ) (q : Label) :
    b (spin s q) = Real.cos s * b q + Real.sin s * (-I * conj (a q)) := by
  apply Complex.ext <;> simp [a,b,spin,rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem a_hasDerivAt (q : Label) :
    HasDerivAt (fun s => a (spin s q)) (I * conj (b q)) 0 := by
  simp_rw [a_spin]
  simpa using (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (a q)).fun_add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (I * conj (b q))))

theorem b_hasDerivAt (q : Label) :
    HasDerivAt (fun s => b (spin s q)) (-I * conj (a q)) 0 := by
  simp_rw [b_spin]
  simpa using (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (b q)).fun_add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (-I * conj (a q))))

theorem wronskian (q : Label) :
    I * conj (b q) * b q - a q * (-I * conj (a q)) = I := by
  calc
    _ = I * (a q * conj (a q) + b q * conj (b q)) := by ring
    _ = _ := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, unit,
        Complex.ofReal_one, mul_one]

theorem ratioA_hasDerivAt {q : Label} (ha : a q ≠ 0) :
    HasDerivAt (fun s => b (spin s q) / a (spin s q)) (-I / (a q)^2) 0 := by
  apply ((b_hasDerivAt q).fun_div (a_hasDerivAt q) (by simpa [spin_zero] using ha)).congr_deriv
  rw [spin_zero]
  congr 1
  linear_combination -(wronskian q)

theorem ratioB_hasDerivAt {q : Label} (hb : b q ≠ 0) :
    HasDerivAt (fun s => a (spin s q) / b (spin s q)) (I / (b q)^2) 0 := by
  apply ((a_hasDerivAt q).fun_div (b_hasDerivAt q) (by simpa [spin_zero] using hb)).congr_deriv
  rw [spin_zero, wronskian]

theorem pack_hasDerivAt {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => pack (f s) (g s)) (pack df dg) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg

theorem pack_independent {x y : ℂ} (z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i j : Fin 4, pack 0 x i * pack y z j ≠ pack 0 x j * pack y z i := by
  have h1 : ∃ i : Fin 4, pack 0 x i ≠ 0 := by
    by_cases hr : x.re = 0
    · exact ⟨3, fun hi => hx (Complex.ext hr hi)⟩
    · exact ⟨2, hr⟩
  have h2 : ∃ j : Fin 4, pack 0 x j = 0 ∧ pack y z j ≠ 0 := by
    by_cases hr : y.re = 0
    · exact ⟨1, rfl, fun hi => hy (Complex.ext hr hi)⟩
    · exact ⟨0, rfl, hr⟩
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj,hj'⟩ := h2
  refine ⟨i,j,?_⟩
  rw [hj,zero_mul]
  exact mul_ne_zero hi hj'

def ρ (t : ℝ) : ℝ := Real.tan (t/2)
def slope (t : ℝ) : ℝ := (1 + ρ t ^ 2) / 2

theorem half_mem {t : ℝ} (ht : regular t) :
    t/2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h0,hπ⟩ := ht
  constructor <;> linarith

theorem ρ_pos {t : ℝ} (ht : regular t) : 0 < ρ t :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1) (half_mem ht).2

theorem ρ_reflect (t : ℝ) : ρ (Real.pi - t) = (ρ t)⁻¹ := by
  rw [ρ,sub_div,Real.tan_pi_div_two_sub,ρ]

theorem slope_pos (t : ℝ) : 0 < slope t := by
  unfold slope
  positivity

theorem ρ_hasDerivAt {t : ℝ} (ht : regular t) : HasDerivAt ρ (slope t) t := by
  have hc := (Real.cos_pos_of_mem_Ioo (half_mem ht)).ne'
  apply ((Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id' t).div_const 2)).congr_deriv
  rw [← Real.inv_one_add_tan_sq hc, one_div, inv_inv, slope, ρ]
  ring

theorem ρ_smooth {t : ℝ} (ht : regular t) (n : ℕ) : ContDiffAt ℝ n ρ t :=
  (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (half_mem ht)).ne').comp t
    (contDiffAt_id.div_const 2)

def source (c : Bool) (q : Label) : ℂ := if c then b q else a q

def patch (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  if c then pack (a q / b q) (ρ t * b q)
  else pack (b q / a q) (ρ t * a q)

def radial (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  pack 0 (slope t * source c q)

def angular (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  if c then pack (I / (b q)^2) (ρ t * (-I * conj (a q)))
  else pack (-I / (a q)^2) (ρ t * (I * conj (b q)))

theorem radial_deriv (c : Bool) {t : ℝ} (ht : regular t) (q : Label) :
    HasDerivAt (fun s => patch c s q) (radial c t q) t := by
  cases c
  · exact pack_hasDerivAt (hasDerivAt_const t (b q / a q))
      ((ρ_hasDerivAt ht).ofReal_comp.mul_const (a q))
  · exact pack_hasDerivAt (hasDerivAt_const t (a q / b q))
      ((ρ_hasDerivAt ht).ofReal_comp.mul_const (b q))

theorem angular_deriv {c : Bool} (t : ℝ) {q : Label} (h : source c q ≠ 0) :
    HasDerivAt (fun s => patch c t (spin s q)) (angular c t q) 0 := by
  cases c
  · exact pack_hasDerivAt (ratioA_hasDerivAt (q := q) h)
      ((a_hasDerivAt q).const_mul (ρ t : ℂ))
  · exact pack_hasDerivAt (ratioB_hasDerivAt (q := q) h)
      ((b_hasDerivAt q).const_mul (ρ t : ℂ))

theorem source_ne (q : Label) : source (chart q).1 q ≠ 0 := by
  by_cases ha : a q = 0
  · simpa only [chart,ha,if_pos,source,if_true] using b_ne ha
  · simp [chart,ha,source]

theorem patch_eq (t : ℝ) (q : Label) : patch (chart q).1 t q = point (ρ t) q := by
  unfold chart point
  split <;> rfl

theorem frame_independent {c : Bool} (t : ℝ) {q : Label} (h : source c q ≠ 0) :
    ∃ i j : Fin 4, radial c t q i * angular c t q j ≠ radial c t q j * angular c t q i := by
  have ht := mul_ne_zero (Complex.ofReal_ne_zero.mpr (slope_pos t).ne') h
  cases c
  · exact pack_independent _ ht (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (pow_ne_zero 2 (show a q ≠ 0 from h)))
  · exact pack_independent _ ht (div_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (show b q ≠ 0 from h)))

def cylinder : Cylinder where
  φ := spin
  chart := fun _ q => chart q
  point := fun t q => point (ρ t) q
  T := fun t q => radial (chart q).1 t q
  X := fun t q => angular (chart q).1 t q
  clairaut := roundClairaut
  start := spin_zero
  flow := spin_add
  conserved := spin_conserved
  continuousFlow := spin_continuous
  smoothFlow := ⟨fun p => rotate p.1 p.2, rotate_smooth, fun _ _ => rfl⟩
  independent := fun t q _ => frame_independent t (source_ne q)

theorem T_deriv {t : ℝ} (ht : regular t) (q : Label) :
    HasDerivAt (fun s => cylinder.point s q) (cylinder.T t q) t := by
  simpa only [patch_eq] using radial_deriv (chart q).1 ht q

theorem X_deriv (t : ℝ) (q : Label) :
    HasDerivAt (fun s => patch (chart q).1 t (spin s q)) (cylinder.X t q) 0 :=
  angular_deriv t (source_ne q)

end Twisted.Hopf

/-!
# Positivity of the interpolated background

On the regular cylinder both pulled-back orbit forms, augmented by the
radial square, are positive definite. The convex combination therefore
remains positive even where the mixing function is identically zero or
one. The overlap derivative transports this to every chart representative.
Only the two core sections require a separate positivity calculation.
-/

namespace Twisted.Background
open Atlas

/-- The coordinates of any nonzero vector in either coframe cannot all vanish. -/
def Components.separated (v : Components) : Prop :=
  (v.dt ≠ 0 ∨ v.α ≠ 0 ∨ v.βL ≠ 0 ∨ v.γL ≠ 0) ∧
  (v.dt ≠ 0 ∨ v.α ≠ 0 ∨ v.βR ≠ 0 ∨ v.γR ≠ 0)

end Twisted.Background

/-!
# Extending the second variation over the two cores

The angular and time corrections have interior support. Only the square
of distance to the nearest core needs to be smooth at a core.
-/
namespace Twisted.OrbitCoordinates
open Atlas Filter
open scoped Topology
variable {b : Cylinder} (r : OrbitCoordinates b)

def depth (c : Chart) (p : X) : ℝ :=
  min (r.radialTime c p) (Real.pi - r.radialTime c p)

def RegularCharts : Prop :=
  ∀ c p, r.read c p ≠ none → ∃ a : X → OrbitPoint,
    (∀ᶠ y in 𝓝 p, r.read c y = some (a y)) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (fun y => (a y).t) p ∧
      ContDiffAt ℝ n (fun y => (a y).q.val) p ∧
      ContDiffAt ℝ n (fun y => (a y).T) p ∧
      ContDiffAt ℝ n (fun y => (a y).X) p

def CoreCharts : Prop :=
  ∀ c p, r.read c p = none → ∀ n : ℕ, ContDiffAt ℝ n (fun y => (r.depth c y)^2) p

end Twisted.OrbitCoordinates

/-!
# Local smoothness of the regular inverse cylinder coordinates

Show that the canonical readout agrees with explicit functions on each
finite chart, including the two tangent vectors. The reciprocal charts
then follow by differentiating the fiber inversion.
-/

namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff ComplexConjugate
open Complex (I)

theorem source_spin_ne {c : Bool} {q : Label} (h : source c q ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), source c (spin s q) ≠ 0 := by
  have hc : ContinuousAt (fun s => source c (spin s q)) 0 := by
    cases c
    · exact (a_hasDerivAt q).continuousAt
    · exact (b_hasDerivAt q).continuousAt
  exact hc.eventually_ne (by simpa only [spin_zero] using h)

theorem patch_rep {c : Bool} {q : Label} (h : source c q ≠ 0) (t : ℝ) :
    SamePoint (chart q) (point (ρ t) q) (c,false) (patch c t q) := by
  cases c
  · exact first (q := q) h (ρ t)
  · exact second (q := q) h (ρ t)

/-!
# Differential of the inverse cylinder and the round coframes

The two displayed coframes are the reference case of Section 3 with
zero angle changes and right translation through π/4. All coordinate
and derivative statements here are on the regular cylinder.
-/

open scoped Topology ContDiff

theorem ambient_recover {c : Chart} {p : X} {q : Label} {t : ℝ} (ht : regular t)
    (h : SamePoint (chart q) (point (ρ t) q) c p) :
    ambientCoords c p = (t,q.val) := by
  obtain ⟨he,hq⟩ := recover ht (nonzero_of_samePoint ht h) h
  exact Prod.ext he (congrArg Subtype.val hq)

theorem ambient_change {c d : Chart} {p : X} (hw : w p ≠ 0) (h : overlap c d p)
    (v : X) :
    fderiv ℝ (ambientCoords d) (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
      fderiv ℝ (ambientCoords c) p v := by
  have he : ambientCoords d ∘ chartChange c d =ᶠ[𝓝 p] ambientCoords c := by
    filter_upwards [(overlap_isOpen c d).eventually_mem h] with y hy
    have hh : overlap c d y := hy
    exact Prod.ext (time_eq hh.samePoint).symm (labelValue_eq hh.samePoint).symm
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hf : ContDiffAt ℝ ∞ (ambientCoords d) (chartChange c d p) :=
    coord_smooth d ((regular_iff h.samePoint).mp hw)
  rw [fderiv_comp p (hf.differentiableAt (by simp)) (chartChange_differentiable h)] at hd
  exact congrArg (fun L : X →L[ℝ] ℝ × X => L v) hd

theorem ambient_T {t : ℝ} (ht : regular t) (q : Label) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) (cylinder.T t q) = (1,0) := by
  have hf : ContDiffAt ℝ ∞ (ambientCoords (chart q)) (point (ρ t) q) :=
    coord_smooth _ (point_nonzero (ρ_pos ht) q)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (T_deriv ht q)
  have he : (fun s => (s,q.val)) =ᶠ[𝓝 t]
      ambientCoords (chart q) ∘ (fun s => cylinder.point s q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (ambient_recover (q := q) (t := s) hs (SamePoint.refl _ _)).symm
  exact (hd.congr_of_eventuallyEq he).unique
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))

theorem ambient_X {t : ℝ} (ht : regular t) (q : Label) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) (cylinder.X t q) =
      (0,generator q.val) := by
  have hf : ContDiffAt ℝ ∞ (ambientCoords (chart q)) (patch (chart q).1 t (spin 0 q)) := by
    rw [spin_zero,patch_eq]
    exact coord_smooth _ (point_nonzero (ρ_pos ht) q)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (X_deriv t q)
  have he : (fun s => (t,(spin s q).val)) =ᶠ[𝓝 0]
      ambientCoords (chart q) ∘ (fun s => patch (chart q).1 t (spin s q)) := by
    filter_upwards [source_spin_ne (source_ne q)] with s hs
    have hc : chart q = ((chart q).1,false) := Prod.ext rfl (chart_fiber q)
    have h := patch_rep hs t
    rw [← hc] at h
    exact (ambient_recover ht h).symm
  have hx := (hasDerivAt_const 0 t).prodMk (spin_hasDerivAt q 0)
  simpa only [spin_zero,patch_eq] using (hd.congr_of_eventuallyEq he).unique hx

def σ₀ (q v : X) : ℝ := q 0*v 0 + q 1*v 1 + q 2*v 2 + q 3*v 3
def σ₁ (q v : X) : ℝ := -q 1*v 0 + q 0*v 1 + q 3*v 2 - q 2*v 3
def σ₂ (q v : X) : ℝ := -q 2*v 0 - q 3*v 1 + q 0*v 2 + q 1*v 3
def σ₃ (q v : X) : ℝ := -q 3*v 0 + q 2*v 1 - q 1*v 2 + q 0*v 3

theorem σ₀_unit (q : Label) : σ₀ q.val q.val = 1 := by
  have hu := q.property
  simp [Fin.sum_univ_succ] at hu
  change q.val 0 ^ 2 + (q.val 1 ^ 2 + (q.val 2 ^ 2 + q.val 3 ^ 2)) = 1 at hu
  unfold σ₀
  convert hu using 1
  poly_close

theorem σ₁_rotate (q v : X) :
    σ₁ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = σ₂ q v := by
  simp only [σ₁, σ₂, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₂]; poly_close)) (σ₂ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem σ₂_rotate (q v : X) :
    σ₂ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = -σ₁ q v := by
  simp only [σ₁, σ₂, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₁]; poly_close)) -(σ₁ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem σ₃_rotate (q v : X) :
    σ₃ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = σ₃ q v := by
  simp only [σ₃, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₃]; poly_close)) (σ₃ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- Both endpoint coframes in the common round spin label. -/
def coframe (q : X) (v : ℝ × X) : Background.Components :=
  ⟨v.1, σ₃ q v.2, σ₂ q v.2, -σ₁ q v.2, -σ₁ q v.2, -σ₂ q v.2⟩

theorem coframe_flat (q : Label) (u v : ℝ) :
    coframe q.val (u, v • generator q.val) = ⟨u,v,0,0,0,0⟩ := by
  have he : σ₃ q.val (v • generator q.val) = v := by
    calc
      _ = v * σ₀ q.val q.val := by simp [σ₀,σ₃]; poly_close
      _ = v := by rw [σ₀_unit,mul_one]
  have hi : σ₁ q.val (v • generator q.val) = 0 := by simp [σ₁]; poly_close
  have hj : σ₂ q.val (v • generator q.val) = 0 := by simp [σ₂]; poly_close
  simp only [coframe,he,hi,hj,neg_zero]

def component (t : ℝ) (q : Label) (v : X) : Background.Components :=
  coframe q.val (fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) v)

theorem flatPair (t : ℝ) (q : Label) (u v : ℝ) (ht : regular t) :
    component t q (u • cylinder.T t q + v • cylinder.X t q) = ⟨u,v,0,0,0,0⟩ := by
  rw [component, map_add, map_smul, map_smul, ambient_T ht, ambient_X ht]
  simpa using coframe_flat q u v

theorem σ₀_tangent {f : ℝ → X} {v : X} (hf : HasDerivAt f v 0)
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), σ₀ (f s) (f s) = 1) : σ₀ (f 0) v = 0 := by
  have h := hasDerivAt_pi.mp hf
  have h₀ := (h 0).fun_mul (h 0)
  have h₁ := (h 1).fun_mul (h 1)
  have h₂ := (h 2).fun_mul (h 2)
  have h₃ := (h 3).fun_mul (h 3)
  have hd := ((h₀.fun_add h₁).fun_add h₂).fun_add h₃
  have he := (hd.congr_of_eventuallyEq (f₁ := fun _ => 1) (EventuallyEq.symm hu)).unique
    (hasDerivAt_const 0 1)
  unfold σ₀
  linarith only [he]

theorem ambient_tangent {c : Chart} {p : X} (hw : w p ≠ 0) (v : X) :
    σ₀ (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = 0 := by
  let γ : ℝ → X := fun s => p + s • v
  have hg : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc : ContDiffAt ℝ ∞ (ambientCoords c) (γ 0) := coord_smooth _ hn
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 hd
  have ht : σ₀ (labelValue c (γ 0)) (fderiv ℝ (ambientCoords c) (γ 0) v).2 = 0 := by
    apply σ₀_tangent (f := fun s => labelValue c (γ s)) hs
    filter_upwards [hg.continuousAt.eventually
      (w_smooth.continuous.continuousAt.eventually_ne hn)] with s h
    exact σ₀_unit (label c (γ s) h)
  rw [h0] at ht
  exact ht

theorem σ_norm (q v : X) :
    σ₀ q v ^ 2 + σ₁ q v ^ 2 + σ₂ q v ^ 2 + σ₃ q v ^ 2 = σ₀ q q * σ₀ v v := by
  unfold σ₀ σ₁ σ₂ σ₃
  poly_close

theorem σ_separate (q : Label) (v : X) (h0 : σ₀ q.val v = 0)
    (h1 : σ₁ q.val v = 0) (h2 : σ₂ q.val v = 0) (h3 : σ₃ q.val v = 0) : v = 0 := by
  have h := σ_norm q.val v
  rw [h0,h1,h2,h3,σ₀_unit] at h
  simp only [σ₀, ← sq] at h
  funext i
  change v i = 0
  fin_cases i <;> (first | change v 0 = 0 | change v 1 = 0 | change v 2 = 0 | change v 3 = 0) <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
    sq_nonneg (v 2), sq_nonneg (v 3)]

theorem coframe_separated (q : Label) (w : ℝ × X) (hv : w ≠ 0)
    (hn : σ₀ q.val w.2 = 0) : (coframe q.val w).separated := by
  have h : w.1 ≠ 0 ∨ σ₃ q.val w.2 ≠ 0 ∨ σ₁ q.val w.2 ≠ 0 ∨ σ₂ q.val w.2 ≠ 0 := by
    by_contra! he
    exact hv (Prod.ext he.1 (σ_separate q w.2 hn he.2.2.1 he.2.2.2 he.2.1))
  simp only [Background.Components.separated,coframe,neg_ne_zero]
  tauto

theorem rotate_deriv {f : ℝ → X} {v : X} {s : ℝ} (hf : HasDerivAt f v s) (θ : ℝ) :
    HasDerivAt (fun r => rotate θ (f r)) (rotate θ v) s := by
  have hg : HasDerivAt (fun r => generator (f r)) (generator v) s := by
    have h := hasDerivAt_pi.mp hf
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (h 3).neg
    · exact h 2
    · exact (h 1).neg
    · exact h 0
  exact (hf.const_smul (Real.cos θ)).fun_add (hg.const_smul (Real.sin θ))

/-- Components in an arbitrary chart, with label and velocity both
obtained from the inverse Hopf coordinates. -/
def chartComponent (c : Chart) (p v : X) : Background.Components :=
  coframe (labelValue c p) (fderiv ℝ (ambientCoords c) p v)

theorem chartComponent_change {c d : Chart} {p : X} (hw : w p ≠ 0) (h : overlap c d p)
    (v : X) :
    chartComponent d (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
    chartComponent c p v := by
  rw [chartComponent, ambient_change hw h, ← labelValue_eq h.samePoint, chartComponent]

theorem chartComponent_selected {t : ℝ} (ht : regular t) (q : Label) (v : X) :
    chartComponent (chart q) (point (ρ t) q) v = component t q v := by
  have hq : labelValue (chart q) (point (ρ t) q) = q.val :=
    congrArg Prod.snd (ambient_recover (q := q) ht (SamePoint.refl _ _))
  rw [chartComponent,hq,component]

theorem chartComponent_separated {c : Chart} {p : X} (hw : w p ≠ 0)
    {v : X} (hv : v ≠ 0) : (chartComponent c p v).separated := by
  have hi := ambientCoords_fderiv_injective c hw
  exact coframe_separated (label c p hw) _
    (fun h => hv (hi (h.trans (map_zero _).symm))) (ambient_tangent hw v)

/-!
# Squared depth through the zero section

Writing arctan r as r times a smooth function of r² removes the
apparent square-root singularity in the squared distance to the core.
A bump near -1 extends the integral kernel smoothly to all real inputs.
-/

open Filter Topology

private def poleBump : ContDiffBump (-1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private def extendedInv (u : ℝ) : ℝ :=
  (1+u) / ((1+u)^2 + poleBump u)

private theorem extendedInv_smooth (n : ℕ) : ContDiff ℝ n extendedInv := by
  have h : ContDiff ℝ n (fun u : ℝ => 1+u) := contDiff_const.add contDiff_id
  have hb : ContDiff ℝ n (fun u => poleBump u) :=
    contDiff_infty.mp (poleBump.contDiff (n := ⊤)) n
  apply h.div ((h.pow 2).add hb)
  intro u
  by_cases hz : 1+u = 0
  · have he : u = -1 := by linarith
    have hone : poleBump (-1) = 1 := by
      apply poleBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_self]
      exact poleBump.rIn_pos.le
    simp [he,hone]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) poleBump.nonneg).ne'

private theorem extendedInv_eq {u : ℝ} (hu : 0 ≤ u) : extendedInv u = (1+u)⁻¹ := by
  have hz : poleBump u = 0 := by
    apply poleBump.zero_of_le_dist
    rw [Real.dist_eq]
    change (1:ℝ)/2 ≤ _
    exact le_trans (by linarith only [hu]) (le_abs_self _)
  unfold extendedInv
  rw [hz, add_zero]
  have hp : 0 < 1+u := by positivity
  field_simp

/-- Smooth extension of arctan(√u)/√u to u=0 and negative inputs. -/
def atanFactor (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, extendedInv (u*t^2)

theorem atanFactor_zero : atanFactor 0 = 1 := by simp [atanFactor, extendedInv_eq le_rfl]

theorem atanFactor_smooth (n : ℕ) : ContDiff ℝ n atanFactor := by
  apply smooth_label_integral 0 1 n
    (F := fun p : ℝ × ℝ => extendedInv (p.2*p.1^2))
  intro k
  exact (extendedInv_smooth k).comp (contDiff_snd.mul (contDiff_fst.pow 2))

theorem arctan_factor (r : ℝ) : Real.arctan r = r * atanFactor (r^2) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun x : ℝ => (1+x^2)⁻¹) r
  rw [mul_zero, mul_one, integral_inv_one_add_sq, Real.arctan_zero, sub_zero,
    smul_eq_mul] at h
  rw [← h]
  apply congrArg (fun y : ℝ => r*y)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_pow, extendedInv_eq (mul_nonneg (sq_nonneg r) (sq_nonneg t))]

theorem atanSquare_eq {u : ℝ} (hu : 0 ≤ u) :
    (2 * Real.arctan (Real.sqrt u))^2 = 4*u*(atanFactor u)^2 := by
  rw [arctan_factor, Real.sq_sqrt hu, mul_pow, mul_pow, Real.sq_sqrt hu]
  ring

theorem contDiffAt_atanSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ n f p)
    (h : ∀ᶠ x in 𝓝 p, 0 ≤ f x) :
    ContDiffAt ℝ n (fun x => (2 * Real.arctan (Real.sqrt (f x)))^2) p := by
  have hg : ContDiffAt ℝ n (fun x => 4*f x*(atanFactor (f x))^2) p :=
    (contDiffAt_const.mul hf).mul (((atanFactor_smooth n).contDiffAt.comp p hf).pow 2)
  exact hg.congr_of_eventuallyEq (h.mono fun _ hx => atanSquare_eq hx)

end Twisted.Hopf

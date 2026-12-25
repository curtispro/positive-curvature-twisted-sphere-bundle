import Twisted.LiftComponents

/-!
# Coordinates of the regular Hopf cylinder

Write q as a unit pair of complex numbers (a,b), using the orientation in
which right multiplication by i rotates both entries in the same direction.
On the finite fiber charts the map to ℂ² forgets the projective direction.
Away from the zero section it recovers this direction and the spin label.
-/
noncomputable section
set_option autoImplicit false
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
  ring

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
    ring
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
  ring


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
    labelValue c p = labelValue d q := by
  rw [labelValue, labelValue, vector_eq h, radius_eq h]

theorem regular_iff_time (c : Chart) (p : X) :
    w p ≠ 0 ↔ regular (time c p) := by
  refine ⟨time_regular c, fun ht hw => ?_⟩
  have ht' := ht.1
  simp [time, radius, vector_zero hw, square] at ht'

theorem nonzero_of_samePoint {c : Chart} {p : X} {t : ℝ} {q : Label} (ht : regular t)
    (h : SamePoint (chart q) (point (Real.tan (t / 2)) q) c p) : w p ≠ 0 :=
  (regular_iff h).mp (point_nonzero
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1) (by linarith [ht.2])) q)

/-- The two omitted sections are precisely the points with zero fiber coordinate.
Every other representative determines a unique time and label. -/
theorem cylinder_iff (c : Chart) (p : X) :
    (∃! u : ℝ × Label, regular u.1 ∧
      SamePoint (chart u.2) (point (Real.tan (u.1 / 2)) u.2) c p) ↔ w p ≠ 0 := by
  constructor
  · rintro ⟨u, ⟨ht,he⟩, _⟩
    exact nonzero_of_samePoint ht he
  · intro hw
    refine ⟨(time c p, label c p hw), ⟨time_regular c hw, cover c hw⟩, ?_⟩
    rintro u ⟨ht,he⟩
    obtain ⟨ht', hq⟩ := recover ht hw he
    exact Prod.ext ht'.symm hq.symm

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

end Twisted.Hopf
end

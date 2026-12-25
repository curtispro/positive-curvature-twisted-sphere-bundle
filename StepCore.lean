import StepFieldSmooth
import StepRelabelRegular
import StepTensor

/-! Cartesian extension of the trace-free term at the two poles.

In either affine base patch, set the finite fiber coordinate to one to
obtain a smooth section. The spin phase relates the usual punctured chart
to this section. Its argument need not be chosen continuously. Only its
real and imaginary parts enter the differential calculation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.End8.Core
open Atlas Hopf Pole Filter
open scoped ContDiff Topology ComplexConjugate

def base (p : X) : X := pack (z p) 1

theorem base_smooth : ContDiff ℝ ∞ base := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [base, pack, z] <;> fun_prop

private theorem base_nonzero (p : X) : w (base p) ≠ 0 := by simp [base, pack_w]

def sectionLabel (c : Chart) (p : X) : Label :=
  label (c.1,false) (base p) (base_nonzero p)

def sectionValue (c : Chart) (p : X) := (sectionLabel c p).val

def D (c : Chart) (p : X) : ℝ := radius (c.1,false) (base p)

theorem section_smooth (c : Chart) : ContDiff ℝ ∞ (sectionValue c) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (labelValue_smooth (c.1,false) (base_nonzero p)).comp (f := base) p base_smooth.contDiffAt

theorem D_smooth (c : Chart) : ContDiff ℝ ∞ (D c) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (radius_smooth (c.1,false) (base_nonzero p)).comp (f := base) p base_smooth.contDiffAt

theorem D_pos (c : Chart) (p : X) : 0 < D c p :=
  radius_pos _ (base_nonzero p)

theorem D_sq (c : Chart) (p : X) : (D c p)^2 = 1 + Complex.normSq (z p) := by
  rw [D, radius_sq_finite, base, pack_z, pack_w]
  simp

private theorem affine_z (c : Chart) (p : X) : z (affine c p) = z p := by
  cases c with | mk i j => cases j <;> simp [affine, changeFiber, pack_z]

def phase (c : Chart) (p : X) : ℂ := (D c p : ℂ) * w (affine c p) / radius c p

theorem phase_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (phase c) p := by
  have hd := Complex.ofRealCLM.contDiff.comp (D_smooth c)
  have ha := w_smooth.contDiffAt.comp p (affine_smooth c hw)
  have hr : ContDiffAt ℝ ∞ (fun y => (radius c y : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (radius_smooth c hw)
  unfold phase
  simp only [div_eq_mul_inv]
  exact (hd.contDiffAt.mul ha).mul (hr.inv (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne'))

theorem phase_norm (c : Chart) {p : X} (hw : w p ≠ 0) : ‖phase c p‖ = 1 := by
  have hr := radius_pos c hw
  have hs : ‖phase c p‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, phase, Complex.normSq_div, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq,
      div_eq_iff (sq_pos_of_pos hr).ne', D_sq, radius_sq, affine_z, one_mul]
  nlinarith only [hs,norm_nonneg (phase c p)]

def angle (c : Chart) (p : X) := (phase c p).arg

theorem angle_cos (c : Chart) {p : X} (hw : w p ≠ 0) :
    Real.cos (angle c p) = (phase c p).re := by
  have hn : phase c p ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm c hw]; norm_num)
  rw [angle, Complex.cos_arg hn, phase_norm c hw, div_one]

theorem angle_sin (c : Chart) {p : X} (hw : w p ≠ 0) :
    Real.sin (angle c p) = (phase c p).im := by
  rw [angle, Complex.sin_arg, phase_norm c hw, div_one]

private theorem unspin_mul (a b t : ℂ) :
    unspin (t*a) (t*b) = t.re • unspin a b + t.im • generatorI (unspin a b) := by
  funext i
  fin_cases i <;> simp [unspin, Complex.mul_re, Complex.mul_im] <;> ring

private theorem phase_product (c : Chart) (p : X) :
    let y := vector (c.1,false) (base p)
    phase c p * (y.1 / D c p) = (vector c p).1 / radius c p ∧
    phase c p * (y.2 / D c p) = (vector c p).2 / radius c p := by
  have hd : (D c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D_pos c p).ne'
  have he (x : ℂ) :
      phase c p * (x / D c p) = (w (affine c p)*x) / radius c p := by
    unfold phase
    rw [div_mul_div_comm, mul_right_comm _ (w (affine c p)) x]
    field_simp
  dsimp only
  rw [he, he]
  have ha (a : Bool) (x : X) : affine (a,false) x = x := rfl
  simp only [vector, blowdown, ha, affine_z, base, pack_z, pack_w]
  cases c.1 <;> simp [mul_comm]

theorem label_split (c : Chart) (p : X) :
    labelValue c p = (phase c p).re • sectionValue c p +
      (phase c p).im • generatorI (sectionValue c p) := by
  have he := phase_product c p
  change unspin _ _ = _
  rw [← he.1, ← he.2, unspin_mul]
  rfl

theorem label_spin (c : Chart) {p : X} (hw : w p ≠ 0) :
    label c p hw = spinI (angle c p) (sectionLabel c p) := by
  apply Subtype.ext
  change labelValue c p = rotateI (angle c p) (sectionValue c p)
  rw [label_split, rotateI, angle_cos c hw, angle_sin c hw]

/-- Normal coordinate, with the reversed phase of a reciprocal fiber patch. -/
def fiber (c : Chart) (p : X) : ℂ :=
  if c.2 then conj (w p) / D c p else (D c p : ℂ) * w p

theorem fiber_smooth (c : Chart) : ContDiff ℝ ∞ (fiber c) := by
  have hd := Complex.ofRealCLM.contDiff.comp (D_smooth c)
  unfold fiber
  by_cases h : c.2 = true
  · simp only [if_pos h, div_eq_mul_inv]
    exact (Complex.conjCLE.contDiff.comp w_smooth).mul
      (hd.inv fun p => Complex.ofReal_ne_zero.mpr (D_pos c p).ne')
  · simp only [if_neg h]
    exact hd.mul w_smooth

theorem fiber_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    (Real.sqrt (fiberSquare c p) : ℂ) * phase c p = fiber c p := by
  have hr := radius_pos c hw
  have hd : (D c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D_pos c p).ne'
  have hw' : (Complex.normSq (w p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw).ne'
  rcases c with ⟨b,_|_⟩
  · have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [fiberSquare, Bool.false_eq_true, if_false, ← radius_sq_finite b p,
      Real.sqrt_sq hr.le, phase, fiber]
    have ha : affine (b,false) p = p := rfl
    rw [ha]
    field_simp
  · let r := radius (b,true) p
    have he : ((r : ℂ)⁻¹)^2 = (Complex.normSq (w p) : ℂ) / (D (b,true) p : ℂ)^2 := by
      have hh : (r⁻¹)^2 = Complex.normSq (w p) / (D (b,true) p)^2 := by
        rw [D_sq, radius_inv_sq_recip]
      exact_mod_cast hh
    simp only [fiberSquare, if_true, ← radius_inv_sq_recip b p,
      Real.sqrt_sq (inv_nonneg.mpr hr.le), phase, fiber, Complex.ofReal_inv,
      affine, changeFiber, pack_w]
    calc
      _ = (r : ℂ)⁻¹ ^ 2 * (D (b,true) p : ℂ) * (w p)⁻¹ := by unfold r; ring
      _ = _ := by
        rw [he, Complex.inv_def (w p), Complex.ofReal_inv]
        field_simp

def normal (c : Chart) (p : X) : Pair :=
  (2 * atanFactor (fiberSquare c p)) • ![(fiber c p).re, -(fiber c p).im]

theorem normal_smooth (c : Chart) : ContDiff ℝ ∞ (normal c) := by
  have hf : ContDiff ℝ ∞ (fun p => (![(fiber c p).re, -(fiber c p).im] : Pair)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (fiber_smooth c)
    · exact (Complex.imCLM.contDiff.comp (fiber_smooth c)).neg
  exact (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp
    (fiberSquare_smooth c))).smul hf

theorem normal_zero (c : Chart) {p : X} (hw : w p = 0) : normal c p = 0 := by
  funext i
  fin_cases i <;> simp [normal, fiber, hw]

theorem normal_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    normal c p = chartDepth c p • Pole.rotate (angle c p) axis := by
  funext i
  fin_cases i <;> simp [normal, ← fiber_eq c hw, chartDepth, arctan_factor,
    Real.sq_sqrt (fiberSquare_nonneg c p), Pole.rotate, axis, angle_cos c hw, angle_sin c hw]
    <;> ring

/-- The tangent coordinates seen by the base tensor. -/
def tangent (q v : X) : Pair := ![σ₃ q v, σ₂ q v]

def horizontal (c : Chart) (p v : X) : Pair :=
  tangent (sectionValue c p) (fderiv ℝ (sectionValue c) p v)

def angular (c : Chart) (p v : X) : Pair :=
  ![(chartComponent c p v).α, (chartComponent c p v).βL]

theorem horizontal_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun p => horizontal c p v) := by
  have hs := section_smooth c
  have hd := (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  have h₁ (i : I4) := (contDiff_apply ℝ ℝ i).comp hs
  have h₂ (i : I4) := (contDiff_apply ℝ ℝ i).comp hd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (((((h₁ 3).neg.mul (h₂ 0)).add ((h₁ 2).mul (h₂ 1))).sub
      ((h₁ 1).mul (h₂ 2))).add ((h₁ 0).mul (h₂ 3)))
  · exact (((((h₁ 2).neg.mul (h₂ 0)).sub ((h₁ 3).mul (h₂ 1))).add
      ((h₁ 0).mul (h₂ 2))).add ((h₁ 1).mul (h₂ 3)))

/-- Derivatives of the real and imaginary parts of the phase drop out:
the two horizontal forms annihilate both the radial and spin-I directions. -/
private theorem tangent_rotate (u : ℝ) (q v : X) (a b : ℝ) :
    tangent (rotateI u q) ((Real.cos u • v + a • q) +
      (Real.sin u • generatorI v + b • generatorI q)) =
    Pole.rotate (-(2*u)) (tangent q v) := by
  funext i
  fin_cases i <;> simp [tangent, Pole.rotate, σ₂, σ₃, rotateI, Real.cos_two_mul',
    Real.sin_two_mul] <;> ring

private theorem generator_deriv {s : ℝ → X} {v : X} (h : HasDerivAt s v 0) :
    HasDerivAt (fun t => generatorI (s t)) (generatorI v) 0 := by
  have hv := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hv 1).neg
  · exact hv 0
  · exact hv 3
  · exact (hv 2).neg

private theorem label_derivative (c : Chart) {p : X} (hw : w p ≠ 0) (v : X) :
    let q := sectionValue c p
    let d := fderiv ℝ (sectionValue c) p v
    let z := fderiv ℝ (phase c) p v
    (fderiv ℝ (ambientCoords c) p v).2 =
      ((phase c p).re • d + z.re • q) +
      ((phase c p).im • generatorI d + z.im • generatorI q) := by
  let γ : ℝ → X := fun t => p + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hs := ((section_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt
    0 hγ
  have hd := ((phase_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hA := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hl := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 hA
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (hre.smul hs).add (him.smul (generator_deriv hs))
  have he : HasDerivAt (fun t => labelValue c (γ t))
      ((((phase c (γ 0)).re • fderiv ℝ (sectionValue c) (γ 0) v) +
        ((fderiv ℝ (phase c) (γ 0) v).re • sectionValue c (γ 0))) +
       (((phase c (γ 0)).im • generatorI (fderiv ℝ (sectionValue c) (γ 0) v)) +
        ((fderiv ℝ (phase c) (γ 0) v).im • generatorI (sectionValue c (γ 0))))) 0 := by
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t => label_split c (γ t))
  rw [h0] at hl he
  exact hl.unique he

theorem rotate_angular (c : Chart) {p : X} (hw : w p ≠ 0) (v : X) :
    Pole.rotate (2 * angle c p) (angular c p v) = horizontal c p v := by
  have he : angular c p v = Pole.rotate (-(2*angle c p)) (horizontal c p v) := by
    change tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = _
    have hq : labelValue c p = rotateI (angle c p) (sectionValue c p) :=
      congrArg Subtype.val (label_spin c hw)
    dsimp only [horizontal]
    rw [hq, label_derivative c hw v, ← angle_cos c hw, ← angle_sin c hw]
    exact tangent_rotate _ _ _ _ _
  rw [he, Pole.rotate_add, add_neg_cancel, Pole.rotate_zero]

/-- Polar expression with its prescribed value on the zero section. -/
def localTerm (F H : Label → ℝ) (c : Chart) (p x y : X) : ℝ :=
  if hw : w p ≠ 0 then
    let a := chartComponent c p x
    let b := chartComponent c p y
    chartDepth c p * (F (label c p hw) * (a.α * b.α - a.βL * b.βL) +
      H (label c p hw) * (a.α * b.βL + a.βL * b.α))
  else 0

/-- An expression on the whole Cartesian chart, including the zero section. -/
def cartesian (T : Label → Pole.Tensor) (c : Chart) (p x y : X) : ℝ :=
  T (sectionLabel c p) (normal c p) (horizontal c p x) (horizontal c p y)

theorem trace_eval (T : Pole.Tensor) (ht : TraceFreeSymm T) (x y : Pair) :
    T axis x y = T axis axis axis * (x 0 * y 0 - x 1 * y 1) +
      T axis axis perp * (x 0 * y 1 + x 1 * y 0) := by
  have h := congrArg (fun U : Pole.Tensor => U axis x y) (entriesOf_tensor ht)
  simpa [Jet.tensor_eval, Jet.eval, entriesOf, axis] using h.symm

theorem cartesian_eq (F H : Label → ℝ) (T : Label → Pole.Tensor)
    (ht : ∀ q, TraceFreeSymm (T q)) (hF : ∀ q, T q axis axis axis = F q)
    (hH : ∀ q, T q axis axis perp = H q)
    (he : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    (c : Chart) (p x y : X) : cartesian T c p x y = localTerm F H c p x y := by
  by_cases hw : w p ≠ 0
  · rw [localTerm, dif_pos hw, cartesian, normal_eq c hw, ← rotate_angular c hw x,
      ← rotate_angular c hw y, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, ← he, ← label_spin c hw, trace_eval _ (ht _), hF, hH]
    rfl
  · push Not at hw
    simp [localTerm, cartesian, hw, normal_zero c hw]

theorem cartesian_smooth {T : Label → Pole.Tensor}
    (hs : ∃ A : X → CTensor, ContDiff ℝ ∞ A ∧ ∀ q : Label, A q.val = asContinuous (T q))
    (c : Chart) (x y : X) : ContDiff ℝ ∞ (fun p => cartesian T c p x y) := by
  obtain ⟨A,hA,he⟩ := hs
  have hfun : (fun p => cartesian T c p x y) = fun p =>
      A (sectionValue c p) (normal c p) (horizontal c p x) (horizontal c p y) := by
    funext p
    rw [sectionValue, he]
    rfl
  rw [hfun]
  exact (((hA.comp (section_smooth c)).clm_apply (normal_smooth c)).clm_apply
    (horizontal_smooth c x)).clm_apply (horizontal_smooth c y)

theorem cartesian_minus (c : Chart) (p x y : X) :
    cartesian tensorMinus c p x y = localTerm minus Hm c p x y :=
  cartesian_eq minus Hm tensorMinus tensorMinus_trace tensorMinus_value
    (fun _ => rfl) tensorMinus_equivariant c p x y

theorem cartesian_plus (c : Chart) (p x y : X) :
    cartesian tensorPlus c p x y = localTerm plus Hp c p x y :=
  cartesian_eq plus Hp tensorPlus tensorPlus_trace tensorPlus_value
    (fun _ => rfl) tensorPlus_equivariant c p x y

theorem left_smooth (c : Chart) (x y : X) :
    ContDiff ℝ ∞ (fun p => localTerm minus Hm c p x y) := by
  simp_rw [← cartesian_minus]
  exact cartesian_smooth tensorMinus_smooth c x y

theorem right_smooth (c : Chart) (x y : X) :
    ContDiff ℝ ∞ (fun p => localTerm plus Hp c p x y) := by
  simp_rw [← cartesian_plus]
  exact cartesian_smooth tensorPlus_smooth c x y


open Kernel9

/-- Entries of a trace-free pole term in the original, unshifted Hopf frame. -/
def jet (r f h : ℝ) : Fin 10 → ℝ :=
  ![0,0,0,0,r*f,0,r*h,0,0,-(r*f)]

private theorem tensor_local (a : Coeffs) (F H : Label → ℝ) (c : Chart) (p : X)
    (h : ∀ hw : w p ≠ 0, Relabel.entriesAt a (time c p) (label c p hw) =
      jet (chartDepth c p) (F (label c p hw)) (H (label c p hw))) (i j : I4) :
    a.tensor c p i j = localTerm F H c p (Pi.single i 1) (Pi.single j 1) := by
  by_cases hw : w p ≠ 0
  · specialize h hw
    simp [Relabel.entriesAt, jet] at h
    obtain ⟨htt,htk,hti,htj,hkk,hki,hkj,hii,hij,hjj⟩ := h
    simp only [Coeffs.tensor, cross, pair, Pi.add_apply, value, dif_pos hw,
      localTerm, htt, htk, hti, htj, hkk, hki, hkj, hii, hij, hjj]
    simp [form]
    ring
  · simp [Coeffs.tensor, cross, pair, value, localTerm, hw]

private theorem regular_of_smooth {a : Coeffs} (ha : a.Smooth) : a.Regular :=
  ⟨.of_smooth ha.tt, .of_smooth ha.tk, .of_smooth ha.ti, .of_smooth ha.tj,
    .of_smooth ha.kk, .of_smooth ha.ki, .of_smooth ha.kj, .of_smooth ha.ii,
    .of_smooth ha.ij, .of_smooth ha.jj⟩

theorem variation_regular {δ : ℝ} (hδ : 0 < δ) {a : Coeffs} (ha : a.Regular)
    (hl : ∀ t, regular t → t ≤ δ → ∀ q, Relabel.entriesAt a t q = jet t (minus q) (Hm q))
    (hr : ∀ t, regular t → Real.pi-t ≤ δ → ∀ q,
      Relabel.entriesAt a t q = jet (Real.pi-t) (plus q) (Hp q)) :
    Variation a.tensor := by
  apply ha.variation
  intro c p hp i j
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  have hh : ∀ᶠ x in 𝓝 p, chartDepth c x < δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hp]; exact hδ))
  by_cases hb : c.2 = true
  · apply (right_smooth c (Pi.single i 1) (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with x hx
    apply tensor_local
    intro hw
    rw [chartDepth_eq c hw, if_pos hb] at hx ⊢
    exact hr _ (time_regular c hw) hx.le _
  · apply (left_smooth c (Pi.single i 1) (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with x hx
    apply tensor_local
    intro hw
    rw [chartDepth_eq c hw, if_neg hb] at hx ⊢
    exact hl _ (time_regular c hw) hx.le _

theorem variation {δ : ℝ} (hδ : 0 < δ) {a : Coeffs} (ha : a.Smooth)
    (hl : ∀ t, regular t → t ≤ δ → ∀ q, Relabel.entriesAt a t q = jet t (minus q) (Hm q))
    (hr : ∀ t, regular t → Real.pi-t ≤ δ → ∀ q,
      Relabel.entriesAt a t q = jet (Real.pi-t) (plus q) (Hp q)) :
    Variation a.tensor :=
  variation_regular hδ (regular_of_smooth ha) hl hr

/-- The jet data in the moving frame suffice for smoothness on the entire
atlas. The sign change in the right mixed entry cancels the quarter turn. -/
theorem pullback_variation_regular {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4)
    {a : Coeffs} (ha : a.Regular)
    (hl : ∀ {t}, regular t → t ≤ δ → ∀ q,
      a.tt t q = 0 ∧ a.tk t q = 0 ∧ a.ti t q = 0 ∧ a.tj t q = 0 ∧
      a.kk t q = t * minus q ∧ a.ki t q = 0 ∧ a.kj t q = t * Hm q ∧
      a.ii t q = 0 ∧ a.ij t q = 0 ∧ a.jj t q = -(t * minus q))
    (hr : ∀ {t}, regular t → Real.pi-t ≤ δ → ∀ q,
      a.tt t q = 0 ∧ a.tk t q = 0 ∧ a.ti t q = 0 ∧ a.tj t q = 0 ∧
      a.kk t q = (Real.pi-t) * plus (spin (Real.pi/4) q) ∧
      a.ki t q = -((Real.pi-t) * Hp (spin (Real.pi/4) q)) ∧ a.kj t q = 0 ∧
      a.ii t q = -((Real.pi-t) * plus (spin (Real.pi/4) q)) ∧
      a.ij t q = 0 ∧ a.jj t q = 0) :
    Variation (Relabel.pullback a).tensor := by
  apply variation_regular hδ (Relabel.pullback_regular ha)
  · intro t ht h q
    rw [Relabel.pullback_left a (by linarith : t < 1)]
    simpa [Relabel.entriesAt,jet] using hl ht h q
  · intro t ht h q
    rw [Relabel.pullback_right a (by linarith [Real.pi_gt_three] : 2 < t)]
    obtain ⟨htt,htk,hti,htj,hkk,hki,hkj,hii,hij,hjj⟩ := hr ht h (spin (-(Real.pi/4)) q)
    simp only [jet,htt,htk,hti,htj,hkk,hki,hkj,hii,hij,hjj,neg_neg,neg_zero,
      ← spin_add,add_neg_cancel,spin_zero]

theorem pullback_variation {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4)
    {a : Coeffs} (ha : a.Smooth)
    (hl : ∀ {t}, regular t → t ≤ δ → ∀ q,
      a.tt t q = 0 ∧ a.tk t q = 0 ∧ a.ti t q = 0 ∧ a.tj t q = 0 ∧
      a.kk t q = t * minus q ∧ a.ki t q = 0 ∧ a.kj t q = t * Hm q ∧
      a.ii t q = 0 ∧ a.ij t q = 0 ∧ a.jj t q = -(t * minus q))
    (hr : ∀ {t}, regular t → Real.pi-t ≤ δ → ∀ q,
      a.tt t q = 0 ∧ a.tk t q = 0 ∧ a.ti t q = 0 ∧ a.tj t q = 0 ∧
      a.kk t q = (Real.pi-t) * plus (spin (Real.pi/4) q) ∧
      a.ki t q = -((Real.pi-t) * Hp (spin (Real.pi/4) q)) ∧ a.kj t q = 0 ∧
      a.ii t q = -((Real.pi-t) * plus (spin (Real.pi/4) q)) ∧
      a.ij t q = 0 ∧ a.jj t q = 0) :
    Variation (Relabel.pullback a).tensor :=
  pullback_variation_regular hδ hd (regular_of_smooth ha) hl hr

end Twisted.End8.Core

namespace Twisted.First9
open Kernel9 End8

/-- For every cutoff parameter the two germs agree with the germs at
some sufficiently small positive cutoff parameter. -/
private theorem cutoff_germ (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ {t}, regular t → t ≤ r ∨ Real.pi-t ≤ r →
      cutoff δ t = cutoff r t := by
  by_cases h : 0 < δ
  · let r := min δ (1/8)
    have hr : 0 < r := lt_min h (by norm_num)
    refine ⟨r, hr, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    intro t _ ht
    rcases ht with ht | ht
    · rw [cut_left h (ht.trans (min_le_left _ _)), cut_left hr ht]
    · rw [cut_right h (ht.trans (min_le_left _ _)), cut_right hr ht]
  · have hr : (0:ℝ) < 1/8 := by norm_num
    refine ⟨1/8, hr, by norm_num, ?_⟩
    intro t ht hs
    have hd : cutoff δ t = 0 := by
      have hh := div_nonpos_of_nonneg_of_nonpos ht.1.le (le_of_not_gt h)
      rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith : t/δ-1 ≤ 0), zero_mul]
    rcases hs with hs | hs
    · rw [hd, cut_left hr hs]
    · rw [hd, cut_right hr hs]

/-- The first variation is smooth, symmetric and compatible in every chart. -/
theorem h₁_variation (δ : ℝ) : Atlas.Variation (h₁ δ) := by
  obtain ⟨r, hr, hd, hg⟩ := cutoff_germ δ
  apply Core.pullback_variation_regular hr hd (coeffs_regular δ)
  · intro t ht hl q
    simpa only [coeffs, Coeffs.ofMixed, ki, kj, hg ht (.inl hl)] using left_jet hr hd ht hl q
  · intro t ht hl q
    simpa only [coeffs, Coeffs.ofMixed, ki, kj, hg ht (.inr hl), Fp, Hp', P] using
      right_jet hr hd ht hl q

end Twisted.First9

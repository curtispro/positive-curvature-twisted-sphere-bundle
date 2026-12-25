import StepSum
import StepMoments

/-!
# The moments of the prescribed real end fields

Here the gauge coefficient is computed from the twice integrated end
field. Its three derivatives in the boundary integral use the round spin
action, the transverse i-flow, and the i-quarter turn. Only the final
restriction to the three distinguished levels uses the Euler table.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.RealMoments
open MeasureTheory Interpolation Spectral8 Phase Hopf Level8
open End8 (spinI minus plus)

theorem spinI_spec : SpinI spinI := fun _ _ => rfl

theorem quarter_comm (t : ℝ) (q : Label) :
    spin (Real.pi/2) (spin t q) = spin t (spin (Real.pi/2) q) := by
  rw [← spin_add,add_comm,spin_add]

theorem primitive_plus {F : Label → ℝ} (hc : Continuous F) :
    Kernel9.primitive (endPlus F) = endPlus (Kernel9.primitive F) := by
  funext q
  have hi (r : Label) : IntervalIntegrable (fun t => F (spin t r)) volume 0 Real.pi := (cylinder.continuous_orbit_value hc r).intervalIntegrable
    (μ:=volume) 0 Real.pi
  unfold Kernel9.primitive endPlus
  simp_rw [quarter_comm]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hi (spin (Real.pi/2) q)) (hi q)]
  ring

theorem U_plus : Kernel9.U plus = endPlus (Kernel9.U minus) := by
  change Kernel9.U (endPlus minus) = _
  unfold Kernel9.U
  rw [primitive_plus End8.minus_continuous,
    primitive_plus (Kernel9.primitive_continuous End8.minus_continuous)]

def V (t : Term) := invK t.n (invK t.n (End8.input t))

theorem U_minus_field : Kernel9.U minus = realField V := by
  rw [Kernel9.U,← realField_input,realField_invK,realField_invK]
  rfl

theorem K_plus (v : Term → Vector) :
    along spin (endPlus (realField v)) = endPlus (along spin (realField v)) := by
  funext q
  unfold along endPlus
  simp_rw [quarter_comm]
  have h₁ := (realField_hasDerivK v (spin (Real.pi/2) q)).differentiableAt.hasDerivAt
  have h₂ := (realField_hasDerivK v q).differentiableAt.hasDerivAt
  exact ((h₁.fun_sub h₂).div_const _).deriv

theorem K_dual (v : Term → Vector) :
    along spin (endDual (realField v)) = endDual (along spin (realField v)) := by
  funext q
  unfold along endDual
  simp_rw [quarter_comm]
  have h₁ := (realField_hasDerivK v (spin (Real.pi/2) q)).differentiableAt.hasDerivAt
  have h₂ := (realField_hasDerivK v q).differentiableAt.hasDerivAt
  exact ((h₁.neg.fun_sub h₂).div_const _).deriv

theorem I_plus (v : Term → Vector) :
    along spinI (endPlus (realField v)) = endDual (along spinI (realField v)) :=
  I_endPlus spinI_spec (fun q => (realField_hasDerivI v q).differentiableAt)

def turn (f : Label → ℝ) (q : Label) := f (spinI (Real.pi/2) q)

theorem turn_plus (v : Term → Vector) :
    turn (endPlus (realField v)) = endDual (turn (realField v)) :=
  Qi_endPlus spinI_spec (Kernel9.odd_iff_antipodal.mp (realField_odd v))

theorem turn_field (v : Term → Vector) :
    turn (realField v) = realField (fun t => Qi t.n (v t)) := realField_Q v

theorem dual_sub (F G : Label → ℝ) : endDual F - endDual G = endDual (F-G) := by
  funext q
  simp only [Pi.sub_apply,endDual]
  ring

def Yarg (F : Label → ℝ) := turn (Kernel9.U F) - along spinI (Kernel9.U F)
def Yvec (t : Term) := Qi t.n (V t) - Iop t.n (V t)

theorem Yarg_plus : Yarg plus = endDual (Yarg minus) := by
  rw [Yarg,Yarg,U_plus,U_minus_field,turn_plus,I_plus,dual_sub]

theorem Yarg_minus : Yarg minus = realField Yvec := by
  rw [Yarg,U_minus_field,turn_field,realField_along_I,realField_sub]
  rfl

theorem realY_plus : realY plus = endDual (realY minus) := by
  have hk : along spin (along spin (Yarg plus)) =
      endDual (along spin (along spin (Yarg minus))) := by
    rw [Yarg_plus,Yarg_minus,K_dual,realField_along_K,K_dual]
  funext q
  change along spin (along spin (Yarg plus)) q / 8 =
    (-(along spin (along spin (Yarg minus)) (spin (Real.pi/2) q) / 8) -
      along spin (along spin (Yarg minus)) q / 8) / Real.sqrt 2
  rw [hk,endDual]
  ring

theorem realY_phase (q : Label) :
    onCircle (realY plus) q = Sadj (onCircle (realY minus) q) := by
  rw [realY_plus,endDual_circle]

/-! ## Endpoint constants in the two local frames -/

def scaleDown (F : Label → ℝ) (q : Label) := -F q / 2

theorem along_down (φ : SpinFlow) (F : Label → ℝ) :
    along φ (scaleDown F) = scaleDown (along φ F) := by
  funext q
  unfold along scaleDown
  rw [deriv_div_const,deriv.fun_neg]

theorem down_plus (F : Label → ℝ) : scaleDown (endPlus F) = endPlus (scaleDown F) := by
  funext q
  unfold scaleDown endPlus
  ring

theorem down_dual (F : Label → ℝ) : scaleDown (endDual F) = endDual (scaleDown F) := by
  funext q
  unfold scaleDown endDual
  ring

theorem turn_down (F : Label → ℝ) : turn (scaleDown F) = scaleDown (turn F) := rfl

def coeff (F : Label → ℝ) := scaleDown (Kernel9.U F)
def Ka (F : Label → ℝ) := along spin (coeff F)
def KIa (F : Label → ℝ) := along spin (along spinI (coeff F))
def KQa (F : Label → ℝ) := along spin (turn (coeff F))

theorem Ka_plus : Ka plus = endPlus (Ka minus) := by
  unfold Ka coeff
  rw [U_plus,U_minus_field,along_down,K_plus,down_plus,along_down]

theorem KIa_plus : KIa plus = endDual (KIa minus) := by
  unfold KIa coeff
  rw [U_plus,U_minus_field,along_down,along_down,I_plus,realField_along_I,K_dual,down_dual,
    along_down,along_down,realField_along_I]

theorem KQa_plus : KQa plus = endDual (KQa minus) := by
  unfold KQa coeff
  rw [U_plus,U_minus_field,turn_down,along_down,turn_plus,turn_field,K_dual,down_dual,
    turn_down,along_down,turn_field]

theorem down_odd (v : Term → Vector) (q : Label) :
    SpinOdd (onCircle (scaleDown (realField v)) q) := by
  have ho := Kernel9.odd_iff_antipodal.mp (realField_odd v)
  apply spin_restriction ((realField_continuous v).neg.div_const _)
  intro p r h
  rw [ho _ _ h]
  ring

theorem Ka_odd (q : Label) : SpinOdd (onCircle (Ka minus) q) := by
  rw [Ka,coeff,U_minus_field,along_down,realField_along_K]
  exact down_odd _ q

theorem KIa_odd (q : Label) : SpinOdd (onCircle (KIa minus) q) := by
  rw [KIa,coeff,U_minus_field,along_down,along_down,realField_along_I,realField_along_K]
  exact down_odd _ q

theorem KQa_odd (q : Label) : SpinOdd (onCircle (KQa minus) q) := by
  rw [KQa,coeff,U_minus_field,turn_down,along_down,turn_field,realField_along_K]
  exact down_odd _ q

def P0 (q : Label) := spin (Real.pi/4) q

theorem shift_P0 (F : Label → ℝ) (q : Label) :
    onCircle F (P0 q) = shift (Real.pi/4) (onCircle F q) := by
  funext s
  unfold onCircle P0 shift
  rw [← spin_add]

def endpoint (F : Label → ℝ) (q : Label) :=
  boundary (onCircle (Ka F) q) (onCircle (KIa F) q) (onCircle (KQa F) q)

def D0 (q : Label) := endpoint minus q
def Dpi (q : Label) := endpoint plus (P0 q)

theorem Dpi_model (q : Label) : Dpi q = ModelMoments.rightBoundary
    (onCircle (Ka minus) q) (onCircle (KIa minus) q) (onCircle (KQa minus) q) := by
  unfold Dpi endpoint ModelMoments.rightBoundary
  rw [Ka_plus,KIa_plus,KQa_plus,shift_P0,shift_P0,shift_P0,
    endPlus_circle,endDual_circle,endDual_circle]

theorem equal_boundary (q : Label) : Dpi q = D0 q := by
  rw [Dpi_model]
  exact boundary_phase (Ka_odd q) (KIa_odd q) (KQa_odd q)

/-! ## The two actual amplitudes and the prescribed finite parts -/

open Radial.Scaled PolarCalculation

def y₁ (q : Label) := realY plus (P0 q)
def y₂ : Label → ℝ := realY minus

theorem field_phase (q : Label) : onCircle y₁ q = Y1 (onCircle y₂ q) := by
  have h : onCircle y₁ q = onCircle (realY plus) (P0 q) := by
    funext s
    unfold onCircle y₁ P0
    rw [← spin_add,add_comm,spin_add]
  rw [h,shift_P0,realY_phase]
  rfl

theorem primitive_circle (F : Label → ℝ) (q : Label) :
    onCircle (Kernel9.primitive F) q = Kinv (onCircle F q) := by
  funext s
  simp only [onCircle,Kernel9.primitive,Kinv,← spin_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => F (spin t q)) s,
    zero_add,add_comm Real.pi s]

def leftFinite (q : Label) := -Radial.Scaled.slope 0 * Kernel9.primitive y₁ q
def rightFinite (q : Label) := Radial.Scaled.slope 0 * Kernel9.primitive y₂ q

theorem leftFinite_circle (q : Label) :
    onCircle leftFinite q = c0 (onCircle y₁ q) := by
  funext s
  rw [c0,← primitive_circle]
  rfl

theorem rightFinite_circle (q : Label) :
    onCircle rightFinite q = dPi (onCircle y₂ q) := by
  funext s
  rw [dPi,← primitive_circle]
  rfl

variable {o : Orbit} {q : Label} {φ x : ℝ}

theorem y₂_circle (he : Euler o q φ x) :
    onCircle y₂ q = ModelMoments.flow₂ o φ x :=
  funext fun s => y_minus (he.spin s)

theorem y₁_circle (he : Euler o q φ x) :
    onCircle y₁ q = ModelMoments.flow₁ o φ x := by
  rw [field_phase,y₂_circle he,← ModelMoments.phase]

theorem slopes (hq : special q) :
    16 * pairing (onCircle leftFinite q) (onCircle y₂ q) / (2*Real.pi) = -144/5 ∧
    -16 * pairing (onCircle rightFinite q) (onCircle y₁ q) / (2*Real.pi) = 144/5 := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [leftFinite_circle,rightFinite_circle,y₁_circle he,y₂_circle he]
  exact slope_values (ModelMoments.phase o φ x) (Y₂_flow o φ x)

theorem spin_derivatives (hq : special q) (s : ℝ) :
    HasDerivAt (onCircle y₁ q) (onCircle y₂ q s) s ∧
    HasDerivAt (onCircle y₂ q) (-onCircle y₁ q s) s := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [y₁_circle he,y₂_circle he]
  exact ModelMoments.derivatives o φ x s

def density (q : Label) (s t : ℝ) :=
  spinQ (w₁ ∘ onCircle y₁ q) (w₂ ∘ onCircle y₂ q) s t

theorem density_model (he : Euler o q φ x) :
    density q = ModelMoments.density o φ x := by
  unfold density
  rw [y₁_circle he,y₂_circle he]
  rfl

theorem density_tilt (hq : special q) (s : ℝ) {t : ℝ} (ht : regular t) :
    density q s t = Qw t (y₁ (spin s q)) (y₂ (spin s q)) :=
  spinQ_eq ht (spin_derivatives hq s).1 (spin_derivatives hq s).2

def average (q : Label) (t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, density q s t) / (2*Real.pi)

theorem average_model (he : Euler o q φ x) :
    average q = ModelMoments.average o φ x := by
  unfold average
  rw [density_model he]
  rfl

theorem average_eq (hq : special q) {t : ℝ} (ht : regular t) :
    average q t = Polar.mean radialH t := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [average_model he,ModelMoments.average_eq o φ x ht]

/-! ## Both moments for the actual real amplitudes -/

def edge (q : Label) : Side → ℝ
  | .minus => -4 * pairing (onCircle leftFinite q) (onCircle y₂ q) / (2*Real.pi) +
      (Dpi q - D0 q) / (4*Real.pi)
  | .plus => -4 * pairing (onCircle rightFinite q) (onCircle y₁ q) / (2*Real.pi) +
      (D0 q - Dpi q) / (4*Real.pi)

theorem edge_eq (hq : special q) (i : Side) : edge q i = 36/5 := by
  obtain ⟨hl,hr⟩ := slopes hq
  cases i <;> simp only [edge,equal_boundary,sub_self,zero_div,add_zero]
  · linear_combination (-1/4) * hl
  · linear_combination (1/4) * hr

theorem edge_model (he : Euler o q φ x) (i : Side) :
    edge q i = ModelMoments.edge o φ x
      (onCircle (Ka minus) q) (onCircle (KIa minus) q) (onCircle (KQa minus) q) i := by
  cases i <;> simp only [edge,leftFinite_circle,rightFinite_circle,
    y₁_circle he,y₂_circle he,Dpi_model] <;> rfl

def value (q : Label) (i : Side) := radialMass i (average q) + edge q i

theorem exact_value (hq : special q) (i : Side) :
    value q i = Radial.referenceJ / 2 := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [value,average_model he,edge_model he]
  exact ModelMoments.exact_value o φ x (Ka_odd q) (KIa_odd q) (KQa_odd q) i

theorem gain (hq : special q) (i : Side) : 111/200 < value q i := by
  rw [exact_value hq]
  linarith only [Radial.certified_reference_gain]

def perturbed (q : Label) (e : ℝ → ℝ) (i : Side) :=
  radialMass i (fun t => average q t + e t) + edge q i

theorem perturbed_gain {e : ℝ → ℝ} {a C : ℝ} (hq : special q)
    (herr : ModelMoments.Collar e a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < perturbed q e i := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [perturbed,average_model he,edge_model he]
  exact ModelMoments.perturbed_gain o φ x (Ka_odd q) (KIa_odd q) (KQa_odd q) herr hcost i

def corrected (q : Label) (E : ℝ → ℝ → ℝ) (i : Side) :=
  radialMass i (ModelMoments.spinMean (fun t s => density q s t + E t s)) + edge q i

theorem corrected_cost {E : ℝ → ℝ → ℝ} {a C : ℝ} (hq : special q)
    (herr : ModelMoments.SpinCollar E a C) (i : Side) :
    |corrected q E i - Radial.referenceJ / 2| ≤ 2*a*C := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [corrected,density_model he,edge_model he]
  exact ModelMoments.corrected_cost o φ x (Ka_odd q) (KIa_odd q) (KQa_odd q) herr i

theorem corrected_gain {E : ℝ → ℝ → ℝ} {a C : ℝ} (hq : special q)
    (herr : ModelMoments.SpinCollar E a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < corrected q E i := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  rw [corrected,density_model he,edge_model he]
  exact ModelMoments.corrected_gain o φ x (Ka_odd q) (KIa_odd q) (KQa_odd q) herr hcost i

/-! ## Global regularity and finite-part derivatives -/

open scoped ContDiff
open Kernel9 (SmoothLabel)

private def extension (ℓ : ℕ) (v : Term → Vector) (p : Atlas.X) :=
  (terms.map fun t => amplitude ℓ t * End8.rep ℓ t.n (v t) p).sum

private theorem extension_smooth (ℓ : ℕ) (v : Term → Vector) :
    ContDiff ℝ ∞ (extension ℓ v) := by
  have h (L : List Term) : ContDiff ℝ ∞ (fun p : Atlas.X =>
      (L.map fun t => amplitude ℓ t * End8.rep ℓ t.n (v t) p).sum) := by
    induction L with
    | nil => exact contDiff_const
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (contDiff_const.mul (End8.rep_smooth ℓ t.n (v t))).add ih
  exact h terms

theorem realField_smooth (v : Term → Vector) : SmoothLabel (realField v) := by
  have h := Complex.reCLM.contDiff.comp ((extension_smooth 3 v).add (extension_smooth 1 v))
  exact ⟨_,contDiff_infty.mp h,fun _ => rfl⟩

theorem spin_pullback {F : Label → ℝ} (h : SmoothLabel F) (a : ℝ) :
    SmoothLabel (fun p => F (spin a p)) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun x => f (rotate a x),?_,fun q => he (spin a q)⟩
  intro n
  exact (hf n).comp ((rotate_smooth n).comp (f:=fun x : Atlas.X => (a,x))
    (contDiff_const.prodMk contDiff_id))

theorem dual_smooth {F : Label → ℝ} (h : SmoothLabel F) :
    SmoothLabel (endDual F) := by
  obtain ⟨g,hg,eg⟩ := spin_pullback h (Real.pi/2)
  obtain ⟨f,hf,ef⟩ := h
  refine ⟨fun x => (-g x - f x)/Real.sqrt 2,
    fun n => (((hg n).neg).sub (hf n)).div_const _,?_⟩
  intro r
  simp only [eg,ef,endDual]

def Zvec (t : Term) := K t.n (K t.n (Yvec t))

theorem y₂_explicit : y₂ = fun p => realField Zvec p / 8 := by
  change (fun p => along spin (along spin (Yarg minus)) p / 8) = _
  rw [Yarg_minus,realField_along_K,realField_along_K]
  rfl

theorem y₂_smooth : SmoothLabel y₂ := by
  obtain ⟨f,hf,ef⟩ := realField_smooth Zvec
  rw [y₂_explicit]
  exact ⟨fun x => f x / 8,fun n => (hf n).div_const _,fun p => by simp only [ef]⟩

theorem y₁_smooth : SmoothLabel y₁ := by
  unfold y₁ P0
  rw [realY_plus]
  exact spin_pullback (dual_smooth y₂_smooth) _

theorem y₂_odd : Kernel9.Odd y₂ := by
  intro p
  simp only [y₂_explicit,realField_odd Zvec p,neg_div]

theorem y₁_odd : Kernel9.Odd y₁ := by
  intro p
  have h := (spin_restriction y₂_smooth.continuous
    (Kernel9.odd_iff_antipodal.mp y₂_odd) p).dual.translate (Real.pi/4)
  change SpinOdd (Y1 (onCircle y₂ p)) at h
  rw [← field_phase] at h
  simpa only [onCircle,zero_add,spin_zero] using h.anti 0

theorem leftFinite_smooth : SmoothLabel leftFinite := by
  obtain ⟨f,hf,ef⟩ := y₁_smooth.primitive_smooth
  exact ⟨fun x => -Radial.Scaled.slope 0 * f x,fun n => contDiff_const.mul (hf n),
    fun r => by simp only [ef,leftFinite]⟩

theorem rightFinite_smooth : SmoothLabel rightFinite := by
  obtain ⟨f,hf,ef⟩ := y₂_smooth.primitive_smooth
  exact ⟨fun x => Radial.Scaled.slope 0 * f x,fun n => contDiff_const.mul (hf n),
    fun r => by simp only [ef,rightFinite]⟩

theorem leftFinite_deriv (p : Label) (t : ℝ) :
    HasDerivAt (onCircle leftFinite p)
      (-Radial.Scaled.slope 0 * y₁ (spin t p)) t :=
  (Kernel9.primitive_hasDerivAt y₁_smooth.continuous y₁_odd p t).const_mul _

theorem rightFinite_deriv (p : Label) (t : ℝ) :
    HasDerivAt (onCircle rightFinite p)
      (Radial.Scaled.slope 0 * y₂ (spin t p)) t :=
  (Kernel9.primitive_hasDerivAt y₂_smooth.continuous y₂_odd p t).const_mul _

theorem boundary_speeds (p : Label) :
    -along spin leftFinite p = Radial.Scaled.slope 0 * y₁ p ∧
    along spin rightFinite p = Radial.Scaled.slope 0 * y₂ p := by
  change -deriv (onCircle leftFinite p) 0 = _ ∧ deriv (onCircle rightFinite p) 0 = _
  rw [(leftFinite_deriv p 0).deriv,(rightFinite_deriv p 0).deriv,spin_zero,neg_mul,neg_neg]
  exact ⟨rfl,rfl⟩

/-! ## Direct match before angular integration by parts

The zeroth-order term of the gauge expansion can also be matched
directly, without rewriting it as the quadratic form in first derivatives.
-/

def Ia (F : Label → ℝ) := along spinI (coeff F)
def combined (F : Label → ℝ) (q : Label) := turn F q + 8 * realY F q

def rawEndpoint (F : Label → ℝ) (q : Label) :=
  (∫ s in (0:ℝ)..2*Real.pi, coeff F (spin s q) * F (spin s q) +
    Ia F (spin s q) * (turn F (spin s q) + 8 * realY F (spin s q))) / (2*Real.pi)

theorem coeff_plus : coeff plus = endPlus (coeff minus) := by
  rw [coeff,coeff,U_plus,down_plus]

theorem Ia_plus : Ia plus = endDual (Ia minus) := by
  unfold Ia coeff
  rw [U_plus,U_minus_field,along_down,I_plus,down_dual,along_down]

theorem combined_plus : combined plus = endDual (combined minus) := by
  have h : turn plus = endDual (turn minus) := turn_plus End8.input
  funext p
  simp only [combined,endDual,h,realY_plus]
  ring

theorem minus_odd (p : Label) : SpinOdd (onCircle minus p) :=
  spin_restriction End8.minus_continuous
    (Kernel9.odd_iff_antipodal.mp (realField_odd End8.input)) p

theorem coeff_odd (p : Label) : SpinOdd (onCircle (coeff minus) p) := by
  rw [coeff,U_minus_field]
  exact down_odd _ p

theorem Ia_odd (p : Label) : SpinOdd (onCircle (Ia minus) p) := by
  rw [Ia,coeff,U_minus_field,along_down,realField_along_I]
  exact down_odd _ p

theorem combined_odd (p : Label) : SpinOdd (onCircle (combined minus) p) := by
  have h : turn minus = realField (fun t => Qi t.n (End8.input t)) :=
    turn_field End8.input
  have hc : Continuous (turn minus) := h.symm ▸ realField_continuous _
  have ho : Kernel9.Odd (turn minus) := h.symm ▸ realField_odd _
  apply spin_restriction (U:=combined minus) (hc.add (continuous_const.mul y₂_smooth.continuous))
  intro a b he
  change turn minus b + 8 * y₂ b = -(turn minus a + 8 * y₂ a)
  rw [Kernel9.odd_iff_antipodal.mp ho a b he,Kernel9.odd_iff_antipodal.mp y₂_odd a b he]
  ring

theorem raw_split {F : Label → ℝ} {p : Label}
    (ha : SpinOdd (onCircle (coeff F) p)) (hf : SpinOdd (onCircle F p))
    (hi : SpinOdd (onCircle (Ia F) p)) (hc : SpinOdd (onCircle (combined F) p)) :
    rawEndpoint F p = (pairing (onCircle (coeff F) p) (onCircle F p) +
      pairing (onCircle (Ia F) p) (onCircle (combined F) p)) / (2*Real.pi) := by
  unfold pairing
  rw [← intervalIntegral.integral_add
    ((ha.continuous.mul hf.continuous).intervalIntegrable _ _)
    ((hi.continuous.mul hc.continuous).intervalIntegrable _ _)]
  rfl

theorem equal_raw_boundary (p : Label) : rawEndpoint plus (P0 p) = rawEndpoint minus p := by
  have ha : onCircle (coeff plus) (P0 p) =
      shift (Real.pi/4) (S (onCircle (coeff minus) p)) := by
    rw [coeff_plus,shift_P0,endPlus_circle]
  have hf : onCircle plus (P0 p) = shift (Real.pi/4) (S (onCircle minus p)) := by
    rw [shift_P0]
    exact congrArg (shift (Real.pi/4)) (endPlus_circle minus p)
  have hi : onCircle (Ia plus) (P0 p) =
      shift (Real.pi/4) (Sadj (onCircle (Ia minus) p)) := by
    rw [Ia_plus,shift_P0,endDual_circle]
  have hc : onCircle (combined plus) (P0 p) =
      shift (Real.pi/4) (Sadj (onCircle (combined minus) p)) := by
    rw [combined_plus,shift_P0,endDual_circle]
  have h := raw_split (F:=plus) (p:=P0 p)
    (ha.symm ▸ (coeff_odd p).phase.translate (Real.pi/4))
    (hf.symm ▸ (minus_odd p).phase.translate (Real.pi/4))
    (hi.symm ▸ (Ia_odd p).dual.translate (Real.pi/4))
    (hc.symm ▸ (combined_odd p).dual.translate (Real.pi/4))
  rw [h,raw_split (coeff_odd p) (minus_odd p) (Ia_odd p) (combined_odd p),
    ha,hf,hi,hc,pairing_shift (coeff_odd p).phase (minus_odd p).phase,
    pairing_shift (Ia_odd p).dual (combined_odd p).dual,
    pairing_S (coeff_odd p) (minus_odd p),pairing_Sadj (Ia_odd p) (combined_odd p)]

end Twisted.RealMoments
end

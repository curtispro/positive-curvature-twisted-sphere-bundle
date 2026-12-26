import StepAction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# The moments of the prescribed real end fields

Here the gauge coefficient is computed from the twice integrated end
field. Its three derivatives in the boundary integral use the round spin
action, the transverse i-flow, and the i-quarter turn. Only the final
restriction to the three distinguished levels uses the Euler table.
-/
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
  poly_close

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

def density (q : Label) (s t : ℝ) :=
  spinQ (w₁ ∘ onCircle y₁ q) (w₂ ∘ onCircle y₂ q) s t

theorem density_model (he : Euler o q φ x) :
    density q = ModelMoments.density o φ x := by
  unfold density
  rw [y₁_circle he,y₂_circle he]
  rfl

/-! ## Both moments for the actual real amplitudes -/

def edge (q : Label) : Side → ℝ
  | .minus => -4 * pairing (onCircle leftFinite q) (onCircle y₂ q) / (2*Real.pi) +
      (Dpi q - D0 q) / (4*Real.pi)
  | .plus => -4 * pairing (onCircle rightFinite q) (onCircle y₁ q) / (2*Real.pi) +
      (D0 q - Dpi q) / (4*Real.pi)

theorem edge_model (he : Euler o q φ x) (i : Side) :
    edge q i = ModelMoments.edge o φ x
      (onCircle (Ka minus) q) (onCircle (KIa minus) q) (onCircle (KQa minus) q) i := by
  cases i <;> simp only [edge,leftFinite_circle,rightFinite_circle,
    y₁_circle he,y₂_circle he,Dpi_model] <;> rfl

def corrected (q : Label) (E : ℝ → ℝ → ℝ) (i : Side) :=
  radialMass i (ModelMoments.spinMean (fun t s => density q s t + E t s)) + edge q i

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

theorem coeff_plus : coeff plus = endPlus (coeff minus) := by rw [coeff,coeff,U_plus,down_plus]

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

/-! Localization of the error from the actual transverse entries. -/
namespace Twisted.First9
open PolarCalculation Filter Topology MeasureTheory Radial.Scaled

variable {t δ : ℝ} {q : Label} {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ}

theorem spinQ_congr (hu : ∀ᶠ r in 𝓝 t, ∀ z, u₁ z r = u₂ z r)
    (hv : ∀ᶠ r in 𝓝 t, ∀ z, v₁ z r = v₂ z r) (s : ℝ) :
    spinQ u₁ v₁ s t = spinQ u₂ v₂ s t := by
  have hc₁ : spinC₁ u₁ v₁ s =ᶠ[𝓝 t] spinC₁ u₂ v₂ s := by
    filter_upwards [hu,hv] with r hr hr'
    simp only [spinC₁,hr,hr']
  have hb₁ (z : ℝ) : spinB f₁ u₁ z =ᶠ[𝓝 t] spinB f₁ u₂ z := by
    have h : u₁ z =ᶠ[𝓝 t] u₂ z := hu.mono (fun _ h => h z)
    filter_upwards [h.deriv] with r hr
    rw [spinB,spinB,hr]
  have hc₂ : spinC₂ u₁ v₁ s =ᶠ[𝓝 t] spinC₂ u₂ v₂ s := by
    filter_upwards [hu,hv] with r hr hr'
    simp only [spinC₂,hr,hr']
  have hb₂ (z : ℝ) : spinB f₂ v₁ z =ᶠ[𝓝 t] spinB f₂ v₂ z := by
    have h : v₁ z =ᶠ[𝓝 t] v₂ z := hv.mono (fun _ h => h z)
    filter_upwards [h.deriv] with r hr
    rw [spinB,spinB,hr]
  simp only [spinQ,spinG₁,spinG₂,hc₁.deriv_eq,hc₂.deriv_eq,(hb₁ s).deriv_eq,
    (hb₂ s).deriv_eq,fun z => (hb₁ z).self_of_nhds,fun z => (hb₂ z).self_of_nhds]

def matchedDensity (δ : ℝ) (q : Label) (s t : ℝ) := spinQ (u δ q) (v δ q) s t

theorem middle (hδ : 0 < δ) (hl : 2*δ < t) (hr : 2*δ < Real.pi-t) (q : Label) (s : ℝ) :
    matchedDensity δ q s t = RealMoments.density q s t := by
  have hh : ∀ᶠ r in 𝓝 t, 2*δ < r ∧ 2*δ < Real.pi-r := by
    filter_upwards [Ioo_mem_nhds hl (show t < Real.pi-2*δ by linarith)] with r hr
    exact ⟨hr.1,by linarith [hr.2]⟩
  exact spinQ_congr (u₂ := w₁ ∘ Phase.onCircle y₁ q) (v₂ := w₂ ∘ Phase.onCircle y₂ q)
    (hh.mono (fun _ h => u_eq hδ h.1.le h.2.le q))
    (hh.mono (fun _ h => v_eq hδ h.1.le h.2.le q)) s

/-- The polar error uses only regular derivatives. -/
def loss (δ : ℝ) (q : Label) (t s : ℝ) :=
  if 0 < t ∧ t < Real.pi then matchedDensity δ q s t - RealMoments.density q s t else 0

def total (δ : ℝ) (q : Label) (i : Side) :=
  radialMass i (fun t => (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi)) +
    RealMoments.edge q i

abbrev OpenTime := Set.Ioo (0:ℝ) Real.pi

def Interior (δ : ℝ) (q : Label) :=
  Continuous (fun p : OpenTime × ℝ => loss δ q p.1.val p.2)

theorem support (hδ : 0 < δ) (q : Label)
    (ht : t ∈ Set.Icc (3*δ) (Real.pi-3*δ)) (s : ℝ) : loss δ q t s = 0 := by
  have hu := middle hδ (t:=t) (by linarith [ht.1]) (by linarith [ht.2]) q s
  simp [loss,hu]

theorem collar {C : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (hc : Interior δ q)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss δ q t s| ≤ C) :
    ModelMoments.SpinCollar (loss δ q) (3*δ) C := by
  refine ⟨?_,?_,by positivity,by linarith [Real.pi_gt_three],
    fun _ ht _ _ => support hδ q ht _,hb⟩
  · intro t ht
    have h : Continuous (loss δ q t) := hc.comp
      (f := fun s : ℝ => ((⟨t,ht⟩ : OpenTime),s)) (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable _ _
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hcont : ContinuousOn (ModelMoments.spinMean (loss δ q)) OpenTime :=
      continuousOn_iff_continuous_restrict.mpr
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ:=volume) (f:= fun t : OpenTime => loss δ q t.val) hc 0 (2*Real.pi)).div_const _)
    have hC : IntegrableOn (fun _ => C) OpenTime volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply Integrable.mono' hC (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp : 0 < 2*Real.pi := by positivity
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=2*Real.pi) (f:=loss δ q t) (C:=C) (by
        intro s hs
        rw [Set.uIoc_of_le hp.le] at hs
        rw [Real.norm_eq_abs]
        exact hb t ⟨ht.1.le,ht.2.le⟩ s ⟨hs.1.le,hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero,abs_of_pos hp] at h
    rw [Real.norm_eq_abs,ModelMoments.spinMean,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr h

theorem total_corrected (δ : ℝ) (q : Label) (i : Side) :
    total δ q i = RealMoments.corrected q (loss δ q) i := by
  unfold total RealMoments.corrected
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ModelMoments.ae_regular] with t ht
  simp only [ModelMoments.spinMean,loss,if_pos (show 0 < t ∧ t < Real.pi from ht),
    add_sub_cancel]

theorem matched_gain {C : ℝ} (hq : special q) (hδ : 0 < δ) (hd : δ < 1/4)
    (hc : Interior δ q)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss δ q t s| ≤ C)
    (hcst : 6*δ*C < 11/200) (i : Side) :
    1/2 < total δ q i := by
  rw [total_corrected]
  exact RealMoments.corrected_gain hq (collar hδ hd hc hb) (by linarith) i

/-- One width simultaneously controls both signs, all three levels and all
    initial spin labels. -/
theorem choose_width {C ε : ℝ} (he : 0 < ε) (hC : 0 < C)
    (hc : ∀ d, 0 < d → d < ε → ∀ p, special p → Interior d p)
    (hb : ∀ d, 0 < d → d < ε → ∀ p, special p →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss d p t s| ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i := by
  obtain ⟨d,hd,hle⟩ := exists_between (show (0:ℝ) < min ε (min (1/4) ((11/200)/(6*C)))
    by positivity)
  obtain ⟨ha,hd',hb'⟩ := (show d < ε ∧ d < 1/4 ∧ d < (11/200)/(6*C) by
    simpa only [lt_min_iff] using hle)
  refine ⟨d,hd,hd',fun p hp => matched_gain hp hd hd' (hc d hd ha p hp) (hb d hd ha p hp) ?_⟩
  linarith [(lt_div_iff₀ (show 0 < 6*C by positivity)).mp hb']

end Twisted.First9

/-!
# Uniform control of the Section 5 tilt cost up to both ends

All three entries of the first curvature block share a factor (1−x)²,
where x is the rational radial coordinate of Section 6. The reflected
block has the corresponding x² factor. Cancel these factors against the
two copies of each slope before estimating either inverse quadratic form.
-/

namespace Twisted.PolarCalculation
open Radial.Scaled Filter Topology

/-- The six scalar entries occur in their natural pairs B₁,B₂, then
E₁,G₂, then E₂,G₁. The second block uses the signed input −G₁. -/
def jetQ (t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) : ℝ :=
  B₁^2 + B₂^2 - cost (rad₁ t) (off₁ t) (ang₁ t) E₁ G₂ -
    cost (rad₂ t) (off₂ t) (ang₂ t) E₂ (-G₁)

theorem spinQ_jetQ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :
    spinQ u v σ t =
      jetQ t (spinB f₁ u σ t) (spinB f₂ v σ t)
        (deriv (spinB f₁ u σ) t) (spinG₂ u v σ t)
        (deriv (spinB f₂ v σ) t) (spinG₁ u v σ t) := rfl

/-- The entries left after division by (1−x)². -/
def scaledR (x : ℝ) := R x / (4 * (F x)^2 * (P x)^2)
def scaledA (x : ℝ) := 4 * (4*(1-x)^2 + 5*x^2) / (F x * G x)

def offNumerator (x : ℝ) :=
  let y := 1-x
  (-4)*s x*(x^2+2*y^2)*(x^2+3*y^2)*G x + 2*x^2*s x*(2*x^2+y^2)*F x

def scaledOff (x : ℝ) :=
  offNumerator x / (F x * G x * P x * Real.sqrt (F x * G x))

def scaledCost (x E D : ℝ) : ℝ :=
  cost (scaledR x) (scaledOff x) (scaledA x) E D

/-- The arguments e₁,g₂ have had a factor (1−x) removed, and e₂,g₁
have had a factor x removed. This expression has no singular denominators
on the closed radial interval. -/
def scaledQ (x B₁ B₂ e₁ g₂ e₂ g₁ : ℝ) :=
  B₁^2 + B₂^2 - scaledCost x e₁ g₂ - scaledCost (1-x) e₂ g₁

theorem c_factor (x : ℝ) : c x = x^2 * (1-x)^4 * offNumerator x := by
  have he : 3 * U x + P x - V x = 4*x^2*(x^2+3*(1-x)^2) := by
    unfold U V P F G s
    poly_close
  have hu : U x - P x = -(1-x)^4 := by
    unfold U F P s
    poly_close
  rw [c, he, hu]
  unfold offNumerator p q
  poly_close

theorem radial_factors_pos (x : ℝ) :
    0 < s x ∧ 0 < F x ∧ 0 < G x ∧ 0 < P x := by
  have hs : 0 < s x := by unfold s; nlinarith [sq_nonneg (2*x-1)]
  have hf : 0 < F x := by unfold F; unfold s at hs; nlinarith [sq_nonneg (1-x)]
  have hg : 0 < G x := by unfold G; unfold s at hs; nlinarith [sq_nonneg x]
  exact ⟨hs,hf,hg,by unfold P; positivity⟩

theorem scaledR_factor (x : ℝ) : R₁ x = (1-x)^2 * scaledR x := by
  unfold R₁ scaledR
  poly_close

theorem scaledA_factor (x : ℝ) : A₁ x = (1-x)^2 * scaledA x := by
  unfold A₁ scaledA
  poly_close

private theorem f_product {t : ℝ} (ht : regular t) :
    let x := radialMap t
    f₁ t * f₂ t = x * (1-x) * Real.sqrt (F x * G x) / P x := by
  let x := radialMap t
  have hx : x ∈ Set.Ioo (0:ℝ) 1 := radial_interior ht
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
  have hs : 0 < F x * G x := mul_pos hf hg
  have hr : 0 < x * (1-x) * Real.sqrt (F x * G x) / P x := by positivity
  have hl := mul_pos (f₁_pos ht) (f₂_pos ht)
  apply (sq_eq_sq₀ hl.le hr.le).mp
  rw [mul_pow, f₁_sq ht, f₂_sq ht]
  change a x * b x = (x * (1-x) * Real.sqrt (F x * G x) / P x)^2
  rw [a, b, U, V, div_pow, mul_pow, Real.sq_sqrt hs.le]
  poly_close

theorem off_factor {t : ℝ} (ht : regular t) :
    off₁ t = (1 - radialMap t)^2 * scaledOff (radialMap t) := by
  rw [off₁_eq ht, f_product ht, C, c_factor, scaledOff]
  have hx := radial_interior ht
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos (radialMap t)
  field_simp

set_option maxHeartbeats 1300000 in
theorem scaled_det (x : ℝ) :
    scaledR x * scaledA x - scaledOff x ^ 2 =
      s x * H x / ((F x)^2 * (G x)^3 * (P x)^2) := by
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
  rw [scaledR, scaledA, scaledOff, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos hf hg).le]
  field_simp
  unfold offNumerator R H F G s
  poly_close

theorem scaled_det_pos (x : ℝ) : 0 < scaledR x * scaledA x - scaledOff x ^ 2 := by
  obtain ⟨hs,hf,hg,hp⟩ := radial_factors_pos x
  have hh : 0 < H x := by
    by_cases hx : x = 0
    · norm_num [hx,H]
    · unfold H
      positivity
  rw [scaled_det]
  positivity

theorem cost_cancel {k : ℝ} (hk : k ≠ 0) (R c A e g : ℝ) :
    cost (k^2 * R) (k^2 * c) (k^2 * A) (k*e) (k*g) = cost R c A e g := by
  unfold cost
  rw [← mul_div_mul_left (A * e^2 - 2*c*e*g + R*g^2) (R*A-c^2) (pow_ne_zero 4 hk)]
  congr 1 <;> poly_close

theorem first_scaled {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₁ t) (off₁ t) (ang₁ t) ((1-radialMap t)*e) ((1-radialMap t)*g) =
      scaledCost (radialMap t) e g := by
  have hy := sub_pos.mpr (radial_interior ht).2
  rw [rad₁_eq ht, ang₁_eq ht, off_factor ht, scaledR_factor, scaledA_factor]
  exact cost_cancel hy.ne' _ _ _ _ _

theorem reflected_cost {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₂ t) (off₂ t) (ang₂ t) e (-g) =
      cost (rad₁ (reflected t)) (off₁ (reflected t)) (ang₁ (reflected t)) e g := by
  rw [rad₂_eq ht, ang₂_eq, off₂_eq ht]
  unfold cost
  rw [neg_sq, neg_sq]
  poly_close

theorem second_scaled {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₂ t) (off₂ t) (ang₂ t) (radialMap t*e) (-(radialMap t*g)) =
      scaledCost (1-radialMap t) e g := by
  have hf := first_scaled (reflected_regular ht) e g
  have he : radialMap (reflected t) = 1 - radialMap t :=
    radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  rw [he, sub_sub_cancel] at hf
  rw [reflected_cost ht]
  exact hf

theorem jetQ_reflect {t : ℝ} (ht : regular t) (B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ E₁ G₂ E₂ G₁ = jetQ (reflected t) B₂ B₁ E₂ G₁ E₁ G₂ := by
  rw [jetQ, jetQ, reflected_cost ht, reflected_cost (reflected_regular ht), reflect_twice]
  ring

/-- Exact cancellation before any estimate. -/
theorem jetQ_factored {t : ℝ} (ht : regular t) (B₁ B₂ e₁ g₂ e₂ g₁ : ℝ) :
    jetQ t B₁ B₂ ((1-radialMap t)*e₁) ((1-radialMap t)*g₂)
      (radialMap t*e₂) (radialMap t*g₁) =
    scaledQ (radialMap t) B₁ B₂ e₁ g₂ e₂ g₁ := by
  rw [jetQ, first_scaled ht, second_scaled ht]
  rfl

theorem jetQ_scaled {t : ℝ} (ht : regular t) (B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ E₁ G₂ E₂ G₁ = scaledQ (radialMap t) B₁ B₂
      (E₁/(1-radialMap t)) (G₂/(1-radialMap t)) (E₂/radialMap t) (G₁/radialMap t) := by
  have hx := (radial_interior ht).1
  have hy := sub_pos.mpr (radial_interior ht).2
  rw [← jetQ_factored ht, mul_div_cancel₀ _ hy.ne', mul_div_cancel₀ _ hy.ne',
    mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne']

theorem continuous_scaledR : Continuous scaledR := by
  unfold scaledR
  apply Continuous.div
  · unfold R; fun_prop
  · unfold F P s; fun_prop
  · intro x
    obtain ⟨_,hf,_,hp⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledA : Continuous scaledA := by
  unfold scaledA
  apply Continuous.div
  · fun_prop
  · unfold F G; fun_prop
  · intro x
    obtain ⟨_,hf,hg,_⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledOff : Continuous scaledOff := by
  unfold scaledOff
  apply Continuous.div
  · unfold offNumerator F G s; fun_prop
  · unfold F G P s; fun_prop
  · intro x
    obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledCost {T : Type*} [TopologicalSpace T] {x e g : T → ℝ}
    (hx : Continuous x) (he : Continuous e) (hg : Continuous g) :
    Continuous (fun z => scaledCost (x z) (e z) (g z)) := by
  have hR := continuous_scaledR.comp hx
  have hA := continuous_scaledA.comp hx
  have hO := continuous_scaledOff.comp hx
  simp only [Function.comp_def] at hR hA hO
  unfold scaledCost cost
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => (scaled_det_pos (x z)).ne'

theorem uniform_cost (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x e g : ℝ, x ∈ Set.Icc (0:ℝ) 1 →
      |e| ≤ M → |g| ≤ M → |scaledCost x e g| ≤ C := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => scaledCost z.1 z.2.1 z.2.2) :=
    continuous_scaledCost continuous_fst continuous_snd.fst continuous_snd.snd
  have hD := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -M) (b := M)).prod (isCompact_Icc (a := -M) (b := M)))
  obtain ⟨C,hC⟩ := hD.bddAbove_image hc.abs.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x e g hx he hg
  exact (hC ⟨(x,e,g),⟨hx,abs_le.mp he,abs_le.mp hg⟩,rfl⟩).trans (le_max_right _ _)

theorem uniform_scaled (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x B₁ B₂ e₁ g₂ e₂ g₁ : ℝ, x ∈ Set.Icc (0:ℝ) 1 →
      |B₁| ≤ M → |B₂| ≤ M → |e₁| ≤ M → |g₂| ≤ M → |e₂| ≤ M → |g₁| ≤ M →
      |scaledQ x B₁ B₂ e₁ g₂ e₂ g₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_cost M
  refine ⟨2 * M^2 + 2*C, by positivity, ?_⟩
  intro x B₁ B₂ e₁ g₂ e₂ g₁ hx hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hy : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have h₁ : B₁^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb₁ 2
  have h₂ : B₂^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb₂ 2
  unfold scaledQ
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hc _ _ _ hx he₁ hg₂)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hc _ _ _ hy he₂ hg₁)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg B₁, sq_nonneg B₂]

theorem uniform (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      |E₁| ≤ M * (1-radialMap t) → |G₂| ≤ M * (1-radialMap t) →
      |E₂| ≤ M * radialMap t → |G₁| ≤ M * radialMap t →
      |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_scaled M
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hx := radial_interior ht
  have hy := sub_pos.mpr hx.2
  rw [jetQ_scaled ht]
  exact hc _ _ _ _ _ _ _ ⟨hx.1.le,hx.2.le⟩ hb₁ hb₂
    (by rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]; exact he₁)
    (by rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]; exact hg₂)
    (by rw [abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]; exact he₂)
    (by rw [abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]; exact hg₁)

/-- Comparison with the physical inward distance. The radial coordinate
has derivative (x²+(1−x)²)/2 between 1/4 and 1/2. -/
theorem radial_comparison {t : ℝ} (ht : regular t) :
    t ≤ 4 * radialMap t ∧ radialMap t ≤ t/2 := by
  have hsub : Set.Icc (0:ℝ) t ⊆ Set.uIcc (0:ℝ) Real.pi :=
    fun _ hy => Set.Icc_subset_uIcc ⟨hy.1,hy.2.trans ht.2.le⟩
  have hd : ∀ y ∈ Set.Ioo (0:ℝ) t,
      HasDerivAt radialMap (s (radialMap y)/2) y :=
    fun y hy => radial_deriv y (hsub ⟨hy.1.le,hy.2.le⟩)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope radialMap
    (fun y => s (radialMap y)/2) ht.1 (radial_cont.mono hsub) hd
  rw [radial_zero, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at he
  have hc := radial_closed (hsub ⟨hz.1.le,hz.2.le⟩)
  have h₁ : 1/2 ≤ s (radialMap z) := by
    unfold s
    nlinarith [sq_nonneg (2 * radialMap z - 1)]
  have h₂ : s (radialMap z) ≤ 1 := by
    unfold s
    nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right h₁ ht.1.le]
  · linarith only [he, mul_le_mul_of_nonneg_right h₂ ht.1.le]

/-- One constant for both ends when the input estimates use physical
inward distances t and π−t. -/
theorem uniform_time (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      |E₁| ≤ M * (Real.pi-t) → |G₂| ≤ M * (Real.pi-t) →
      |E₂| ≤ M * t → |G₁| ≤ M * t → |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform (4*M)
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hm := (abs_nonneg _).trans hb₁
  have hm' : M ≤ 4*M := by linarith
  have hl : M*t ≤ 4*M*radialMap t := by
    linarith only [mul_le_mul_of_nonneg_left (radial_comparison ht).1 hm]
  have hr : M*(Real.pi-t) ≤ 4*M*(1-radialMap t) := by
    have ht' := (radial_comparison (reflected_regular ht)).1
    unfold reflected at ht'
    rw [radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)] at ht'
    linarith only [mul_le_mul_of_nonneg_left ht' hm]
  exact hc _ _ _ _ _ _ _ ht (hb₁.trans hm') (hb₂.trans hm') (he₁.trans hr)
    (hg₂.trans hr) (he₂.trans hl) (hg₁.trans hl)

/-- Physical collars of width at most one. Only the singular pair must
have linear decay on the respective collar. -/
theorem uniform_collars (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      ((t ≤ 1 ∧ |E₁| ≤ M ∧ |G₂| ≤ M ∧ |E₂| ≤ M*t ∧ |G₁| ≤ M*t) ∨
       (Real.pi-t ≤ 1 ∧ |E₁| ≤ M*(Real.pi-t) ∧ |G₂| ≤ M*(Real.pi-t) ∧
         |E₂| ≤ M ∧ |G₁| ≤ M)) → |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_time M
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ h
  have hm := (abs_nonneg _).trans hb₁
  rcases h with ⟨hl,h₁,h₂,h₃,h₄⟩ | ⟨hr,h₁,h₂,h₃,h₄⟩
  · have hx : M ≤ M*(Real.pi-t) :=
      le_mul_of_one_le_right hm (by linarith [Real.pi_gt_three])
    exact hc _ _ _ _ _ _ _ ht hb₁ hb₂ (h₁.trans hx) (h₂.trans hx) h₃ h₄
  · have hx : M ≤ M*t := le_mul_of_one_le_right hm (by linarith [Real.pi_gt_three])
    exact hc _ _ _ _ _ _ _ ht hb₁ hb₂ h₁ h₂ (h₃.trans hx) (h₄.trans hx)

end Twisted.PolarCalculation

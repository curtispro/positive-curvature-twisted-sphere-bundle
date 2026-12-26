import StepKernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-!
# Real spin phase and the two boundary terms

On each individual round spin circle the deck transformation is translation
by π. Its odd functions have period 2π, and the quarter turn squares to
minus the identity. The real change of phase respects the integral pairing.
-/

namespace Twisted.Phase
open MeasureTheory Radial.Scaled

structure SpinOdd (u : ℝ → ℝ) : Prop where
  continuous : Continuous u
  anti : ∀ x, u (x + Real.pi) = -u x

def shift (t : ℝ) (u : ℝ → ℝ) (x : ℝ) := u (x + t)
def T (u : ℝ → ℝ) := shift (Real.pi/2) u
def S (u : ℝ → ℝ) (x : ℝ) := (T u x - u x) / Real.sqrt 2
def Sadj (u : ℝ → ℝ) (x : ℝ) := (-T u x - u x) / Real.sqrt 2

variable {u v w : ℝ → ℝ}

theorem SpinOdd.periodic (h : SpinOdd u) : Function.Periodic u (2*Real.pi) := by
  intro x
  rw [two_mul,← add_assoc,h.anti,h.anti,neg_neg]

theorem SpinOdd.translate (h : SpinOdd u) (t : ℝ) : SpinOdd (shift t u) := by
  refine ⟨h.continuous.comp (continuous_id.add continuous_const),?_⟩
  intro x
  unfold shift
  rw [add_right_comm,h.anti]

theorem SpinOdd.quarter (h : SpinOdd u) : SpinOdd (T u) := h.translate _

theorem SpinOdd.quarter_twice (h : SpinOdd u) (x : ℝ) : T (T u) x = -u x := by
  unfold T shift
  rw [add_assoc,add_halves,h.anti]

theorem SpinOdd.phase (h : SpinOdd u) : SpinOdd (S u) := by
  refine ⟨(h.quarter.continuous.sub h.continuous).div_const _,?_⟩
  intro x
  rw [S,S,h.quarter.anti,h.anti]
  ring

theorem SpinOdd.dual (h : SpinOdd u) : SpinOdd (Sadj u) := by
  refine ⟨(h.quarter.continuous.neg.sub h.continuous).div_const _,?_⟩
  intro x
  rw [Sadj,Sadj,h.quarter.anti,h.anti]
  ring

theorem spin_restriction {U : Label → ℝ} (hc : Continuous U)
    (ho : ∀ q r : Label, r.val = -q.val → U r = -U q) (q : Label) :
    SpinOdd (fun t => U (Hopf.spin t q)) := by
  have hp : Continuous (fun t : ℝ => (t,q)) := continuous_id.prodMk continuous_const
  have hs := Hopf.spin_continuous.comp hp
  simp only [Function.comp_def] at hs
  have h := hc.comp hs
  simp only [Function.comp_def] at h
  refine ⟨h,?_⟩
  intro x
  rw [add_comm x Real.pi,Hopf.spin_add]
  exact ho _ _ (Hopf.spin_half _)

def pairing (u v : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..(2*Real.pi), u x * v x

theorem pairing_shift (hu : SpinOdd u) (hv : SpinOdd v) (t : ℝ) :
    pairing (shift t u) (shift t v) = pairing u v := by
  have hp : Function.Periodic (fun x => u x * v x) (2*Real.pi) :=
    hu.periodic.mul hv.periodic
  unfold pairing shift
  rw [intervalIntegral.integral_comp_add_right (fun x => u x * v x) t,
    zero_add,add_comm (2*Real.pi) t,hp.intervalIntegral_add_eq t 0,zero_add]

private theorem pair_from_quarter {U V : ℝ → ℝ}
    (hu : SpinOdd u) (hv : SpinOdd v) (hU : SpinOdd U) (hV : SpinOdd V)
    (he : ∀ x, U x * V x + T U x * T V x = u x * v x + T u x * T v x) :
    pairing U V = pairing u v := by
  have hsum (a b : ℝ → ℝ) (ha : SpinOdd a) (hb : SpinOdd b) :
      (∫ x in (0:ℝ)..(2*Real.pi), a x * b x + T a x * T b x) =
      pairing a b + pairing a b := by
    rw [intervalIntegral.integral_add
      ((ha.continuous.mul hb.continuous).intervalIntegrable _ _)
      ((ha.quarter.continuous.mul hb.quarter.continuous).intervalIntegrable _ _)]
    exact congrArg (fun z => pairing a b + z) (pairing_shift ha hb (Real.pi/2))
  have h := hsum U V hU hV
  rw [funext he,hsum u v hu hv] at h
  linarith only [h]

private theorem S_quarter (h : SpinOdd u) (x : ℝ) :
    T (S u) x = (-u x - T u x)/Real.sqrt 2 := by
  change (T (T u) x - T u x) / Real.sqrt 2 = _
  rw [h.quarter_twice]

private theorem Sadj_quarter (h : SpinOdd u) (x : ℝ) :
    T (Sadj u) x = (u x - T u x)/Real.sqrt 2 := by
  change (-T (T u) x - T u x) / Real.sqrt 2 = _
  rw [h.quarter_twice,neg_neg]

theorem pairing_S (hu : SpinOdd u) (hv : SpinOdd v) : pairing (S u) (S v) = pairing u v := by
  apply pair_from_quarter hu hv hu.phase hv.phase
  intro x
  rw [S_quarter hu,S_quarter hv,S,S]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  poly_close

theorem pairing_Sadj (hu : SpinOdd u) (hv : SpinOdd v) :
    pairing (Sadj u) (Sadj v) = pairing u v := by
  apply pair_from_quarter hu hv hu.dual hv.dual
  intro x
  rw [Sadj_quarter hu,Sadj_quarter hv,Sadj,Sadj]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  poly_close

def boundary (u v w : ℝ → ℝ) : ℝ :=
  2 * (∫ x in (0:ℝ)..2*Real.pi, u x ^ 2 + 2 * v x * w x - v x ^ 2) / (2*Real.pi)

theorem boundary_pairing (hu : SpinOdd u) (hv : SpinOdd v) (hw : SpinOdd w) :
    boundary u v w =
      2 * (pairing u u + 2 * pairing v w - pairing v v) / (2*Real.pi) := by
  have h₁ := (hu.continuous.mul hu.continuous).intervalIntegrable
    (μ:=volume) 0 (2*Real.pi)
  have h₂ := ((hv.continuous.mul hw.continuous).intervalIntegrable
    (μ:=volume) 0 (2*Real.pi)).const_mul 2
  have h₃ := (hv.continuous.mul hv.continuous).intervalIntegrable
    (μ:=volume) 0 (2*Real.pi)
  simp only [boundary,pairing,sq,mul_assoc (2:ℝ) (v _),
    intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul]

theorem boundary_phase_shift (hu : SpinOdd u) (hv : SpinOdd v) (hw : SpinOdd w) (t : ℝ) :
    boundary (shift t (S u)) (shift t (Sadj v)) (shift t (Sadj w)) = boundary u v w := by
  rw [boundary_pairing (hu.phase.translate t) (hv.dual.translate t) (hw.dual.translate t),
    pairing_shift hu.phase hu.phase,pairing_shift hv.dual hw.dual,pairing_shift hv.dual hv.dual,
    pairing_S hu hu,pairing_Sadj hv hw,pairing_Sadj hv hv,boundary_pairing hu hv hw]

theorem boundary_phase (hu : SpinOdd u) (hv : SpinOdd v) (hw : SpinOdd w) :
    boundary (shift (Real.pi/4) (S u)) (shift (Real.pi/4) (Sadj v))
      (shift (Real.pi/4) (Sadj w)) = boundary u v w :=
  boundary_phase_shift hu hv hw _

theorem phase_cos (θ x : ℝ) :
    shift (Real.pi/4) (Sadj (fun t => Real.cos (t+θ))) x = Real.sin (x+θ) := by
  unfold shift Sadj T
  dsimp only [shift]
  rw [show x + Real.pi/4 + Real.pi/2 + θ = (x+θ + Real.pi/4) + Real.pi/2 by poly_close,
    show x + Real.pi/4 + θ = (x+θ) + Real.pi/4 by poly_close,
    Real.cos_add_pi_div_two,Real.sin_add (x+θ),Real.cos_add (x+θ),
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  poly_close

/-- The unique odd primitive. Evaluating the half-period integral avoids
choosing an arbitrary additive constant. -/
def Kinv (u : ℝ → ℝ) (x : ℝ) := -(∫ t in x..x+Real.pi, u t)/2

theorem Kinv_cos (θ x : ℝ) :
    Kinv (fun t => Real.cos (t+θ)) x = Real.sin (x+θ) := by
  rw [Kinv,intervalIntegral.integral_comp_add_right Real.cos θ,integral_cos,
    add_right_comm x Real.pi θ,Real.sin_add_pi]
  ring

theorem Kinv_sin (θ x : ℝ) :
    Kinv (fun t => Real.sin (t+θ)) x = -Real.cos (x+θ) := by
  rw [Kinv,intervalIntegral.integral_comp_add_right Real.sin θ,integral_sin,
    add_right_comm x Real.pi θ,Real.cos_add_pi]
  ring

def Y1 (y₂ : ℝ → ℝ) := shift (Real.pi/4) (Sadj y₂)
def c0 (y₁ : ℝ → ℝ) (x : ℝ) := -slope 0 * Kinv y₁ x
def dPi (y₂ : ℝ → ℝ) (x : ℝ) := slope 0 * Kinv y₂ x

variable {y₁ y₂ : ℝ → ℝ} {θ : ℝ}

theorem first_harmonic (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ)) :
    ∀ x, y₁ x = Real.sin (x+θ) := by
  rw [h₁,funext h₂]
  exact phase_cos θ

theorem slope_pairings (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ)) :
    pairing (c0 y₁) y₂ = slope 0 * Real.pi ∧ pairing (dPi y₂) y₁ = slope 0 * Real.pi := by
  rw [funext (first_harmonic h₁ h₂),funext h₂]
  constructor
  · calc
      _ = slope 0 * (∫ x in (0:ℝ)..2*Real.pi, Real.cos (x+θ)^2) := by
        rw [pairing,← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [c0]
        rw [Kinv_sin]
        poly_close
      _ = _ := by rw [Polar.cos_mass]
  · calc
      _ = slope 0 * (∫ x in (0:ℝ)..2*Real.pi, Real.sin (x+θ)^2) := by
        rw [pairing,← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [dPi]
        rw [Kinv_cos]
        poly_close
      _ = _ := by rw [Polar.sin_mass]

theorem slope_products (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ)) :
    16 * pairing (c0 y₁) y₂ / (2*Real.pi) = 8*slope 0 ∧
    -16 * pairing (dPi y₂) y₁ / (2*Real.pi) = -8*slope 0 := by
  obtain ⟨ha,hb⟩ := slope_pairings h₁ h₂
  rw [ha,hb]
  constructor <;> field_simp [Real.pi_ne_zero] <;> poly_close

theorem harmonic_derivatives (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ))
    (x : ℝ) : HasDerivAt y₁ (y₂ x) x ∧ HasDerivAt y₂ (-y₁ x) x := by
  rw [funext (first_harmonic h₁ h₂),funext h₂]
  have h := (hasDerivAt_id' x).add_const θ
  exact ⟨by simpa using h.sin, by simpa using h.cos⟩

/-- The actual left-end gauge coefficient on one orbit. -/
def a0 (u : ℝ → ℝ) (x : ℝ) := -Kinv (Kinv u) x / 2

open Hopf

def onCircle (F : Label → ℝ) (q : Label) (x : ℝ) := F (spin x q)
def endPlus (F : Label → ℝ) (q : Label) := (F (spin (Real.pi/2) q) - F q) / Real.sqrt 2
def endDual (F : Label → ℝ) (q : Label) := (-F (spin (Real.pi/2) q) - F q) / Real.sqrt 2

theorem endPlus_circle (F : Label → ℝ) (q : Label) :
    onCircle (endPlus F) q = S (onCircle F q) := by
  funext x
  unfold onCircle endPlus S T shift
  rw [← spin_add,add_comm]

theorem endDual_circle (F : Label → ℝ) (q : Label) :
    onCircle (endDual F) q = Sadj (onCircle F q) := by
  funext x
  unfold onCircle endDual Sadj T shift
  rw [← spin_add,add_comm]

/-- This specification is satisfied definitionally by right multiplication by exp(ti). -/
def SpinI (ψ : SpinFlow) : Prop := ∀ t q,
  (ψ t q).val = Real.cos t • q.val + Real.sin t • ![-q.val 1,q.val 0,q.val 3,-q.val 2]

variable {ψ : SpinFlow}

theorem SpinI.reverse (hi : SpinI ψ) (t : ℝ) (q : Label) :
    spin (Real.pi/2) (ψ t q) = ψ (-t) (spin (Real.pi/2) q) := by
  apply Subtype.ext
  rw [hi]
  change rotate (Real.pi/2) (ψ t q).val = _
  rw [hi]
  funext i
  fin_cases i <;> simp [spin, rotate, generator] <;> exact add_comm _ _

theorem SpinI.anticommute (hi : SpinI ψ) (q : Label) :
    (spin (Real.pi/2) (ψ (Real.pi/2) q)).val = -(ψ (Real.pi/2) (spin (Real.pi/2) q)).val := by
  rw [hi.reverse,hi,hi]
  simp

theorem Qi_endPlus (hi : SpinI ψ) {F : Label → ℝ}
    (ho : ∀ q r : Label, r.val = -q.val → F r = -F q) :
    (fun q => endPlus F (ψ (Real.pi/2) q)) =
      endDual (fun q => F (ψ (Real.pi/2) q)) := by
  funext q
  unfold endPlus endDual
  rw [ho _ _ (hi.anticommute q)]

theorem I_endPlus (hi : SpinI ψ) {F : Label → ℝ}
    (hd : ∀ q, DifferentiableAt ℝ (fun t => F (ψ t q)) 0) :
    along ψ (endPlus F) = endDual (along ψ F) := by
  funext q
  have h := (hd (spin (Real.pi/2) q)).hasDerivAt
  have h' := h.comp_of_eq (x := (0:ℝ)) (hasDerivAt_id' (0:ℝ)).neg (neg_zero).symm
  unfold along endDual endPlus
  simp_rw [hi.reverse]
  simpa only [Function.comp_def,mul_neg,mul_one,Pi.neg_apply] using
    ((h'.fun_sub (hd q).hasDerivAt).div_const (Real.sqrt 2)).deriv

end Twisted.Phase

/-!
# The round gauge of Sections 5 and 9

The arguments Fp and Y₁ are already in common labels. The profile c
contains its simple pole at the left end, and d the analogous one at
the right end. Only interior values are used for these two functions.
-/

namespace Twisted.Gauge9
open Kernel9 Filter Topology
open scoped ContDiff

def generatorJ (x : Atlas.X) : Atlas.X := ![-x 2,-x 3,x 0,x 1]

def rotateJ (u : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos u • x + Real.sin u • generatorJ x

theorem rotateJ_sq (u : ℝ) (x : Atlas.X) :
    (∑ i, rotateJ u x i ^ 2) = ∑ i, x i ^ 2 := by
  have h₁ : (rotateJ u x 0)^2 + (rotateJ u x 2)^2 = x 0^2 + x 2^2 := by
    simpa [rotateJ,generatorJ,sub_eq_add_neg] using Hopf.rotate_pair u (x 0) (x 2)
  have h₂ : (rotateJ u x 1)^2 + (rotateJ u x 3)^2 = x 1^2 + x 3^2 := by
    simpa [rotateJ,generatorJ,sub_eq_add_neg] using Hopf.rotate_pair u (x 1) (x 3)
  simp only [Fin.sum_univ_succ]
  change (rotateJ u x 0)^2 + ((rotateJ u x 1)^2 + ((rotateJ u x 2)^2 +
      ((rotateJ u x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [h₁,h₂]

def spinJ (u : ℝ) (q : Label) : Label := ⟨rotateJ u q.val,(rotateJ_sq u q.val).trans q.property⟩

def I (F : Label → ℝ) := along End8.spinI F
def J (F : Label → ℝ) := along spinJ F
def K (F : Label → ℝ) := along Hopf.spin F

def χ (t : ℝ) := Real.smoothTransition (2-4*t)
def z (t : ℝ) := Hopf.ρ t ^ 2
def f₁sq (t : ℝ) := Radial.Scaled.a (Radial.Scaled.radialMap t)
def f₂sq (t : ℝ) := f₁sq (Real.pi-t)

def g₁ (u : ℝ) := 3/4 - 1 / (4*(z u+4))
def g₂ (u : ℝ) := 1 + (z u)^2 / (4*z u+1)
def G₁ (t : ℝ) := -(Hopf.ρ t)⁻¹/2 + ∫ u in (0:ℝ)..t, g₁ u
def G₂ (t : ℝ) := ∫ u in (0:ℝ)..t, g₂ u

def A (Fm : Label → ℝ) (q : Label) : ℝ := -U Fm q / 2
def R (Fp : Label → ℝ) (q : Label) : ℝ := U Fp q / 2

def c₀ (Y₁ : Label → ℝ) (q : Label) : ℝ :=
  -Radial.Scaled.slope 0 * primitive Y₁ q
def dπ (Y₂ : Label → ℝ) (q : Label) : ℝ :=
  Radial.Scaled.slope 0 * primitive Y₂ q

def a (Fm Fp : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  -(deriv bMinus t * U Fm q + deriv bPlus t * U Fp q) / 2

def b (Fm Fp : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  (bMinus t * primitive Fm q + bPlus t * primitive Fp q) / 2

def c (Fm Fp Y₁ _Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  χ t * (-G₁ t * I (A Fm) q + c₀ Y₁ q) + χ (Real.pi-t) * G₂ (Real.pi-t) * I (R Fp) q

def d (Fm Fp _Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  χ t * (-G₂ t * J (A Fm) q) + χ (Real.pi-t) * (G₁ (Real.pi-t) * J (R Fp) q + dπ Y₂ q)

def TI (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  f₁sq t * deriv (fun u => c Fm Fp Y₁ Y₂ u q) t + I (a Fm Fp t) q

def TJ (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  f₂sq t * deriv (fun u => d Fm Fp Y₁ Y₂ u q) t + J (a Fm Fp t) q

def LKI (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  I (b Fm Fp t) q + f₁sq t * K (c Fm Fp Y₁ Y₂ t) q + 2*(1-f₁sq t)*d Fm Fp Y₁ Y₂ t q

def LKJ (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  J (b Fm Fp t) q + f₂sq t * K (d Fm Fp Y₁ Y₂ t) q - 2*(1-f₂sq t)*c Fm Fp Y₁ Y₂ t q

variable {t : ℝ}

theorem reflected_regular (ht : regular t) : regular (Real.pi-t) :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem z_pos (ht : regular t) : 0 < z t := sq_pos_of_pos (Hopf.ρ_pos ht)

theorem f₁sq_eq (ht : regular t) :
    f₁sq t = z t * (z t+4) / ((z t)^2 + 4*z t + 1) := by
  have hr := Hopf.ρ_pos ht
  have hx : Radial.Scaled.radialMap t = Hopf.ρ t / (1+Hopf.ρ t) := by
    have hc := Real.cos_pos_of_mem_Ioo (Hopf.half_mem ht)
    have hd := Radial.Scaled.radial_den (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
    apply (eq_div_iff (show 1+Hopf.ρ t ≠ 0 by positivity)).mpr
    rw [Radial.Scaled.radialMap, Hopf.ρ, Real.tan_eq_sin_div_cos]
    field_simp
    poly_close
  have he : 1 - Hopf.ρ t / (1+Hopf.ρ t) = 1 / (1+Hopf.ρ t) := by field_simp; poly_close
  rw [f₁sq,hx]
  unfold Radial.Scaled.a Radial.Scaled.U Radial.Scaled.F Radial.Scaled.P Radial.Scaled.s z
  rw [he]
  field_simp
  poly_close

theorem f₂sq_eq (ht : regular t) :
    f₂sq t = (4*z t+1) / ((z t)^2 + 4*z t + 1) := by
  have hz := z_pos ht
  have he : z (Real.pi-t) = (z t)⁻¹ := by rw [z,Hopf.ρ_reflect,inv_pow,z]
  rw [f₂sq,f₁sq_eq (reflected_regular ht),he]
  field_simp
  poly_close

theorem f₁sq_pos (ht : regular t) : 0 < f₁sq t := by
  have hz := z_pos ht
  rw [f₁sq_eq ht]
  positivity

theorem f₂sq_pos (ht : regular t) : 0 < f₂sq t :=
  f₁sq_pos (reflected_regular ht)

theorem f₂sq_reflect (t : ℝ) : f₂sq (Real.pi-t) = f₁sq t := by rw [f₂sq,sub_sub_cancel]

theorem z_continuous : ContinuousOn z (Set.Ioo (-Real.pi) Real.pi) := by
  intro y hy
  have hc := Real.cos_pos_of_mem_Ioo (x := y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact (((Real.hasDerivAt_tan hc.ne').continuousAt.comp
    (f := fun s => s/2) (continuousAt_id.div_const 2)).pow 2).continuousWithinAt

private theorem deriv_integral {g : ℝ → ℝ} (ht : regular t)
    (h : ContinuousOn g (Set.Ioo (-Real.pi) Real.pi)) :
    HasDerivAt (fun u => ∫ y in (0:ℝ)..u, g y) (g t) t := by
  have hs : Set.Icc 0 t ⊆ Set.Ioo (-Real.pi) Real.pi :=
    Set.Icc_subset_Ioo (neg_lt_zero.mpr Real.pi_pos) ht.2
  have hm : t ∈ Set.Ioo (-Real.pi) Real.pi := hs ⟨ht.1.le,le_rfl⟩
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (h.mono hs).intervalIntegrable_of_Icc ht.1.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo h t hm
  · exact h.continuousAt (isOpen_Ioo.mem_nhds hm)

theorem G₁_derivative (ht : regular t) : HasDerivAt G₁ (f₁sq t)⁻¹ t := by
  have hc : ContinuousOn g₁ (Set.Ioo (-Real.pi) Real.pi) := by
    unfold g₁
    refine continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (z_continuous.add continuousOn_const)) ?_)
    intro u _
    unfold z
    positivity
  have hp := Hopf.ρ_pos ht
  have hd := (((Hopf.ρ_hasDerivAt ht).inv hp.ne').neg.div_const 2).add (deriv_integral ht hc)
  apply hd.congr_deriv
  rw [f₁sq_eq ht]
  unfold g₁ Hopf.slope z
  field_simp
  poly_close

theorem G₂_derivative (ht : regular t) : HasDerivAt G₂ (f₂sq t)⁻¹ t := by
  have hc : ContinuousOn g₂ (Set.Ioo (-Real.pi) Real.pi) := by
    unfold g₂
    refine continuousOn_const.add ((z_continuous.pow 2).div
      ((continuousOn_const.mul z_continuous).add continuousOn_const) ?_)
    intro u _
    unfold z
    positivity
  apply (deriv_integral ht hc).congr_deriv
  rw [f₂sq_eq ht,g₂]
  have hz := z_pos ht
  field_simp
  poly_close

theorem χ_one (ht : t ≤ 1/4) : χ t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem χ_zero (ht : 1/2 ≤ t) : χ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

variable (Fm Fp Y₁ Y₂ : Label → ℝ)

theorem a_left (ht : t < 1/4) : a Fm Fp t = A Fm := by
  have hm : bMinus =ᶠ[𝓝 t] id := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact bMinus_left hy.le
  have hp : bPlus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact (left_profiles hy).2.1
  funext q
  simp only [a,A,hm.deriv_eq,hp.deriv_eq,deriv_id,deriv_const,one_mul,zero_mul,add_zero]

theorem a_right (ht : Real.pi-1/4 < t) : a Fm Fp t = R Fp := by
  have hm : bMinus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (right_profiles hy).1
  have hp : bPlus =ᶠ[𝓝 t] (fun y => Real.pi-y) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact bPlus_right hy.le
  funext q
  rw [a,hm.deriv_eq,hp.deriv_eq,deriv_const,((hasDerivAt_id' t).const_sub Real.pi).deriv,R]
  ring

theorem c_left (ht : t < 1/4) (q : Label) :
    c Fm Fp Y₁ Y₂ t q = -G₁ t * I (A Fm) q + c₀ Y₁ q := by
  simp only [c,χ_one ht.le,χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ Real.pi-t),
    one_mul,zero_mul,add_zero]

theorem d_left (ht : t < 1/4) (q : Label) :
    d Fm Fp Y₁ Y₂ t q = -G₂ t * J (A Fm) q := by
  simp only [d,χ_one ht.le,χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ Real.pi-t),
    one_mul,zero_mul,add_zero]

theorem c_right (ht : Real.pi-1/4 < t) (q : Label) :
    c Fm Fp Y₁ Y₂ t q = G₂ (Real.pi-t) * I (R Fp) q := by
  simp only [c,χ_one (by linarith : Real.pi-t ≤ 1/4),
    χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ t),one_mul,zero_mul,zero_add]

theorem d_right (ht : Real.pi-1/4 < t) (q : Label) :
    d Fm Fp Y₁ Y₂ t q = G₁ (Real.pi-t) * J (R Fp) q + dπ Y₂ q := by
  simp only [d,χ_one (by linarith : Real.pi-t ≤ 1/4),
    χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ t),one_mul,zero_mul,zero_add]

theorem left_collar (ht : regular t) (hl : t < 1/4) (q : Label) :
    TI Fm Fp Y₁ Y₂ t q = 0 ∧ TJ Fm Fp Y₁ Y₂ t q = 0 := by
  have hc : (fun u => c Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (-G₁) u * I (A Fm) q + c₀ Y₁ q) := by
    filter_upwards [Iio_mem_nhds hl] with u hu using c_left Fm Fp Y₁ Y₂ hu q
  have hd : (fun u => d Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (-G₂) u * J (A Fm) q) := by
    filter_upwards [Iio_mem_nhds hl] with u hu using d_left Fm Fp Y₁ Y₂ hu q
  constructor
  · rw [TI,a_left Fm Fp hl,hc.deriv_eq,
      (((G₁_derivative ht).neg.mul_const (I (A Fm) q)).add_const (c₀ Y₁ q)).deriv]
    field_simp [(f₁sq_pos ht).ne']
    poly_close
  · rw [TJ,a_left Fm Fp hl,hd.deriv_eq,((G₂_derivative ht).neg.mul_const (J (A Fm) q)).deriv]
    field_simp [(f₂sq_pos ht).ne']
    poly_close

theorem right_collar (ht : regular t) (hr : Real.pi-1/4 < t) (q : Label) :
    TI Fm Fp Y₁ Y₂ t q = 0 ∧ TJ Fm Fp Y₁ Y₂ t q = 0 := by
  have hc : (fun u => c Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (G₂ ∘ fun y => Real.pi-y) u * I (R Fp) q) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu using c_right Fm Fp Y₁ Y₂ hu q
  have hd : (fun u => d Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (G₁ ∘ fun y => Real.pi-y) u * J (R Fp) q + dπ Y₂ q) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu using d_right Fm Fp Y₁ Y₂ hu q
  have h₁ := (G₁_derivative (reflected_regular ht)).comp t
    (h := fun u : ℝ => Real.pi-u) ((hasDerivAt_id' t).const_sub Real.pi)
  have h₂ := (G₂_derivative (reflected_regular ht)).comp t
    (h := fun u : ℝ => Real.pi-u) ((hasDerivAt_id' t).const_sub Real.pi)
  constructor
  · rw [TI,a_right Fm Fp hr,hc.deriv_eq,(h₂.mul_const (I (R Fp) q)).deriv]
    simp only [f₂sq_reflect]
    field_simp [(f₁sq_pos ht).ne']
    poly_close
  · rw [TJ,a_right Fm Fp hr,hd.deriv_eq,((h₁.mul_const (J (R Fp) q)).add_const (dπ Y₂ q)).deriv]
    have he : f₁sq (Real.pi-t) = f₂sq t := rfl
    rw [he]
    field_simp [(f₂sq_pos ht).ne']
    poly_close

/-- The gauge in the flat plane removes all three of its entries. -/
theorem TT (t : ℝ) (q : Label) :
    2 * deriv (fun u => a Fm Fp u q) t = kTT Fm Fp t q := by
  have hm := (contDiff_infty_iff_deriv.mp bMinus_smooth).2.differentiable (by simp) t
  have hp := (contDiff_infty_iff_deriv.mp bPlus_smooth).2.differentiable (by simp) t
  have hd := (((hm.hasDerivAt.mul_const (U Fm q)).fun_add
    (hp.hasDerivAt.mul_const (U Fp q))).neg.div_const 2).deriv
  change deriv (fun u => a Fm Fp u q) t = _ at hd
  rw [hd, kTT, secondD, secondD]
  poly_close

theorem TK (hm : Continuous Fm) (hom : Kernel9.Odd Fm)
    (hp : Continuous Fp) (hop : Kernel9.Odd Fp) (t : ℝ) (q : Label) :
    deriv (fun u => b Fm Fp u q) t + K (a Fm Fp t) q = 0 := by
  have hd := (((bMinus_smooth.differentiable (by simp) t).hasDerivAt.mul_const
    (primitive Fm q)).fun_add
    ((bPlus_smooth.differentiable (by simp) t).hasDerivAt.mul_const
    (primitive Fp q))).div_const 2
  have he := ((((U_hasDerivAt hm hom q 0).const_mul (deriv bMinus t)).fun_add
    ((U_hasDerivAt hp hop q 0).const_mul (deriv bPlus t))).neg.div_const 2).deriv
  have hd := hd.deriv
  change deriv (fun u => b Fm Fp u q) t = _ at hd
  change K (a Fm Fp t) q = _ at he
  rw [hd, he, Hopf.spin_zero]
  poly_close

theorem KK (hm : Continuous Fm) (hom : Kernel9.Odd Fm)
    (hp : Continuous Fp) (hop : Kernel9.Odd Fp) (t : ℝ) (q : Label) :
    2 * K (b Fm Fp t) q = kXX Fm Fp t q := by
  have he := ((((primitive_hasDerivAt hm hom q 0).const_mul (bMinus t)).fun_add
    ((primitive_hasDerivAt hp hop q 0).const_mul (bPlus t))).div_const 2).deriv
  change K (b Fm Fp t) q = _ at he
  rw [he, Hopf.spin_zero, kXX]
  ring

end Twisted.Gauge9

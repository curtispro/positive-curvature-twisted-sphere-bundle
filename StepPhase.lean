import Section6

/-!
# Real spin phase and the two boundary terms

On each individual round spin circle the deck transformation is translation
by π. Its odd functions have period 2π, and the quarter turn squares to
minus the identity. The real change of phase respects the integral pairing.
-/

noncomputable section
set_option autoImplicit false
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
  ring

theorem pairing_Sadj (hu : SpinOdd u) (hv : SpinOdd v) :
    pairing (Sadj u) (Sadj v) = pairing u v := by
  apply pair_from_quarter hu hv hu.dual hv.dual
  intro x
  rw [Sadj_quarter hu,Sadj_quarter hv,Sadj,Sadj]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem S_Sadj (hu : SpinOdd u) : S (Sadj u) = u := by
  funext x
  rw [S,Sadj_quarter hu,Sadj]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem Sadj_S (hu : SpinOdd u) : Sadj (S u) = u := by
  funext x
  rw [Sadj,S_quarter hu,S]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem adjoint (hu : SpinOdd u) (hv : SpinOdd v) : pairing (S u) v = pairing u (Sadj v) := by
  simpa only [S_Sadj hv] using pairing_S hu hv.dual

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
  rw [show x + Real.pi/4 + Real.pi/2 + θ = (x+θ + Real.pi/4) + Real.pi/2 by ring,
    show x + Real.pi/4 + θ = (x+θ) + Real.pi/4 by ring,
    Real.cos_add_pi_div_two,Real.sin_add (x+θ),Real.cos_add (x+θ),
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring

/-- The unique odd primitive. Evaluating the half-period integral avoids
choosing an arbitrary additive constant. -/
def Kinv (u : ℝ → ℝ) (x : ℝ) := -(∫ t in x..x+Real.pi, u t)/2

theorem SpinOdd.primitive (hu : SpinOdd u) (x : ℝ) : HasDerivAt (Kinv u) (u x) x := by
  let H := fun t : ℝ => ∫ y in (0:ℝ)..t, u y
  have heq : Kinv u = fun t => -(H (t+Real.pi) - H t)/2 := by
    funext t
    unfold H Kinv
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hu.continuous.intervalIntegrable (μ:=volume) 0 t)
      (hu.continuous.intervalIntegrable t (t+Real.pi))
    rw [← h, add_sub_cancel_left]
  rw [heq]
  have h₁ : HasDerivAt H (u x) x := (hu.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hplus : HasDerivAt H (u (x+Real.pi)) (x+Real.pi) :=
    (hu.continuous.integral_hasStrictDerivAt 0 (x+Real.pi)).hasDerivAt
  have h₂ := hplus.comp x ((hasDerivAt_id' x).add_const Real.pi)
  simp only [Function.comp_def] at h₂
  have h := ((h₂.fun_sub h₁).neg).div_const 2
  rw [show -(u (x+Real.pi) * 1 - u x)/2 = u x by rw [hu.anti]; ring] at h
  exact h

theorem SpinOdd.inverse (hu : SpinOdd u) : SpinOdd (Kinv u) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (hu.primitive x).continuousAt),?_⟩
  intro x
  unfold Kinv
  rw [← intervalIntegral.integral_comp_add_right (a:=x) (b:=x+Real.pi) u Real.pi]
  simp_rw [hu.anti]
  rw [intervalIntegral.integral_neg]
  ring

theorem SpinOdd.inverse_deriv (hu : SpinOdd u) (hd : Differentiable ℝ u)
    (hc : Continuous (deriv u)) : Kinv (deriv u) = u := by
  funext x
  rw [Kinv,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hd t).hasDerivAt) (hc.intervalIntegrable _ _),hu.anti]
  ring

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
        ring
      _ = _ := by rw [Polar.cos_mass]
  · calc
      _ = slope 0 * (∫ x in (0:ℝ)..2*Real.pi, Real.sin (x+θ)^2) := by
        rw [pairing,← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [dPi]
        rw [Kinv_cos]
        ring
      _ = _ := by rw [Polar.sin_mass]

theorem slope_products (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ)) :
    16 * pairing (c0 y₁) y₂ / (2*Real.pi) = 8*slope 0 ∧
    -16 * pairing (dPi y₂) y₁ / (2*Real.pi) = -8*slope 0 := by
  obtain ⟨ha,hb⟩ := slope_pairings h₁ h₂
  rw [ha,hb]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

theorem slope_values (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ)) :
    16 * pairing (c0 y₁) y₂ / (2*Real.pi) = -144/5 ∧
    -16 * pairing (dPi y₂) y₁ / (2*Real.pi) = 144/5 := by
  obtain ⟨ha,hb⟩ := slope_products h₁ h₂
  rw [ha,hb,slope_left]
  norm_num

theorem gaugeAt_of_phase {d₀ : Data} {A : FieldOnCylinder} {q : Label} {D : ℝ → ℝ}
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..(2*Real.pi), d₀.Q t (d₀.b.φ s q)) / (2*Real.pi) =
        A t q + deriv (deriv D) t / 4)
    (hu : SpinOdd u) (hv : SpinOdd v) (hw : SpinOdd w)
    (hzero : D 0 = boundary u v w)
    (hpi : D Real.pi = boundary (shift (Real.pi/4) (S u))
      (shift (Real.pi/4) (Sadj v)) (shift (Real.pi/4) (Sadj w)))
    (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ))
    (hl : deriv D 0 = 16 * pairing (c0 y₁) y₂ / (2*Real.pi))
    (hr : deriv D Real.pi = -16 * pairing (dPi y₂) y₁ / (2*Real.pi)) :
    Polar.GaugeAt d₀ A q := by
  obtain ⟨ha,hb⟩ := slope_products h₁ h₂
  exact ⟨D,hD,hmean,hpi.trans ((boundary_phase hu hv hw).trans hzero.symm),
    hl.trans ha,hr.trans hb⟩

theorem harmonic_derivatives (h₁ : y₁ = Y1 y₂) (h₂ : ∀ x, y₂ x = Real.cos (x+θ))
    (x : ℝ) : HasDerivAt y₁ (y₂ x) x ∧ HasDerivAt y₂ (-y₁ x) x := by
  rw [funext (first_harmonic h₁ h₂),funext h₂]
  have h := (hasDerivAt_id' x).add_const θ
  exact ⟨by simpa using h.sin, by simpa using h.cos⟩

theorem deriv_shift (hu : Differentiable ℝ u) (t : ℝ) :
    deriv (shift t u) = shift t (deriv u) := by
  funext x
  have h := (hu (x+t)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const t)
  simpa [shift,Function.comp_def] using h.deriv

theorem deriv_S (hu : Differentiable ℝ u) :
    deriv (S u) = S (deriv u) := by
  funext x
  have h := (hu (x+Real.pi/2)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (Real.pi/2))
  simpa only [Function.comp_def,mul_one] using
    ((h.fun_sub (hu x).hasDerivAt).div_const (Real.sqrt 2)).deriv

theorem deriv_Sadj (hu : Differentiable ℝ u) :
    deriv (Sadj u) = Sadj (deriv u) := by
  funext x
  have h := (hu (x+Real.pi/2)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (Real.pi/2))
  simpa only [Function.comp_def,mul_one] using
    ((h.neg.fun_sub (hu x).hasDerivAt).div_const (Real.sqrt 2)).deriv

theorem Kinv_shift (u : ℝ → ℝ) (t : ℝ) :
    Kinv (shift t u) = shift t (Kinv u) := by
  funext x
  unfold shift Kinv
  rw [intervalIntegral.integral_comp_add_right u t,add_right_comm x Real.pi t]

theorem Kinv_S (hu : SpinOdd u) : Kinv (S u) = S (Kinv u) := by
  funext x
  unfold S T
  rw [← Kinv_shift]
  unfold Kinv
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hu.translate (Real.pi/2)).continuous.intervalIntegrable _ _) (hu.continuous.intervalIntegrable _ _)]
  ring

theorem Kinv_Sadj (hu : SpinOdd u) : Kinv (Sadj u) = Sadj (Kinv u) := by
  funext x
  unfold Sadj T
  rw [← Kinv_shift]
  unfold Kinv
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hu.translate (Real.pi/2)).continuous.neg.intervalIntegrable _ _) (hu.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_neg]
  ring

/-- The actual left-end gauge coefficient on one orbit. -/
def a0 (u : ℝ → ℝ) (x : ℝ) := -Kinv (Kinv u) x / 2

theorem a0_S (hu : SpinOdd u) : a0 (S u) = S (a0 u) := by
  funext x
  simp only [a0,Kinv_S hu,Kinv_S hu.inverse,S,T,shift]
  ring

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
end

import StepPhase
import StepPolar
import StepLevels

/-!
# Both normalized moments of the circular model

The two tilt variables are evaluated on the Fourier series of Section 8.
The spin derivative and the integral in the angular variable are taken
before either radial moment is formed. The last term is the explicit
boundary correction of Section 5. No curvature or gauge identity is assumed.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.ModelMoments
open MeasureTheory Level8 Phase PolarCalculation Radial.Scaled

def flow₁ (o : Orbit) (φ x s : ℝ) := Y₁ o φ (x+s)
def flow₂ (o : Orbit) (φ x s : ℝ) := Y₂ o φ (x+s)

theorem phase (o : Orbit) (φ x : ℝ) : flow₁ o φ x = Y1 (flow₂ o φ x) := by
  funext s
  simp only [flow₁,Y₁,Y1,shift,Sadj,T,flow₂,add_assoc]

theorem derivatives (o : Orbit) (φ x s : ℝ) :
    HasDerivAt (flow₁ o φ x) (flow₂ o φ x s) s ∧
    HasDerivAt (flow₂ o φ x) (-flow₁ o φ x s) s :=
  harmonic_derivatives (phase o φ x) (Y₂_flow o φ x) s

def density (o : Orbit) (φ x s t : ℝ) :=
  spinQ (w₁ ∘ flow₁ o φ x) (w₂ ∘ flow₂ o φ x) s t

theorem density_eq (o : Orbit) (φ x s : ℝ) {t : ℝ} (ht : regular t) :
    density o φ x s t = Qw t (flow₁ o φ x s) (flow₂ o φ x s) :=
  spinQ_eq ht (derivatives o φ x s).1 (derivatives o φ x s).2

theorem density_formula (o : Orbit) (φ x s : ℝ) {t : ℝ} (ht : regular t) :
    density o φ x s t = radialH t * Real.sin (s+θ o φ x)^2 +
      radialH (Real.pi-t) * Real.cos (s+θ o φ x)^2 := by
  rw [density_eq o φ x s ht, pointwise t ht,flow₁,flow₂,Y₁_flow,Y₂_flow]

def average (o : Orbit) (φ x t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, density o φ x s t) / (2*Real.pi)

theorem average_eq (o : Orbit) (φ x : ℝ) {t : ℝ} (ht : regular t) :
    average o φ x t = Polar.mean radialH t := by
  have hs : IntervalIntegrable (fun s => radialH t * Real.sin (s+θ o φ x)^2)
      volume 0 (2*Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hc : IntervalIntegrable (fun s => radialH (Real.pi-t) * Real.cos (s+θ o φ x)^2)
      volume 0 (2*Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [average,funext (fun s => density_formula o φ x s ht),intervalIntegral.integral_add hs hc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    Polar.sin_mass,Polar.cos_mass,Polar.mean]
  field_simp [Real.pi_ne_zero]

theorem ae_regular : ∀ᵐ t ∂volume.restrict (Set.uIoc (0:ℝ) Real.pi), regular t := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with t h ht
  rw [Set.uIoc_of_le Real.pi_pos.le] at ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 h⟩

theorem average_int (o : Orbit) (φ x : ℝ) :
    IntervalIntegrable (average o φ x) volume 0 Real.pi := by
  apply (Polar.mean_int radialH_int).congr_ae
  filter_upwards [ae_regular] with t ht using (average_eq o φ x ht).symm

theorem average_mass (o : Orbit) (φ x : ℝ) (i : Side) :
    radialMass i (average o φ x) = radialMass i (Polar.mean radialH) := by
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_regular] with t ht
  rw [average_eq o φ x ht]

def rightBoundary (u v w : ℝ → ℝ) :=
  boundary (shift (Real.pi/4) (S u)) (shift (Real.pi/4) (Sadj v))
    (shift (Real.pi/4) (Sadj w))

/-- The two signed corrections, including the difference of the endpoint values. -/
def edge (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) : Side → ℝ
  | .minus => -4 * pairing (c0 (flow₁ o φ x)) (flow₂ o φ x) / (2*Real.pi) +
      (rightBoundary u v w - boundary u v w) / (4*Real.pi)
  | .plus => -4 * pairing (dPi (flow₂ o φ x)) (flow₁ o φ x) / (2*Real.pi) +
      (boundary u v w - rightBoundary u v w) / (4*Real.pi)

def value (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) (i : Side) :=
  radialMass i (average o φ x) + edge o φ x u v w i

variable {u v w : ℝ → ℝ}

theorem edge_eq (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : edge o φ x u v w i = 36/5 := by
  obtain ⟨hl,hr⟩ := slope_products (phase o φ x) (Y₂_flow o φ x)
  rw [slope_left] at hl hr
  cases i <;> simp only [edge,rightBoundary,boundary_phase hu hv hw,sub_self,zero_div,add_zero]
  · linear_combination (-1/4) * hl
  · linear_combination (1/4) * hr

theorem exact_value (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : value o φ x u v w i = Radial.referenceJ / 2 := by
  rw [value,edge_eq o φ x hu hv hw i,average_mass,add_comm,Polar.exact_reference]

theorem gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : 111/200 < value o φ x u v w i := by
  rw [exact_value o φ x hu hv hw i]
  linarith only [Radial.certified_reference_gain]

theorem special_gain {q : Label} (hq : special q) :
    ∃ o φ x, Euler o q φ x ∧ ∀ u v w, SpinOdd u → SpinOdd v → SpinOdd w →
      ∀ i, 111/200 < value o φ x u v w i := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  exact ⟨o,φ,x,he,fun _ _ _ => gain o φ x⟩

/-- Arbitrary integrable perturbations of the spin mean on the two collars. -/
def perturbed (o : Orbit) (φ x : ℝ) (u v w e : ℝ → ℝ) (i : Side) :=
  radialMass i (fun t => average o φ x t + e t) + edge o φ x u v w i

structure Collar (e : ℝ → ℝ) (a C : ℝ) : Prop where
  integrable : IntervalIntegrable e volume 0 Real.pi
  width : 0 < a
  separate : a ≤ Real.pi-a
  vanish : ∀ t ∈ Set.Icc a (Real.pi-a), e t = 0
  bound : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |e t| ≤ C

variable {e : ℝ → ℝ} {a C : ℝ}

theorem perturbation_cost (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ)
    (he : Collar e a C) (i : Side) :
    |perturbed o φ x u v w e i - value o φ x u v w i| ≤ 2*a*C := by
  have hm : radialMass i (fun t => average o φ x t + e t) =
      radialMass i (fun t => Polar.mean radialH t + e t) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_regular] with t ht
    rw [average_eq o φ x ht]
  rw [perturbed,value,add_sub_add_right_eq_sub,hm,average_mass]
  refine Polar.collar_error radialH_int ((Polar.mean_int radialH_int).add he.integrable)
    he.width he.separate ?_ ?_ i
  · intro t ht
    rw [he.vanish t ht,add_zero]
  · intro t ht
    rw [add_sub_cancel_left]
    exact he.bound t ht

theorem perturbed_gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (he : Collar e a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < perturbed o φ x u v w e i := by
  have hl := (abs_le.mp (perturbation_cost o φ x u v w he i)).1
  linarith only [hl,hcost,gain o φ x hu hv hw i]

theorem special_perturbed_gain {q : Label} (hq : special q) :
    ∃ o φ x, Euler o q φ x ∧ ∀ u v w, SpinOdd u → SpinOdd v → SpinOdd w →
      ∀ (e : ℝ → ℝ) (a C : ℝ), Collar e a C → 2*a*C < 11/200 →
        ∀ i, 1/2 < perturbed o φ x u v w e i := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  exact ⟨o,φ,x,he,fun _ _ _ hu hv hw _ _ _ => perturbed_gain o φ x hu hv hw⟩

/-- The error now depends on both radial time and spin. No harmonic
decomposition of the error is necessary. -/
def spinMean (E : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, E t s) / (2*Real.pi)

structure SpinCollar (E : ℝ → ℝ → ℝ) (a C : ℝ) : Prop where
  angular : ∀ t, regular t → IntervalIntegrable (E t) volume 0 (2*Real.pi)
  radial : IntervalIntegrable (spinMean E) volume 0 Real.pi
  width : 0 < a
  separate : a ≤ Real.pi-a
  vanish : ∀ t ∈ Set.Icc a (Real.pi-a), ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), E t s = 0
  bound : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |E t s| ≤ C

variable {E : ℝ → ℝ → ℝ}

theorem SpinCollar.of_continuous (hc : Continuous (fun p : ℝ × ℝ => E p.1 p.2))
    (ha : 0 < a) (hb : a ≤ Real.pi-a)
    (hz : ∀ t ∈ Set.Icc a (Real.pi-a), ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), E t s = 0)
    (hC : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |E t s| ≤ C) :
    SpinCollar E a C := by
  refine ⟨?_,?_,ha,hb,hz,hC⟩
  · intro t _
    have h : Continuous (E t) := hc.comp (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable _ _
  · have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=E) hc 0 (2*Real.pi)
    exact (h.div_const _).intervalIntegrable _ _

theorem SpinCollar.mean_collar (he : SpinCollar E a C) : Collar (spinMean E) a C := by
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨he.radial,he.width,he.separate,?_,?_⟩
  · intro t ht
    have h₀ : (∫ s in (0:ℝ)..2*Real.pi, E t s) = ∫ _s in (0:ℝ)..2*Real.pi, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hp.le]
      exact he.vanish t ht
    simp only [spinMean,h₀,intervalIntegral.integral_zero,zero_div]
  · intro t ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=2*Real.pi) (f:=E t) (C:=C) (by
        intro s hs
        rw [Set.uIoc_of_le hp.le] at hs
        rw [Real.norm_eq_abs]
        exact he.bound t ht s ⟨hs.1.le,hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero,abs_of_pos hp] at h
    rw [spinMean, abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr h

def corrected (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (i : Side) :=
  radialMass i (spinMean (fun t s => density o φ x s t + E t s)) + edge o φ x u v w i

theorem corrected_eq (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ)
    (he : SpinCollar E a C) (i : Side) :
    corrected o φ x u v w E i = perturbed o φ x u v w (spinMean E) i := by
  unfold corrected perturbed
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_regular] with t ht
  have hi : IntervalIntegrable (fun s => density o φ x s t) volume 0 (2*Real.pi) := by
    rw [funext (fun s => density_formula o φ x s ht)]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [spinMean,intervalIntegral.integral_add hi (he.angular t ht), add_div]
  rfl

theorem corrected_cost (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (he : SpinCollar E a C) (i : Side) :
    |corrected o φ x u v w E i - Radial.referenceJ / 2| ≤ 2*a*C := by
  rw [corrected_eq o φ x u v w he i,← exact_value o φ x hu hv hw i]
  exact perturbation_cost o φ x u v w he.mean_collar i

theorem corrected_gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (he : SpinCollar E a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < corrected o φ x u v w E i := by
  rw [corrected_eq o φ x u v w he i]
  exact perturbed_gain o φ x hu hv hw he.mean_collar hcost i

theorem special_corrected_gain {q : Label} (hq : special q) :
    ∃ o φ x, Euler o q φ x ∧ ∀ u v w, SpinOdd u → SpinOdd v → SpinOdd w →
      ∀ (E : ℝ → ℝ → ℝ) (a C : ℝ), SpinCollar E a C → 2*a*C < 11/200 →
        ∀ i, 1/2 < corrected o φ x u v w E i := by
  obtain ⟨o,φ,x,he⟩ := euler_of_special hq
  exact ⟨o,φ,x,he,fun _ _ _ hu hv hw _ _ _ => corrected_gain o φ x hu hv hw⟩

end Twisted.ModelMoments
end

import Twisted

noncomputable section
/-!
# The radial substitution in Section 6

The inverse-block expression is evaluated on the physical interval [0,π].
We use the continuous rational representative to justify the substitution,
then discard the endpoints by almost-everywhere equality.
-/

set_option autoImplicit false
namespace Twisted.Radial.Scaled
open MeasureTheory

def radialMap (t : ℝ) : ℝ := Real.sin (t/2) / (Real.sin (t/2)+Real.cos (t/2))

theorem radial_zero : radialMap 0 = 0 := by simp [radialMap]
theorem radial_pi : radialMap Real.pi = 1 := by simp [radialMap]

theorem radial_den {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    0 < Real.sin (t/2) + Real.cos (t/2) := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  rcases ht.1.eq_or_lt with he | he
  · simp [← he]
  rcases ht.2.eq_or_lt with hf | hf
  · simp [hf]
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos he) (by linarith [Real.pi_pos, hf])
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [he, Real.pi_pos], by linarith [hf]⟩
  exact add_pos hs hc

theorem radial_reflection {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    radialMap (Real.pi - t) = 1 - radialMap t := by
  have h := radial_den ht
  unfold radialMap
  rw [sub_div, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    add_comm (Real.cos (t/2))]
  field_simp
  poly_close

theorem radial_interior {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) :
    radialMap t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi
    (half_pos ht.1) (by linarith [ht.2, Real.pi_pos])
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  unfold radialMap
  exact ⟨div_pos hs (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem radial_closed {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    radialMap t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, radial_zero]
  rcases ht.2.eq_or_lt with k | k
  · simp [k, radial_pi]
  exact Set.Ioo_subset_Icc_self (radial_interior ⟨h,k⟩)

/-- The squared first orbit coefficient in normalized radial time. -/
theorem orbit_a (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    a (radialMap t) = 1 - Real.cos (t/2)^4 / (1 + Real.sin t ^ 2 / 2) := by
  have hd := radial_den ht
  have h1 : 1 - radialMap t = Real.cos (t/2) / (Real.sin (t/2) + Real.cos (t/2)) := by
    unfold radialMap
    field_simp
    poly_close
  have hs : s (radialMap t) = 1 / (Real.sin (t/2)+Real.cos (t/2))^2 := by
    unfold s
    rw [h1]
    unfold radialMap
    field_simp
    exact Real.sin_sq_add_cos_sq (t/2)
  have hp : P (radialMap t) = (1 + Real.sin t ^ 2 / 2) / (Real.sin (t/2)+Real.cos (t/2))^4 := by
    have hsin : Real.sin t = 2*Real.sin (t/2)*Real.cos (t/2) := by
      simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (t/2)
    unfold P
    rw [hs, h1, hsin]
    unfold radialMap
    field_simp
  have hu (x : ℝ) : U x = P x - (1-x)^4 := by
    unfold U F P s
    poly_close
  unfold a
  rw [hu, hp, h1]
  have hpos : 0 < 1 + Real.sin t ^ 2 / 2 := by positivity
  field_simp

/-- The second squared coefficient is the reflection of the first. -/
theorem orbit_b (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    b (radialMap t) = a (radialMap (Real.pi-t)) := by
  rw [radial_reflection ht]
  unfold b a U V G F P s
  poly_close

theorem radial_deriv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    HasDerivAt radialMap (s (radialMap t)/2) t := by
  have h := radial_den ht
  have hd := (hasDerivAt_id' t).div_const 2
  have he := hd.sin.div (hd.sin.add hd.cos) h.ne'
  apply he.congr_deriv
  unfold s radialMap
  simp only [Pi.add_apply]
  field_simp
  poly_close

/-- The operator dot agrees with ordinary time differentiation after
the radial change of variable. -/
theorem dot_radial {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f (radialMap t)) :
    HasDerivAt (f ∘ radialMap) (dot f (radialMap t)) t :=
  (hf.hasDerivAt.comp t (radial_deriv t ht)).congr_deriv (mul_comm _ _)

theorem radial_cont : ContinuousOn radialMap (Set.uIcc (0 : ℝ) Real.pi) :=
  fun t ht => (radial_deriv t ht).continuousAt.continuousWithinAt

theorem speed_cont :
    ContinuousOn (fun t => s (radialMap t)/2) (Set.uIcc (0 : ℝ) Real.pi) := by
  have hc := radial_cont
  unfold s
  fun_prop

theorem density_cont :
    ContinuousOn referenceDensity (radialMap '' Set.uIcc (0 : ℝ) Real.pi) := by
  apply ContinuousOn.mono (s := Set.Icc (0 : ℝ) 1)
  · exact (CellProof.horner_cont numCoeffs).continuousOn.div₀
      (CellProof.horner_cont denCoeffs).continuousOn
      (fun x hx => (CellProof.den_pos x hx.1 hx.2).ne')
  · rintro _ ⟨t,ht,rfl⟩
    exact radial_closed ht

/-- The speed factor cancels the Jacobian of orbitDensity. -/
def radialH (t : ℝ) : ℝ := orbitDensity (radialMap t) * (s (radialMap t)/2)

theorem radialH_ae :
    (fun t => (referenceDensity ∘ radialMap) t * (s (radialMap t)/2)) =ᵐ[
      volume.restrict (Set.uIoc (0 : ℝ) Real.pi)] radialH := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with x hne hx
  rw [Set.uIoc_of_le Real.pi_pos.le] at hx
  unfold radialH
  rw [orbit_identity _ (radial_interior ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)]
  rfl

theorem radialH_int : IntervalIntegrable radialH volume 0 Real.pi := by
  have hc := density_cont.comp radial_cont (Set.mapsTo_image radialMap _)
  exact ((hc.mul speed_cont).intervalIntegrable).congr_ae radialH_ae

theorem time_integral :
    (∫ t in (0 : ℝ)..Real.pi, radialH t) = ∫ x in (0 : ℝ)..1, referenceDensity x := by
  have he := intervalIntegral.integral_comp_mul_deriv' (f := radialMap)
    (f' := fun t => s (radialMap t)/2) radial_deriv speed_cont density_cont
  rw [radial_zero, radial_pi] at he
  exact (intervalIntegral.integral_congr_ae_restrict radialH_ae.symm).trans he

theorem J_time : referenceJ = 72/5 + ∫ t in (0:ℝ)..Real.pi, radialH t := by
  rw [time_integral, referenceJ_integral]

end Twisted.Radial.Scaled

set_option autoImplicit false
namespace Twisted.Radial.Scaled

/-- The first derivative numerator with its zero at the pole removed. -/
def divided (x : ℝ) := (-72) - 27*x - 114*x^2 + 9637*x^3 - 47324*x^4 + 110180*x^5 -
  148200*x^6 + 118410*x^7 - 52380*x^8 + 9900*x^9

def slope (t : ℝ) :=
  let x := radialMap t
  divided x / (10 * Real.sqrt (F x / P x))

theorem slope_left : slope 0 = -18/5 := by
  norm_num [slope, radial_zero, divided, F, P, s, show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]

end Twisted.Radial.Scaled

/-!
# Polarization, reflection and collar errors in Section 6

The normalization is |A| = 1. The radial density H and its reflection
carry equal amplitudes after the circular mean. The collar hypothesis
bounds actual changes of that mean. It imposes no bound on either integral.
-/

set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory

def mean (H : ℝ → ℝ) (t : ℝ) := (H t + H (Real.pi - t)) / 2

theorem reflected (i : Side) (t : ℝ) : weight i t + weight i (Real.pi-t) = 1 := by
  cases i <;> simp only [weight] <;> field_simp [Real.pi_pos.ne'] <;> poly_close

theorem mean_int {H : ℝ → ℝ} (hH : IntervalIntegrable H volume 0 Real.pi) :
    IntervalIntegrable (mean H) volume 0 Real.pi := by
  have hr := (hH.comp_sub_left Real.pi).symm
  rw [sub_zero, sub_self] at hr
  exact (hH.add hr).div_const 2

theorem mean_mass {H : ℝ → ℝ} (hH : IntervalIntegrable H volume 0 Real.pi) (i : Side) :
    radialMass i (mean H) = (∫ t in (0:ℝ)..Real.pi, H t) / 2 := by
  let f : ℝ → ℝ := fun t => weight i t * H t
  let g : ℝ → ℝ := fun t => weight i (Real.pi-t) * H t
  have hf : IntervalIntegrable f volume 0 Real.pi :=
    hH.continuousOn_mul (radial_weight_continuous i).continuousOn
  have hw : Continuous (fun t : ℝ => weight i (Real.pi-t)) :=
    (radial_weight_continuous i).comp (continuous_const.sub continuous_id)
  have hg : IntervalIntegrable g volume 0 Real.pi := hH.continuousOn_mul hw.continuousOn
  have hr := (hg.comp_sub_left Real.pi).symm
  rw [sub_zero,sub_self] at hr
  have hswap : (∫ t in (0:ℝ)..Real.pi, g (Real.pi-t)) = ∫ t in (0:ℝ)..Real.pi, g t := by
    rw [intervalIntegral.integral_comp_sub_left g Real.pi, sub_self, sub_zero]
  have he : (fun t => weight i t * mean H t) = (fun t => (f t + g (Real.pi-t))/2) := by
    funext t
    dsimp only [f,g,mean]
    rw [sub_sub_cancel]
    poly_close
  have hs : (fun t => f t + g t) = H := by
    funext t
    dsimp only [f,g]
    rw [← add_mul, reflected,one_mul]
  unfold radialMass
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_add hf hr,hswap,
    ← intervalIntegral.integral_add hf hg,hs]

theorem collar_error {H A : ℝ → ℝ} {a C : ℝ}
    (hH : IntervalIntegrable H volume 0 Real.pi)
    (hA : IntervalIntegrable A volume 0 Real.pi)
    (ha : 0 < a) (hb : a ≤ Real.pi-a)
    (hint : ∀ t ∈ Set.Icc a (Real.pi-a), A t = mean H t)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |A t - mean H t| ≤ C)
    (i : Side) :
    |radialMass i A - radialMass i (mean H)| ≤ 2*a*C := by
  let f := fun t => weight i t * A t - weight i t * mean H t
  have h₁ := hA.continuousOn_mul (radial_weight_continuous i).continuousOn
  have h₂ := (mean_int hH).continuousOn_mul (radial_weight_continuous i).continuousOn
  have hi : IntervalIntegrable f volume 0 Real.pi := h₁.sub h₂
  have hz : ∀ t ∈ Set.Icc a (Real.pi-a), f t = 0 := by
    intro t ht
    simp [f, hint t ht]
  have hbound : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |f t| ≤ C := by
    intro t ht
    have h₀ := div_nonneg ht.1 Real.pi_pos.le
    have h₁' := (div_le_one Real.pi_pos).mpr ht.2
    have hw : |weight i t| ≤ 1 := by
      cases i <;> rw [abs_le] <;> simp only [weight] <;> constructor <;> linarith
    unfold f
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hc t ht)
  have hp := strip_cost ha hb hi hz hbound
  have hm := strip_cost (f := fun t => - f t) ha hb hi.neg
    (fun t ht => by simp only [hz t ht,neg_zero]) (fun t ht => by simp only [abs_neg]; exact hbound t ht)
  rw [intervalIntegral.integral_neg] at hm
  unfold radialMass
  rw [← intervalIntegral.integral_sub h₁ h₂]
  exact abs_le.mpr ⟨neg_le.mp hm, hp⟩

end Twisted.Polar

/-!
# Section 6 in the original radial variable

Both affine weights give the same strict lower bound for the normalized
circular mean. The boundary contribution is the negative double of slope at zero.
The physical identification of the circular mean and boundary terms remains
a separate geometric question.
-/
set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory Radial.Scaled

theorem exact_reference (i : Side) :
    36/5 + radialMass i (mean radialH) = Radial.referenceJ / 2 := by
  rw [mean_mass radialH_int i, J_time]
  ring

end Twisted.Polar

set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory Radial.Scaled

theorem cos_mass (θ : ℝ) :
    (∫ s in (0:ℝ)..2*Real.pi, Real.cos (s+θ)^2) = Real.pi := by
  rw [intervalIntegral.integral_comp_add_right (fun x => Real.cos x ^ 2) θ,
    integral_cos_sq, zero_add, add_comm (2*Real.pi) θ, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  ring

theorem sin_mass (θ : ℝ) :
    (∫ s in (0:ℝ)..2*Real.pi, Real.sin (s+θ)^2) = Real.pi := by
  rw [intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ 2) θ,
    integral_sin_sq, zero_add, add_comm (2*Real.pi) θ, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  ring

end Twisted.Polar

set_option autoImplicit false

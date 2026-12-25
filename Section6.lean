import Twisted

/-!
# The radial substitution in Section 6

The inverse-block expression is evaluated on the physical interval [0,π].
We use the continuous rational representative to justify the substitution,
then discard the endpoints by almost-everywhere equality.
-/

noncomputable section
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
  ring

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
    ring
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
    ring
  unfold a
  rw [hu, hp, h1]
  have hpos : 0 < 1 + Real.sin t ^ 2 / 2 := by positivity
  field_simp

/-- The second squared coefficient is the reflection of the first. -/
theorem orbit_b (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    b (radialMap t) = a (radialMap (Real.pi-t)) := by
  rw [radial_reflection ht]
  unfold b a U V G F P s
  ring

theorem radial_deriv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi) :
    HasDerivAt radialMap (s (radialMap t)/2) t := by
  have h := radial_den ht
  have hd := (hasDerivAt_id' t).div_const 2
  have he := hd.sin.div (hd.sin.add hd.cos) h.ne'
  apply he.congr_deriv
  unfold s radialMap
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The operator dot agrees with ordinary time differentiation after
the radial change of variable. -/
theorem dot_radial {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f (radialMap t)) :
    HasDerivAt (f ∘ radialMap) (dot f (radialMap t)) t := by
  exact (hf.hasDerivAt.comp t (radial_deriv t ht)).congr_deriv (mul_comm _ _)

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

/-- The radial coefficient after cancellation of the two Jacobian
factors. All derivatives on the right use dot in the x coordinate. -/
theorem radialH_formula (t : ℝ) :
    radialH t =
    let x := radialMap t
    let first := fun z : ℝ => dot a z / (2*a z)
    let second := dot b x / (2*b x)
    let radial := -dot first x - first x ^ 2
    let angular := (2*a x*(b x+1-a x) - (a x+1-b x)*(a x+b x-1))/(a x*b x)
    let off := -(3*a x+1-b x)*first x + 2*(a x-1)*second
    let slope := dot (dot profile) x - first x * dot profile x
    let mixed := -dot profile (1-x) + (4-(a x+b x-1)/a x)*dot profile x -
        2*second*(profile (1-x)+2*profile x)
    let det := angular*radial - off^2/(a x*b x)
    let loss := (angular*slope^2/a x + radial*mixed^2/b x -
        2*off*slope*mixed/(a x*b x)) / det
    (dot profile x)^2/a x - loss := by
  have hs : 0 < s (radialMap t) := by
    unfold s
    nlinarith [sq_nonneg (2 * radialMap t - 1)]
  have cancel (b : ℝ) : b * 2 / s (radialMap t) * (s (radialMap t)/2) = b := by
    field_simp
  dsimp only [radialH, orbitDensity]
  exact cancel _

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

theorem time_gain : (111 : ℝ)/100 < 72/5 + ∫ t in (0 : ℝ)..Real.pi, radialH t := by
  rw [← J_time]
  exact certified_reference_gain

end Twisted.Radial.Scaled
end

noncomputable section
set_option autoImplicit false
namespace Twisted.Radial.Scaled

/-- The first derivative numerator with its zero at the pole removed. -/
def divided (x : ℝ) := (-72) - 27*x - 114*x^2 + 9637*x^3 - 47324*x^4 + 110180*x^5 -
  148200*x^6 + 118410*x^7 - 52380*x^8 + 9900*x^9

theorem remove_zero (x : ℝ) : r x = x * divided x := by
  unfold r divided
  ring

def slope (t : ℝ) :=
  let x := radialMap t
  divided x / (10 * Real.sqrt (F x / P x))

theorem slope_continuous : ContinuousOn slope (Set.uIcc (0:ℝ) Real.pi) := by
  have hf (x : ℝ) : 0 < F x := by unfold F; nlinarith [sq_nonneg (2*x-1)]
  have hp (x : ℝ) : 0 < P x := by
    have he : 0 < s x := by unfold s; nlinarith [sq_nonneg (2*x-1)]
    unfold P
    positivity
  have hd : Continuous divided := by unfold divided; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hP : Continuous P := by unfold P s; fun_prop
  have he : Continuous (fun x => divided x / (10 * Real.sqrt (F x / P x))) :=
    hd.div (continuous_const.mul (hF.div hP (fun x => (hp x).ne')).sqrt)
      (fun x => (mul_pos (by norm_num : (0:ℝ)<10)
        (Real.sqrt_pos.2 (div_pos (hf x) (hp x)))).ne')
  exact he.comp_continuousOn radial_cont

theorem slope_eq (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    slope t = deriv (profile ∘ radialMap) t / Real.sqrt (a (radialMap t)) := by
  have hx := (radial_interior ht).1
  have hm : t ∈ Set.uIcc (0:ℝ) Real.pi := Set.Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩
  have hd : DifferentiableAt ℝ profile (radialMap t) := by unfold profile; fun_prop
  have h : a (radialMap t) = (radialMap t)^2 * (F (radialMap t) / P (radialMap t)) := by
    unfold a U
    ring
  rw [(dot_radial hm hd).deriv, first_profile, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hx.le, remove_zero]
  unfold slope
  field_simp

theorem slope_left : slope 0 = -18/5 := by
  norm_num [slope, radial_zero, divided, F, P, s, show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]

theorem slope_right : slope Real.pi = 1 := by
  norm_num [slope, radial_pi, divided, F, P, s]

end Twisted.Radial.Scaled
end

/-!
# Polarization, reflection and collar errors in Section 6

The normalization is |A| = 1. The radial density H and its reflection
carry equal amplitudes after the circular mean. The collar hypothesis
bounds actual changes of that mean. It imposes no bound on either integral.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory

def mean (H : ℝ → ℝ) (t : ℝ) := (H t + H (Real.pi - t)) / 2

theorem reflected (i : Side) (t : ℝ) : weight i t + weight i (Real.pi-t) = 1 := by
  cases i <;> simp only [weight] <;> field_simp [Real.pi_pos.ne'] <;> ring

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
    ring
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
end

/-!
# Section 6 in the original radial variable

Both affine weights give the same strict lower bound for the normalized
circular mean. The boundary contribution is the negative double of slope at zero.
The physical identification of the circular mean and boundary terms remains
a separate geometric question.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory Radial.Scaled

theorem radial_gain :
    (111:ℝ)/100 < -4 * slope 0 + ∫ t in (0:ℝ)..Real.pi, radialH t := by
  rw [slope_left]
  linarith only [time_gain]

theorem exact_reference (i : Side) :
    36/5 + radialMass i (mean radialH) = Radial.referenceJ / 2 := by
  rw [mean_mass radialH_int i, J_time]
  ring

theorem both_weights (i : Side) :
    (111 : ℝ)/200 < 36/5 + radialMass i (mean radialH) := by
  rw [exact_reference]
  linarith only [Radial.certified_reference_gain]

theorem normalized_moments (i : Side) :
    (111:ℝ)/200 < -2 * slope 0 + radialMass i (mean radialH) := by
  rw [slope_left]
  linarith only [both_weights i]

/-- The two radial profiles can differ arbitrarily inside the two collars,
subject to a pointwise change of size C and a bound on total collar length. -/
structure Matching (A : FieldOnCylinder) : Prop where
  integrable : ∀ q, special q → IntervalIntegrable (fun t => A t q) volume 0 Real.pi
  collars : ∃ a C : ℝ, 0 < a ∧ a ≤ Real.pi-a ∧ 2*a*C < 11/200 ∧
    (∀ q, special q → ∀ t ∈ Set.Icc a (Real.pi-a), A t q = mean radialH t) ∧
    (∀ q, special q → ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |A t q - mean radialH t| ≤ C)

def discrepancy (A : FieldOnCylinder) (i : Side) (q : Label) : ℝ :=
  moment i A q - radialMass i (mean radialH)

theorem Matching.error {A : FieldOnCylinder} (h : Matching A) (i : Side)
    (q : Label) (hq : special q) : |discrepancy A i q| < 11/200 := by
  obtain ⟨a,C,ha,hb,hcost,he,hc⟩ := h.collars
  exact lt_of_le_of_lt
    (collar_error radialH_int (h.integrable q hq) ha hb (he q hq) (hc q hq) i) hcost

theorem Matching.gain {A : FieldOnCylinder} (h : Matching A) (i : Side)
    (q : Label) (hq : special q) : 1/2 < 36/5 + moment i A q := by
  have he := (abs_lt.mp (h.error i q hq)).1
  unfold discrepancy at he
  linarith only [he, both_weights i]

/-- With equal endpoint phases the signed difference vanishes. -/
def reference (A : FieldOnCylinder) (D₀ Dπ : Label → ℝ) : Reference where
  D₀ := D₀
  Dπ := Dπ
  error := discrepancy A
  value i q := 36/5 + moment i A q +
    (match i with
    | .minus => Dπ q - D₀ q
    | .plus => D₀ q - Dπ q) / (4 * Real.pi)

theorem Matching.facts {A : FieldOnCylinder} {D₀ Dπ : Label → ℝ}
    (h : Matching A) (hphase : ∀ q, special q → D₀ q = Dπ q) :
    ReferenceFacts (reference A D₀ Dπ) := by
  refine ⟨hphase, h.error, ?_⟩
  intro _ q _
  constructor
  · simp only [reference, discrepancy, ← exact_reference .minus]
    ring
  · simp only [reference, discrepancy, ← exact_reference .plus]
    ring

theorem standard_of_matching {d : Data} (model : Background.Model d)
    {b : Budget d} {angles : Label → Angular} {A : FieldOnCylinder} {D₀ Dπ : Label → ℝ}
    (h : Matching A) (hphase : ∀ q, special q → D₀ q = Dπ q)
    (hest : InputBounds d (reference A D₀ Dπ) b angles)
    (hfinish : Completion d) : Atlas.StandardTarget :=
  standard_of_estimates d model _ b angles (h.facts hphase) hest hfinish


/-- Before the perturbation is selected, the physical gauge is needed
only on the three distinguished levels. The two endpoint slopes are
expressed using the computed slope of the explicit radial profile. -/
def GaugeAt (d₀ : Data) (A : FieldOnCylinder) (q : Label) : Prop :=
  ∃ D : ℝ → ℝ, (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
    (∀ t, regular t →
      (∫ s in (0:ℝ)..(2*Real.pi), d₀.Q t (d₀.b.φ s q)) / (2*Real.pi) =
        A t q + deriv (deriv D) t / 4) ∧
    D Real.pi = D 0 ∧ deriv D 0 = 8 * slope 0 ∧ deriv D Real.pi = -8 * slope 0

theorem Matching.period {d₀ : Data} {C : ℝ} {A : FieldOnCylinder} (h : Matching A)
    (hQ : OpenRadial d₀.Q C) (hc : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ)) (q : Label) (hq : special q)
    (hg : GaugeAt d₀ A q) (i : Side) :
    periodMean d₀ i q = 36/5 + moment i A q := by
  obtain ⟨D,hD,he,hs,h₀,hπ⟩ := hg
  exact periodMean_of_gauge hQ hc q (h.integrable q hq) hD he hs
    (by rw [h₀,slope_left]; norm_num) (by rw [hπ,slope_left]; norm_num) i

/-- All scalar choices follow from the reference gauge and a suitable
family of geometric perturbations. This is a conditional implication. -/
theorem standard_of_gauge {d₀ : Data} {C : ℝ} {A : FieldOnCylinder}
    (hround : d₀.b = Hopf.cylinder)
    (hQ : OpenRadial d₀.Q C) (hc : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (h : Matching A) (hg : ∀ q, special q → GaugeAt d₀ A q)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → PerturbationsAt d₀ δ) :
    Atlas.StandardTarget := by
  have hm (q : Label) : d₀.b.clairaut q = roundClairaut q := by rw [hround]; rfl
  have hd : ReferenceFacts (reference A 0 0) := h.facts (fun _ _ => rfl)
  refine standard_of_limit hQ hm ?_ hd hp
  intro q hq i
  rw [h.period hQ hc q hq (hg q hq) i]
  cases i <;> simp [reference]

end Twisted.Polar
end

noncomputable section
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

/-- The exact intrinsic term, a radial error, and a total spin derivative.
The latter vanishes on integrating around a whole orbit. -/
theorem harmonic_mean (α β θ v : ℝ) (f u : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hp : u (2*Real.pi) = u 0)
    (hi : IntervalIntegrable (deriv u) volume 0 (2*Real.pi))
    (he : ∀ s, f s = α * Real.cos (s+θ)^2 + β * Real.sin (s+θ)^2 + v + deriv u s) :
    (∫ s in (0:ℝ)..2*Real.pi, f s) / (2*Real.pi) = (α+β)/2 + v := by
  have hc : IntervalIntegrable (fun s => α * Real.cos (s+θ)^2) volume 0 (2*Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs : IntervalIntegrable (fun s => β * Real.sin (s+θ)^2) volume 0 (2*Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv : IntervalIntegrable (fun _ : ℝ => v) volume 0 (2*Real.pi) :=
    intervalIntegrable_const
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := u) (fun x _ => (hu x).hasDerivAt) hi
  rw [funext he,intervalIntegral.integral_add ((hc.add hs).add hv) hi,
    intervalIntegral.integral_add (hc.add hs) hv,intervalIntegral.integral_add hc hs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    cos_mass, sin_mass, intervalIntegral.integral_const, hd, hp,smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end Twisted.Polar
end

noncomputable section
set_option autoImplicit false
namespace Twisted.Polar
open MeasureTheory Radial.Scaled

/-- The unaveraged identity to verify on an exceptional orbit. The
periodic primitive allows pointwise changes by a total spin derivative. -/
structure HarmonicGauge (d : Data) (E : FieldOnCylinder) (q : Label) where
  θ : ℝ
  D : ℝ → ℝ
  U : ℝ → ℝ → ℝ
  twice : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t
  phase : D Real.pi = D 0
  left : deriv D 0 = 16 * slope 0 *
    (∫ s in (0:ℝ)..2*Real.pi, Real.sin (s+θ)^2) / (2*Real.pi)
  right : deriv D Real.pi = -16 * slope 0 *
    (∫ s in (0:ℝ)..2*Real.pi, Real.cos (s+θ)^2) / (2*Real.pi)
  diff : ∀ t, regular t → Differentiable ℝ (U t)
  periodic : ∀ t, regular t → U t (2*Real.pi) = U t 0
  integrable : ∀ t, regular t → IntervalIntegrable (deriv (U t)) volume 0 (2*Real.pi)
  identity : ∀ t, regular t → ∀ s,
    d.Q t (d.b.φ s q) =
      radialH t * Real.cos (s+θ)^2 + radialH (Real.pi-t) * Real.sin (s+θ)^2 +
      (E t q + deriv (deriv D) t / 4) + deriv (U t) s

def profile (E : FieldOnCylinder) : FieldOnCylinder :=
  fun t q => mean radialH t + E t q

theorem HarmonicGauge.average {d : Data} {E : FieldOnCylinder} {q : Label}
    (h : HarmonicGauge d E q) : GaugeAt d (profile E) q := by
  refine ⟨h.D,h.twice,?_,h.phase,?_,?_⟩
  · intro t ht
    rw [harmonic_mean _ _ _ _ _ _ (h.diff t ht) (h.periodic t ht)
      (h.integrable t ht) (h.identity t ht)]
    unfold profile mean
    ring
  · rw [h.left, sin_mass]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [h.right, cos_mass]
    field_simp [Real.pi_ne_zero]
    ring

structure CollarError (E : FieldOnCylinder) : Prop where
  integrable : ∀ q, special q → IntervalIntegrable (fun t => E t q) volume 0 Real.pi
  support : ∃ a C : ℝ, 0 < a ∧ a ≤ Real.pi-a ∧ 2*a*C < 11/200 ∧
    (∀ q, special q → ∀ t ∈ Set.Icc a (Real.pi-a), E t q = 0) ∧
    (∀ q, special q → ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |E t q| ≤ C)

theorem CollarError.matching {E : FieldOnCylinder} (h : CollarError E) :
    Matching (profile E) := by
  obtain ⟨a,C,ha,hb,hc,he,hd⟩ := h.support
  refine ⟨fun q hq => (mean_int radialH_int).add (h.integrable q hq),
    a,C,ha,hb,hc,?_,?_⟩
  · intro q hq t ht
    simp [profile, he q hq t ht]
  · intro q hq t ht
    simpa only [profile,add_sub_cancel_left] using hd q hq t ht

theorem standard_of_harmonic_gauge {d₀ : Data} {C : ℝ} {E : FieldOnCylinder}
    (hround : d₀.b = Hopf.cylinder)
    (hQ : OpenRadial d₀.Q C) (hc : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (he : CollarError E) (hg : ∀ q, special q → Nonempty (HarmonicGauge d₀ E q))
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → PerturbationsAt d₀ δ) :
    Atlas.StandardTarget :=
  standard_of_gauge hround hQ hc he.matching (fun q hq => (hg q hq).elim HarmonicGauge.average) hp

end Twisted.Polar
end

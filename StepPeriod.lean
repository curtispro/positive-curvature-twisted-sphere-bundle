import StepMatching
import StepSlope

/-!
# From the spin-averaged gauge identity to the two period means

Separate continuity and a uniform bound on the open cylinder suffice for
Fubini. The weighted spin mean is integrable as a consequence, so no
integrability premise on the matched density or its derivatives is needed.
The remaining geometric inputs are the averaged identity and the three
endpoint conditions for a single scalar primitive.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory Filter
variable {d : Data} {C : ℝ} {D : ℝ → ℝ}

/-- The mean of the actual source along the specified flow. -/
def sourceMean (d : Data) (q : Label) (t : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, d.Q t (d.b.φ s q)) / (2*Real.pi)

private theorem orbit_integrable (hQ : OpenRadial d.Q C) (q : Label) (i : Side) :
    Integrable (fun z : ℝ × ℝ => weight i z.2 * d.Q z.2 (d.b.φ z.1 q))
      ((volume.restrict (Set.Ioo 0 (2*Real.pi))).prod
        (volume.restrict (Set.Ioo 0 Real.pi))) := by
  classical
  let S := Set.Ioo (0:ℝ) (2*Real.pi)
  let T := Set.Ioo (0:ℝ) Real.pi
  let F := fun s t => weight i t * d.Q t (d.b.φ s q)
  let G := fun s => T.piecewise (F s) (fun _ => 0)
  have hg : Measurable (Function.uncurry G) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro t
      by_cases ht : t ∈ T
      · simp only [G,Set.piecewise_eq_of_mem _ _ _ ht]
        exact continuous_const.mul (d.b.continuous_orbit_value (hQ.transverse t ht) q)
      · simp only [G,Set.piecewise_eq_of_notMem _ _ _ ht]
        exact continuous_const
    · intro s
      exact ((radial_weight_continuous i).continuousOn.mul (hQ.radial (d.b.φ s q))).measurable_piecewise
        continuous_const.continuousOn measurableSet_Ioo
  have hm : MeasurableSet (S ×ˢ T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hb : IntegrableOn (fun _ : ℝ × ℝ => C) (S ×ˢ T) (volume.prod volume) := by
    exact integrableOn_const (by
      unfold S T
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [Measure.prod_restrict]
  apply Integrable.mono' hb
  · apply hg.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hm] with z hz
    exact Set.piecewise_eq_of_mem T (F z.1) (fun _ => 0) hz.2
  · filter_upwards [ae_restrict_mem hm] with z hz
    exact hQ.weighted i (d.b.φ z.1 q) z.2 hz.2

/-- Fubini under separate continuity. Neither endpoint of the cylinder
requires prescribing any values. -/
theorem OpenRadial.periodMean_swap (hQ : OpenRadial d.Q C) (q : Label) (i : Side) :
    periodMean d i q = radialMass i (sourceMean d q) ∧
      IntervalIntegrable (fun t => weight i t * sourceMean d q t) volume 0 Real.pi := by
  let S := Set.Ioo (0:ℝ) (2*Real.pi)
  let T := Set.Ioo (0:ℝ) Real.pi
  let F := fun s t => weight i t * d.Q t (d.b.φ s q)
  have hi : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict T)) :=
    orbit_integrable hQ q i
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  have he : (fun t => weight i t * sourceMean d q t) =
      (fun t => (∫ s in S, F s t) / (2*Real.pi)) := by
    funext t
    rw [sourceMean, intervalIntegral.integral_of_le hpos, integral_Ioc_eq_integral_Ioo]
    dsimp only [F]
    rw [integral_const_mul, mul_div_assoc]
  constructor
  · rw [radialMass,he]
    simp only [periodMean, moment, intervalIntegral.integral_of_le hpos,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    change (∫ s in S, ∫ t in T, F s t) / (2*Real.pi) = _
    rw [integral_integral_swap (f := F) hi, ← integral_div]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le,he]
    exact hi.integral_prod_right.div_const (2*Real.pi)

private theorem correction_integrable (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (i : Side) :
    IntervalIntegrable (fun t => weight i t * deriv (deriv D) t / 4) volume 0 Real.pi := by
  have h₂ : ContinuousOn (deriv (deriv D)) (Set.Icc 0 Real.pi) := by
    intro t ht
    have h₁ : ContDiffAt ℝ 1 (deriv D) t :=
      ((hD t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have h₀ : ContDiffAt ℝ 0 (deriv (deriv D)) t :=
      (h₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
    exact h₀.continuousAt.continuousWithinAt
  exact (((radial_weight_continuous i).continuousOn.mul h₂).div_const 4).intervalIntegrable_of_Icc
    Real.pi_pos.le

/-- Only the averaged identity is required, almost everywhere in the radial
parameter. In particular the density itself need not extend to either pole. -/
theorem periodMean_boundary_ae (hQ : OpenRadial d.Q C) (q : Label) {A : ℝ → ℝ}
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 Real.pi),
      sourceMean d q t = A t + deriv (deriv D) t / 4) (i : Side) :
    periodMean d i q = radialMass i A +
      (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
        weightSlope i * (D Real.pi - D 0)) / 4 := by
  obtain ⟨hp,hi⟩ := hQ.periodMean_swap q i
  rw [hp, ← gauge_boundary hD i, ← sub_eq_iff_eq_add]
  unfold radialMass
  rw [← intervalIntegral.integral_sub hi (correction_integrable hD i)]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [hmean] with t ht
  rw [ht]
  ring

namespace First9

/-- The two finite parts of the gauge are the actual quantities occurring
in the endpoint slopes. These are normalized spin averages. -/
def leftProduct (q : Label) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, Gauge9.c₀ y₁ (Hopf.spin s q) * y₂ (Hopf.spin s q)) / (2*Real.pi)

def rightProduct (q : Label) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, Gauge9.dπ y₂ (Hopf.spin s q) * y₁ (Hopf.spin s q)) / (2*Real.pi)

/-- The boundary contribution is identical to the one in the Fourier
calculation for every label, including labels off the special levels. -/
theorem boundary_edge (q : Label) (hend : D Real.pi = D 0)
    (hl : deriv D 0 = 16 * leftProduct q) (hr : deriv D Real.pi = -16 * rightProduct q)
    (i : Side) :
    (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
      weightSlope i * (D Real.pi - D 0)) / 4 = RealMoments.edge q i := by
  have e₁ : leftProduct q =
      Phase.pairing (Phase.onCircle RealMoments.leftFinite q)
        (Phase.onCircle RealMoments.y₂ q) / (2*Real.pi) := rfl
  have e₂ : rightProduct q =
      Phase.pairing (Phase.onCircle RealMoments.rightFinite q)
        (Phase.onCircle RealMoments.y₁ q) / (2*Real.pi) := rfl
  cases i <;> simp [weight, Real.pi_ne_zero, hend, hl, hr, e₁, e₂, RealMoments.edge,
    RealMoments.equal_boundary] <;> ring

/-- The conclusion only needs agreement of averages along the given orbits.
The flow need not be identified with the round flow in this version. -/
theorem periodMean_eq_total_ae {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 Real.pi),
      sourceMean d q t = (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
        deriv (deriv D) t / 4)
    (hend : D Real.pi = D 0) (hl : deriv D 0 = 16 * leftProduct q)
    (hr : deriv D Real.pi = -16 * rightProduct q) (i : Side) :
    periodMean d i q = total δ q i := by
  rw [total, ← boundary_edge q hend hl hr]
  exact periodMean_boundary_ae hQ q hD hmean i

/-- Geometric interface on the round cylinder. -/
theorem periodMean_eq_total {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hφ : d.b.φ = Hopf.spin)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..2*Real.pi, d.Q t (Hopf.spin s q)) / (2*Real.pi) =
        (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
          deriv (deriv D) t / 4)
    (hend : D Real.pi = D 0) (hl : deriv D 0 = 16 * leftProduct q)
    (hr : deriv D Real.pi = -16 * rightProduct q) (i : Side) :
    periodMean d i q = total δ q i := by
  apply periodMean_eq_total_ae hQ hD _ hend hl hr i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [sourceMean, hφ]
  exact hmean t ht

theorem raw_mean_slopes (q : Label) :
    RealMoments.rawMeanSlope q .minus = 16 * leftProduct q ∧
    RealMoments.rawMeanSlope q .plus = -16 * rightProduct q := by
  rw [RealMoments.rawMeanSlope, RealMoments.rawMeanSlope,
    RealMoments.rawSlopeLeft_integral, RealMoments.rawSlopeRight_integral,
    mul_div_assoc, ← neg_mul, mul_div_assoc]
  exact ⟨rfl,rfl⟩

/-- The same bridge starting from the four unmodified end coefficients.
The spin calculations supply the equal boundary values and both slopes. -/
theorem periodMean_eq_total_raw {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hφ : d.b.φ = Hopf.spin)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..2*Real.pi, d.Q t (Hopf.spin s q)) / (2*Real.pi) =
        (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
          deriv (deriv D) t / 4)
    (h₀ : D 0 = RealMoments.rawEndpoint End8.minus q)
    (hπ : D Real.pi = RealMoments.rawEndpoint End8.plus (RealMoments.P0 q))
    (hl : deriv D 0 = RealMoments.rawMeanSlope q .minus)
    (hr : deriv D Real.pi = RealMoments.rawMeanSlope q .plus) (i : Side) :
    periodMean d i q = total δ q i :=
  periodMean_eq_total hQ hφ hD hmean
    (hπ.trans ((RealMoments.equal_raw_boundary q).trans h₀.symm))
    (hl.trans (raw_mean_slopes q).1) (hr.trans (raw_mean_slopes q).2) i

end First9
end Twisted

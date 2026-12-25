import Twisted.EndTransfer

/-!
# The gauge contribution to both radial moments

The flow and radial integrals are interchanged on the open rectangle.
The gauge primitive extends twice differentiably through both endpoints.
Only its endpoint values and first derivatives enter the resulting moment.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

variable {d₀ : Data} {C : ℝ} {A : FieldOnCylinder} {D : ℝ → ℝ}

/-- No extension of Q to either end is used by Fubini. -/
theorem periodMean_swap (hQ : OpenRadial d₀.Q C)
    (hJoint : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (q : Label) (i : Side) :
    periodMean d₀ i q =
      ∫ t in (0:ℝ)..Real.pi, weight i t *
        ((∫ s in (0:ℝ)..(2*Real.pi), d₀.Q t (d₀.b.φ s q)) / (2*Real.pi)) := by
  let S := Set.Ioo (0:ℝ) (2*Real.pi)
  let T := Set.Ioo (0:ℝ) Real.pi
  let F : ℝ → ℝ → ℝ := fun s t => weight i t * d₀.Q t (d₀.b.φ s q)
  have hm : MeasurableSet (S ×ˢ T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hφ : Continuous (fun z : ℝ × ℝ => d₀.b.φ z.1 q) :=
    d₀.b.continuousFlow.comp (continuous_fst.prodMk continuous_const)
  have hp : Continuous (fun z : ℝ × ℝ => (z.2,d₀.b.φ z.1 q)) :=
    continuous_snd.prodMk hφ
  have hc : ContinuousOn (Function.uncurry F) (S ×ˢ T) :=
    ((radial_weight_continuous i).comp continuous_snd).continuousOn.mul
      (hJoint.comp hp.continuousOn (fun z hz => ⟨hz.2, Set.mem_univ _⟩))
  have hb : IntegrableOn (fun _ : ℝ × ℝ => C) (S ×ˢ T) (volume.prod volume) := by
    exact integrableOn_const (by
      unfold S T
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    apply Integrable.mono' hb (hc.aestronglyMeasurable hm)
    filter_upwards [ae_restrict_mem hm] with z hz
    exact hQ.weighted i (d₀.b.φ z.1 q) z.2 hz.2
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  simp only [periodMean, moment, intervalIntegral.integral_of_le hpos,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hs := integral_integral_swap (f:=F) hi
  change (∫ s in S, ∫ t in T, F s t) / (2*Real.pi) = _
  rw [hs, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [F]
  rw [integral_const_mul, mul_div_assoc]

private theorem gauge_deriv {x : ℝ} (h : ContDiffAt ℝ 2 D x) :
    ContDiffAt ℝ 1 (deriv D) x :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

private theorem gauge_integrable (hD : ∀ x ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D x)
    (i : Side) :
    IntervalIntegrable (fun t => weight i t * deriv (deriv D) t / 4) volume 0 Real.pi := by
  have hc : ContinuousOn (deriv (deriv D)) (Set.Icc 0 Real.pi) := by
    intro x hx
    have h : ContDiffAt ℝ 0 (deriv (deriv D)) x :=
      ((gauge_deriv (hD x hx)).fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const
    exact h.continuousAt.continuousWithinAt
  exact (((radial_weight_continuous i).continuousOn.mul hc).div_const 4).intervalIntegrable_of_Icc
    Real.pi_pos.le

/-- Integration by parts for arbitrary boundary data. Both signs use
the same primitive, since the derivative of the weight is constant. -/
theorem gauge_boundary (hD : ∀ x ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D x) (i : Side) :
    (∫ t in (0:ℝ)..Real.pi, weight i t * deriv (deriv D) t / 4) =
      (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
        weightSlope i * (D Real.pi - D 0)) / 4 := by
  let G := fun t => (weight i t * deriv D t - weightSlope i * D t) / 4
  have hG (t : ℝ) (ht : t ∈ Set.uIcc 0 Real.pi) :
      HasDerivAt G (weight i t * deriv (deriv D) t / 4) t := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hd := hD t ht
    have h₁ := (hd.differentiableAt (by norm_num)).hasDerivAt
    have h₂ := ((gauge_deriv hd).differentiableAt le_rfl).hasDerivAt
    have he := (((weight_deriv i t).fun_mul h₂).fun_sub
      (h₁.const_mul (weightSlope i))).div_const 4
    exact he.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (gauge_integrable hD i)]
  unfold G
  ring

/-- Section 5 with a general choice of the gauge data at the two ends. -/
theorem periodMean_gauge_boundary (hQ : OpenRadial d₀.Q C)
    (hJoint : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (q : Label) (hA : IntervalIntegrable (fun t => A t q) volume 0 Real.pi)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..(2*Real.pi), d₀.Q t (d₀.b.φ s q)) / (2*Real.pi) =
        A t q + deriv (deriv D) t / 4) (i : Side) :
    periodMean d₀ i q = moment i A q +
      (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
        weightSlope i * (D Real.pi - D 0)) / 4 := by
  rw [periodMean_swap hQ hJoint q i, ← gauge_boundary hD i]
  unfold moment
  rw [← intervalIntegral.integral_add
    (hA.continuousOn_mul (radial_weight_continuous i).continuousOn)
    (gauge_integrable hD i)]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [hmean t ht]
  ring

/-- The matching phase and endpoint slopes give exactly 36/5 in either
weighted moment. -/
theorem periodMean_of_gauge (hQ : OpenRadial d₀.Q C)
    (hJoint : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (q : Label) (hA : IntervalIntegrable (fun t => A t q) volume 0 Real.pi)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..(2*Real.pi), d₀.Q t (d₀.b.φ s q)) / (2*Real.pi) =
        A t q + deriv (deriv D) t / 4)
    (hend : D Real.pi = D 0) (hleft : deriv D 0 = -144/5)
    (hright : deriv D Real.pi = 144/5) (i : Side) :
    periodMean d₀ i q = 36/5 + moment i A q := by
  rw [periodMean_gauge_boundary hQ hJoint q hA hD hmean i]
  cases i <;> simp [weight, hend, hleft, hright, Real.pi_ne_zero] <;> ring

end Twisted
end

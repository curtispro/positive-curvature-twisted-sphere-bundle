import Twisted.Assembly

/-!
# Section 13. Two integrations of the radial discrepancy

After the cutoffs, the source and both dual bumps can be extended by
zero to continuous functions on the real line. For each fixed label
the triangular kernel splits into two ordinary interval integrals.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted
open MeasureTheory

theorem Filling.radial_continuous {d : Data} {T : ℝ} (b : Filling d T) (q : Label) :
    Continuous (fun t => b.B t q) := by
  obtain ⟨f, hf, he⟩ := b.smooth
  have h : (fun t => b.B t q) = (fun t => f (t, q.val)) := by
    funext t
    exact (he t q).symm
  rw [h]
  exact (hf 0).continuous.comp (Continuous.prodMk_left q.val)

theorem corrected_radial_continuous {d : Data}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (T : ℝ) (q : Label) :
    Continuous (fun t => d.Q₃ T t q) := by
  unfold Data.Q₃
  exact (htrim q).sub
    (((hβ .minus).mul (continuous_const (y := d.V .minus q - d.avg T .minus q))).add
      ((hβ .plus).mul (continuous_const (y := d.V .plus q - d.avg T .plus q))))

/-- Integral of the affine kernel as a difference of ordinary primitives. -/
theorem triangular_split {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, (t-r) * f r) =
      t * (∫ r in (0 : ℝ)..t, f r) - (∫ r in (0 : ℝ)..t, r * f r) := by
  have ha : Continuous (fun r => t * f r) := continuous_const.mul hf
  have hb : Continuous (fun r => r * f r) := continuous_id.mul hf
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable (μ := volume) 0 t) (hb.intervalIntegrable (μ := volume) 0 t),
    intervalIntegral.integral_const_mul]

/-- The two endpoint terms cancel in the first derivative. -/
theorem triangular_deriv {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (fun t => 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r)) =
      (fun t => 2 * (∫ r in (0 : ℝ)..t, f r)) := by
  have hb : Continuous (fun r => r * f r) := continuous_id.mul hf
  have hs : (fun t => 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r)) =
      (fun t => 2 * (t * (∫ r in (0 : ℝ)..t, f r) - (∫ r in (0 : ℝ)..t, r * f r))) := by
    funext t
    rw [triangular_split hf t]
  rw [hs]
  funext t
  have h₀ := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h₁ := (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := (((hasDerivAt_id' t).fun_mul h₀).fun_sub h₁).const_mul 2
  exact h.deriv.trans (by ring)

theorem triangular_second_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    deriv (deriv (fun y => 2 * (∫ r in (0 : ℝ)..y, (y-r) * f r))) t =
      2 * f t := by
  rw [triangular_deriv hf]
  exact ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 2).deriv

theorem radialEquation_of_continuous {d : Data} {T : ℝ}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (b : Filling d T) :
    RadialEquation d T b.B := by
  intro t q _
  have hf : Continuous (fun r => d.Q₃ T r q - b.B r q) :=
    (corrected_radial_continuous htrim hβ T q).sub (b.radial_continuous q)
  exact triangular_second_deriv hf t

/-- Continuity supplies the integrability fields of DualBumps. -/
theorem radial_weight_continuous (i : Side) : Continuous (weight i) := by
  cases i with
  | minus =>
    change Continuous (fun t : ℝ => 1 - t / Real.pi)
    exact continuous_const.sub (continuous_id.div_const Real.pi)
  | plus =>
    change Continuous (fun t : ℝ => t / Real.pi)
    exact continuous_id.div_const Real.pi

theorem dualBumps_of_continuous {d : Data}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i))
    (hdual : ∀ i j, (∫ t in (0 : ℝ)..Real.pi, weight i t * d.β j t) =
      if i = j then (1 : ℝ) else 0) : DualBumps d := by
  refine ⟨?_, ?_, hdual⟩
  · intro i q
    exact ((radial_weight_continuous i).mul (htrim q)).intervalIntegrable 0 Real.pi
  · intro i j r
    exact (((radial_weight_continuous i).mul (hβ j)).mul
      (continuous_const (y := r))).intervalIntegrable 0 Real.pi

/-- The two affine weights span the full kernel r ↦ t-r for each t. -/
theorem triangular_full_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0)
    (t : ℝ) : (∫ r in (0 : ℝ)..Real.pi, (t-r) * f r) = 0 := by
  have ha : Continuous (fun r => t * (weight .minus r * f r)) :=
    continuous_const.mul ((radial_weight_continuous .minus).mul hf)
  have hb : Continuous (fun r => (t-Real.pi) * (weight .plus r * f r)) :=
    continuous_const.mul ((radial_weight_continuous .plus).mul hf)
  have he : (fun r => (t-r) * f r) =
      (fun r => t * (weight .minus r * f r) +
        (t-Real.pi) * (weight .plus r * f r)) := by
    funext r
    simp only [weight]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he, intervalIntegral.integral_add
    (ha.intervalIntegrable (μ := volume) 0 Real.pi)
    (hb.intervalIntegrable (μ := volume) 0 Real.pi),
    intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t-Real.pi),
    hm .minus, hm .plus]
  ring

/-- Two vanishing moments ensure that the primitive vanishes near the
right core as well as the left. The formulas hold also outside [0,π]. -/
theorem triangular_support {f : ℝ → ℝ} (hf : Continuous f)
    (hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0)
    {a : ℝ} (ha : 0 < a)
    (hs : ∀ r : ℝ, r < a ∨ Real.pi - a < r → f r = 0)
    {t : ℝ} (ht : t < a ∨ Real.pi - a < t) :
    (∫ r in (0 : ℝ)..t, (t-r) * f r) = 0 := by
  rcases ht with hl | hr
  · calc
      _ = (∫ _r in (0 : ℝ)..t, (0 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro r h
        change (t-r) * f r = 0
        have hle : r ≤ max 0 t := h.2
        rw [hs r (Or.inl (lt_of_le_of_lt hle (max_lt ha hl))), mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  · have he : (∫ r in t..Real.pi, (t-r) * f r) = 0 := by
      calc
        _ = (∫ _r in t..Real.pi, (0 : ℝ)) := by
          apply intervalIntegral.integral_congr
          intro r h
          change (t-r) * f r = 0
          have hle : min t Real.pi ≤ r := h.1
          have ha' : Real.pi - a < Real.pi := by linarith only [ha]
          rw [hs r (Or.inr (lt_of_lt_of_le (lt_min hr ha') hle)), mul_zero]
        _ = 0 := intervalIntegral.integral_zero
    have hc : Continuous (fun r => (t-r) * f r) :=
      (continuous_const.sub continuous_id).mul hf
    have hj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t)
      (hc.intervalIntegrable (μ := volume) t Real.pi)
    rw [he, add_zero, triangular_full_zero hf hm t] at hj
    exact hj

/-- The same collar width works for every label once the cutoff sources
and both bumps vanish in fixed end collars. -/
theorem radialPrimitive_support {d : Data} {T : ℝ}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (b : Filling d T)
    (hs : ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi - a < t →
      d.trimmed t q = 0 ∧ ∀ i : Side, d.β i t = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi - a < t →
      d.radialPrimitive T b.B t q = 0 := by
  obtain ⟨a, ha, hsource⟩ := hs
  obtain ⟨c, hc, hfill⟩ := b.interiorSupport
  refine ⟨min a c, lt_min ha hc, ?_⟩
  intro t q ht
  let f : ℝ → ℝ := fun r => d.Q₃ T r q - b.B r q
  have hQ := corrected_radial_continuous htrim hβ T q
  have hB := b.radial_continuous q
  have hf : Continuous f := hQ.sub hB
  have hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0 := by
    intro i
    have hw := radial_weight_continuous i
    have hmatch := b.matchMoments i q
    unfold moment at hmatch
    dsimp only [f]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      ((hw.mul hQ).intervalIntegrable (μ := volume) 0 Real.pi)
      ((hw.mul hB).intervalIntegrable (μ := volume) 0 Real.pi), hmatch, sub_self]
  have hz : ∀ r : ℝ, r < min a c ∨ Real.pi - min a c < r → f r = 0 := by
    intro r hr
    have hand : (r < a ∨ Real.pi - a < r) ∧ (r < c ∨ Real.pi - c < r) := by
      rcases hr with h | h
      · exact ⟨Or.inl (lt_of_lt_of_le h (min_le_left _ _)),
          Or.inl (lt_of_lt_of_le h (min_le_right _ _))⟩
      · exact ⟨Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_left a c) Real.pi) h),
          Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_right a c) Real.pi) h)⟩
    obtain ⟨htr, hb⟩ := hsource r q hand.1
    simp only [f, Data.Q₃, htr, hb, hfill r q hand.2, zero_mul, add_zero, sub_zero]
  change 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r) = 0
  rw [triangular_support hf hm (lt_min ha hc) hz ht, mul_zero]

end Twisted
end

import Section4

/-!
# A direct two-moment test for the twisted-bundle construction

The two-moment reduction. The main theorem is conditional.
For the round reference it suffices to integrate the actual minimized
coefficient at m = 0, 1, -1. The real geometric family is still required.
The first four proofs specialize the existing argument to just the
inequality used at each step, avoiding any model for the round mean.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas Hopf Motion LabelExtension BandRealization Filter

theorem strict_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : Matched r) (h : MomentFacts d r b a)
    (n : ℕ) (hn : 0 < n) (i : Side) (q : Label) :
    b.gap ≤ blockMean d n i d.Q q + d.scale * (a q).value i := by
  have hx := (a q).estimate b.gain b.err (h.glue q) i
  by_cases hm : d.middle q
  · rw [h.amplitude q hm, mul_one] at hx
    have hh := mul_le_mul_of_nonneg_left hx b.scale_pos.le
    linarith only [h.bounded n hn i q, hh, b.dominates, b.smallError]
  · have hz : 0 ≤ (a q).size := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he : -b.err ≤ (a q).value i := by
      linarith only [hx, mul_nonneg b.gain_pos.le hz]
    have hh := mul_le_mul_of_nonneg_left he b.scale_pos.le
    have hl := h.persistence hRef n hn i q hm
    linarith only [hl, hh, b.initial, b.smallError]

/-- A single time works for both signs and every label. -/
theorem time_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : Matched r) (h : MomentFacts d r b a) :
    ∃ T : ℝ, 0 < T ∧ ∀ i q, b.gap / 2 ≤ d.avg T i q := by
  obtain ⟨N, hN⟩ := h.uniformBand (b.gap / 4) (div_pos b.gap_pos (by norm_num))
  have hn : 0 < N + 1 := Nat.succ_pos N
  have ht : 0 < blockTime (N + 1) :=
    mul_pos Real.pi_pos (by exact_mod_cast hn)
  refine ⟨blockTime (N+1), ht, ?_⟩
  intro i q
  have ha := (abs_le.mp (hN (N+1) (Nat.le_succ N) hn i q)).1
  have hc := h.cutoffCost (N+1) hn i q
  rw [h.combine (N+1) hn i q] at hc
  linarith only [strict_from_bounds hRef h (N+1) hn i q, ha, hc]

theorem correction_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) (hr : Matched r)
    (m : Background.Model d) (hb : Variation d.kBand)
    (hi : d.b.RegularInjective) (hband : BandRegularity d)
    (hcore : (OrbitCoordinates.of_injective hi).CoreCharts)
    (hreg : (OrbitCoordinates.of_injective hi).RegularCharts)
    {B u : ℝ} (hu : 0 < u) (hs : 2*u < Real.pi) (hf : d.F = Conformal.potential B hu)
    (hβ₀ : d.β = Fill.beta) (hc : Collar d) :
    ∃ k, Variation k ∧ (OrbitCoordinates.of_injective hi).CoreFormula d.g d.kBand k d.scale B ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ t q, regular t → μ ≤ coefficient d k t q := by
  have hpt := h.pointwise
  obtain ⟨T,hT,htime⟩ := time_from_bounds hr (MomentFacts.ofPointwise hpt)
  have hβ : ∀ i, Continuous (d.β i) := by
    rw [hβ₀]
    exact fun i => (Fill.beta_smooth i 0).continuous
  have hdual : DualBumps d := by
    refine dualBumps_of_continuous h.radial hβ ?_
    rw [hβ₀]
    exact Fill.beta_dual
  obtain ⟨v⟩ := Fill.exists_filling h.cutoff hdual (h.smoothTrim.averages T)
    ⟨b.gap / 2, half_pos b.gap_pos, htime⟩
  have hlin := correction_identity (timeEquation_of_continuous hpt.continuousV hT)
    (radialEquation_of_continuous h.radial hβ v)
    (linearization_of_components (d.canonical_components hi hband h.trim.conformal m)
      h.radial hβ hpt.continuousV hT v)
  have supp : InteriorSupport (d.radialPrimitive T v.B) := by
    apply radialPrimitive_support h.radial hβ v
    obtain ⟨u',hu',he⟩ := h.cutoff.vanish
    obtain ⟨z,hz,he'⟩ := Fill.beta_support
    refine ⟨min u' z, lt_min hu' hz, ?_⟩
    intro t q ht
    constructor
    · simp only [Data.trimmed, he t (Fill.widen ht (min_le_left _ _)), zero_mul]
    · rw [hβ₀]
      exact he' t (Fill.widen ht (min_le_right _ _))
  obtain ⟨hv,hg⟩ := (OrbitCoordinates.of_injective hi).extend_second hcore hreg
    m.initial.variation hb hu hs hf (h.smoothTrim.smoothTime hT hβ₀)
    (time_support hβ₀ T) (h.smoothTrim.smoothRadial hβ₀ v) supp
  exact ⟨second d (d.canonicalLift hi) T v.B,hv,hg,_,lt_min (by norm_num) v.floor_pos,
    coefficient_floor hc v hlin⟩

theorem Construction.estimate_from_bounds {d : Data} {C δ : ℝ} (p : Construction d C δ)
    {r : Reference} (rad : Matched r)
    (hq : OpenRadial d.Q C) (he : EndMargin d δ) :
    ∃ k : Tensor, QuadraticEstimate d.g d.h₁ k := by
  obtain ⟨L,hL,hv⟩ := p.coframes.variation p.pos p.nonneg p.model.initial p.first
  obtain ⟨B,hBC,hc⟩ := choose_core_constant p.model.initial p.first p.band d.scale (L+1) p.bound
  have hu : 0 < Real.pi/4 := by positivity
  have hs : 2*(Real.pi/4) < Real.pi := by linarith only [Real.pi_pos]
  obtain ⟨cut,hin,hcol,hreg⟩ :=
    p.modes.prepare r hu hs hBC p.uniform p.regularity (he.mono p.radius) le_rfl hq p.low p.controlled
  obtain ⟨k,hk,hg,μ,hμ,hval⟩ :=
    correction_from_bounds hin rad (p.model.prepared B hu cut) p.band p.charts.injective hreg
      p.charts.coreCharts (p.charts.regular_of_chosen p.forward p.backward p.velocities)
      hu hs (B := B) rfl rfl hcol
  exact ⟨k, fixed_estimate p.model.initial p.first hk hL hμ hval p.coframes p.pos p.regular
    (hc p.charts.radialCharts k hk hg) hv⟩


/-- Record the actual measured period means. The decomposition of
those means into phase, radial and error terms is unused. -/
def actualMeans (d : Data) : Reference where
  value := periodMean d
  D₀ := 0
  Dπ := 0
  error i q := periodMean d i q - Radial.referenceJ/2

/-- The round assumption may be verified directly on the three
special levels without proving a pointwise harmonic gauge identity. -/
theorem standard_of_special_means {d₀ : Data} {C : ℝ}
    (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hQ : OpenRadial d₀.Q C)
    (means : ∀ q, special q → ∀ i, 1/2 < periodMean d₀ i q)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → FamilyAt d₀ δ) :
    Atlas.StandardTarget := by
  have hd : Matched (actualMeans d₀) :=
    fun q hq => ⟨means q hq .minus, means q hq .plus⟩
  obtain ⟨δ,hδ,hs,h₀⟩ := reference_radius hQ hm (fun _ _ _ => rfl) hd
  obtain ⟨d,C',hl,hp'⟩ := hp δ hδ hs
  have hwin := hl.transfer (h₀.mono (show δ ≤ 2*δ by linarith))
  obtain ⟨n,⟨p⟩,hq,hw⟩ := (hp'.and_eventually (hl.radial.and hwin)).exists
  obtain ⟨_,hk⟩ := p.estimate_from_bounds hd hq hw
  exact standard_of_quadratic hk

/-- The sum is the orbit mean of the unweighted radial integral.
The difference tests the same integral against 2t/π - 1.
The excess of the sum over 1 must absorb the absolute difference. -/
theorem paired_iff (u v : ℝ) :
    1/2 < u ∧ 1/2 < v ↔ 1 + |v-u| < u+v := by
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor
  · rintro ⟨hu,hv⟩
    constructor <;> linarith
  · rintro ⟨hu,hv⟩
    constructor <;> linarith

theorem standard_of_paired_means {d₀ : Data} {C : ℝ}
    (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hQ : OpenRadial d₀.Q C)
    (test : ∀ q, special q →
       1 + |periodMean d₀ .plus q - periodMean d₀ .minus q| <
         periodMean d₀ .minus q + periodMean d₀ .plus q)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → FamilyAt d₀ δ) :
    Atlas.StandardTarget := by
  refine standard_of_special_means hm hQ ?_ hp
  intro q hq i
  have h := (paired_iff _ _).mpr (test q hq)
  cases i
  · exact h.1
  · exact h.2

end Twisted.Weighted
end


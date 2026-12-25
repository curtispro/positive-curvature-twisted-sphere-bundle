import Twisted.RadialIntegral
import Twisted.Manifold
import Twisted.Conformal
import Twisted.SmoothCorrection
import Twisted.DerivativeData
import Twisted.LocalTrim
import Twisted.LiftComponents
import Twisted.Moments
import Twisted.Overlap
import Twisted.Filling
import Twisted.Trim
import Twisted.MovingJet
import Twisted.Linearization

/-!
# Remaining geometric inputs

The arithmetic, integration, averaging and filling lemmas feed into this
reduction. No declaration in this module asserts the existence of the
geometric inputs. The target is independently fixed in Standard.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

theorem reference_margin {r : Reference} (h : ReferenceFacts r) : Matched r := by
  intro q hq
  obtain ⟨hm, hp⟩ := h.endFormulas Interpolation.both q hq
  exact Radial.moment_pair_lower Radial.referenceJ Real.pi (r.D₀ q) (r.Dπ q)
    (r.error .minus q) (r.error .plus q) (r.value .minus q) (r.value .plus q)
    Radial.certified_reference_gain
    (h.phase q hq) (h.matching .minus q hq) (h.matching .plus q hq) hm hp

theorem strict_moments {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : ReferenceFacts r) (h : MomentFacts d r b a)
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
    have hl := h.persistence (reference_margin hRef) n hn i q hm
    linarith only [hl, hh, b.initial, b.smallError]

/-- A single time works for both signs and every label. -/
theorem common_time {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : ReferenceFacts r) (h : MomentFacts d r b a) :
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
  linarith only [strict_moments hRef h (N+1) hn i q, ha, hc]

theorem common_time_pointwise {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : ReferenceFacts r) (h : PointwiseFacts d r b a) :
    ∃ T : ℝ, 0 < T ∧ ∀ i q, 0 < d.avg T i q := by
  obtain ⟨T, ht, hm⟩ := common_time hRef (MomentFacts.ofPointwise h)
  exact ⟨T, ht, fun i q => (half_pos b.gap_pos).trans_le (hm i q)⟩

structure InputBounds (d : Data) (r : Reference) (b : Budget d)
    (a : Label → Angular) : Prop where
  continuousQ : ∀ i, Continuous (moment i d.Q)
  continuousBand : ∀ i, Continuous (moment i d.band)
  source : RegularSource d
  cutoff : CutoffData d
  integrableQ : ∀ i q, IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi
  integrableBand : ∀ i q, IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi
  window : Matched r → ∀ i, endWindow d (moment i d.Q) b.low
  lower : ∀ i q, -b.bound ≤ moment i d.Q q
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  angularContinuous : ∀ i, Continuous (fun q => (a q).value i)
  angularInvariant : ∀ i t q, (a (d.b.φ t q)).value i = (a q).value i
  prefixes : ∀ i, smallPrefixes d.b (bandError d a i)
  trim : TrimControl d b

theorem InputBounds.smoothTrim {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) : SmoothTrimmed d :=
  h.source.trimmed h.cutoff

theorem InputBounds.radial {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) (q : Label) :
    Continuous (fun t => d.trimmed t q) :=
  h.smoothTrim.continuous.comp (Continuous.prodMk_left q)

theorem InputBounds.pointwise {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) :
    PointwiseFacts d r b a :=
  ⟨h.continuousQ, h.continuousBand, continuousV_of_trimmed h.smoothTrim.continuous,
   h.integrableQ, h.integrableBand, h.window, h.lower, h.glue, h.amplitude,
   uniformBand_of_prefixes h.continuousBand h.angularContinuous h.angularInvariant h.prefixes,
   fun i q => trim_control h.trim i q (h.integrableQ i q) (h.integrableBand i q) (h.radial q)⟩

def InteriorSupport (v : FieldOnCylinder) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi-a < t → v t q = 0

theorem time_support {d : Data} (h : d.β = Fill.beta) (T : ℝ) :
    InteriorSupport (timeCorrection d T) := by
  obtain ⟨a, ha, he⟩ := Fill.beta_support
  refine ⟨a,ha,?_⟩
  intro t q ht
  simp [timeCorrection, h, he t ht]

structure Completion (d : Data) : Prop where
  injective : d.b.RegularInjective
  band : BandRegularity d
  compatible : Atlas.Compatible d.kBand
  collar : Collar d
  beta : d.β = Fill.beta
  kernel : ∀ t q, regular t → d.b.lin d.h₁ t q = 0
  jets : Background.Model d → (∀ t q, regular t → d.b.lin d.h₁ t q = 0) →
    ∀ T : ℝ, 0 < T → ∀ b : Filling d T,
    SmoothField (timeCorrection d T) → InteriorSupport (timeCorrection d T) →
    SmoothField (d.radialPrimitive T b.B) → InteriorSupport (d.radialPrimitive T b.B) →
    Atlas.Compatible (second d (d.canonicalLift injective) T b.B) →
    Nonempty (DerivativeData d (second d (d.canonicalLift injective) T b.B))

theorem source_support {d : Data} (h : Completion d) (hc : CutoffData d) :
    ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi-a < t →
      d.trimmed t q = 0 ∧ ∀ i : Side, d.β i t = 0 := by
  obtain ⟨u, hu, he⟩ := hc.vanish
  obtain ⟨v, hv, he'⟩ := Fill.beta_support
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro t q ht
  constructor
  · simp only [Data.trimmed, he t (Fill.widen ht (min_le_left _ _)), zero_mul]
  · rw [h.beta]
    exact he' t (Fill.widen ht (min_le_right _ _))

/-- A useful intermediate target. Supplying a witness is the outstanding
formalization task. No field is the unconditional existence conclusion. -/
structure Construction where
  d : Data
  model : Background.Model d
  r : Reference
  b : Budget d
  angles : Label → Angular
  radial : ReferenceFacts r
  estimates : InputBounds d r b angles
  finish : Completion d

theorem construction_estimate (p : Construction) :
    ∃ k : Atlas.Tensor, QuadraticEstimate p.d.g p.d.h₁ k := by
  have hpt := p.estimates.pointwise
  obtain ⟨T, hT, htime⟩ := common_time p.radial (MomentFacts.ofPointwise hpt)
  have hβ : ∀ i, Continuous (p.d.β i) := by
    intro i
    rw [p.finish.beta]
    exact (Fill.beta_smooth i 0).continuous
  have hdual : DualBumps p.d := by
    refine dualBumps_of_continuous p.estimates.radial hβ ?_
    intro i j
    rw [p.finish.beta]
    exact Fill.beta_dual i j
  obtain ⟨b⟩ := Fill.exists_filling p.estimates.cutoff hdual (p.estimates.smoothTrim.averages T)
    ⟨p.b.gap / 2, half_pos p.b.gap_pos, htime⟩
  have hi := correction_identity (timeEquation_of_continuous hpt.continuousV hT)
    (radialEquation_of_continuous p.estimates.radial hβ b)
    (linearization_of_components (p.d.canonical_components p.finish.injective p.finish.band
      p.estimates.trim.conformal p.model) p.estimates.radial hβ hpt.continuousV hT b)
  have hs := radialPrimitive_support p.estimates.radial hβ b (source_support p.finish p.estimates.cutoff)
  have hcomp := p.d.canonical_compatible p.finish.injective p.model p.finish.compatible T b.B
  obtain ⟨j⟩ := p.finish.jets p.model p.finish.kernel T hT b
    (p.estimates.smoothTrim.smoothTime hT p.finish.beta) (time_support p.finish.beta T)
    (p.estimates.smoothTrim.smoothRadial p.finish.beta b) hs hcomp
  obtain ⟨e⟩ := remainder_of_movingJets (j.realize p.model)
  have hpos : 0 < min (1/2 : ℝ) b.floor := lt_min (by norm_num) b.floor_pos
  exact ⟨second p.d (p.d.canonicalLift p.finish.injective) T b.B,
    absorb_remainder e hpos (coefficient_floor p.finish.collar b hi)⟩

/-- The main conditional reduction. This theorem requires the construction
and all its geometric and analytic evidence. -/
theorem positive_of_construction (p : Construction) : Atlas.Target := by
  obtain ⟨k, _, ρ, _, hρ, h⟩ := construction_estimate p
  obtain ⟨inv, hpos, _⟩ := h (ρ / 2) (half_pos hρ) (by linarith)
  exact ⟨Atlas.family p.d.g p.d.h₁ k (ρ / 2), inv, hpos⟩

/-- There is no inhabitant of this type supplied in this project. -/
def RemainingGoal : Prop := Nonempty Construction

theorem target_of_remaining (h : RemainingGoal) : Atlas.Target := by
  obtain ⟨p⟩ := h
  exact positive_of_construction p

end Twisted
end

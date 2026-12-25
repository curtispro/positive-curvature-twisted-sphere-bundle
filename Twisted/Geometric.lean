import Twisted.FrameCover
import Twisted.Prepared

/-!
# Assembly from local curvature formulas

The three radial functions, including the conformal constant, the
averaging time and the filling are chosen here. Neither the completed
variation nor uniform Taylor remainders are input data.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted
open Atlas Hopf Motion LabelExtension BandRealization

theorem InputBounds.smooth_correction {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) (hr : ReferenceFacts r)
    (m : Background.Model d) (hb : Variation d.kBand)
    (hi : d.b.RegularInjective) (hband : BandRegularity d)
    (hcore : (OrbitCoordinates.of_injective hi).CoreCharts)
    (hreg : (OrbitCoordinates.of_injective hi).RegularCharts)
    {B u : ℝ} (hu : 0 < u) (hs : 2*u < Real.pi) (hf : d.F = Conformal.potential B hu)
    (hβ₀ : d.β = Fill.beta) (hc : Collar d) :
    ∃ k, Variation k ∧ (OrbitCoordinates.of_injective hi).CoreFormula d.g d.kBand k d.scale B ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ t q, regular t → μ ≤ coefficient d k t q := by
  have hpt := h.pointwise
  obtain ⟨T,hT,htime⟩ := common_time hr (MomentFacts.ofPointwise hpt)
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

/-- Both radial collars and the entire correction tensor are outputs.
The metric, variations, gluing and first-order geometry are inputs. -/
theorem geometric_estimate
    {d : Data} (m : Background.Model d) (hh : Variation d.h₁) (hb : Variation d.kBand)
    {A : ℝ → Label ≃ Label} (hA : AngularCharts d.b A)
    (hf : AngularCharts.SmoothForward A) (hi : AngularCharts.SmoothInverse A)
    (hv : AngularCharts.ChosenVelocities d.b A)
    {a : FieldOnCylinder} {L : ℝ} (geom : LocalGeometry d a L)
    {r : Reference} (rad : ReferenceFacts r)
    {b : Budget d} {angles : Label → Angular} {g : Isotopy d.b angles}
    {e : Tangential d} {ℓ M P : ℝ} (hband : Isotopy.BandData g e b ℓ M P)
    {C C₁ : ℝ} (hQ : OpenRadial d.Q C)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |d.Q₁ t q| ≤ C₁)
    (hd : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels)
    (hm : EndMargin d d.δ) (hl : b.low ≤ 1/2) (hB : C * Real.pi ≤ b.bound) :
    ∃ k : Tensor, QuadraticEstimate d.g d.h₁ k := by
  obtain ⟨B,hBC,hc⟩ := choose_core_constant m.initial hh hb d.scale (L+1) C₁
  have hu : 0 < Real.pi/4 := by positivity
  have hs : 2*(Real.pi/4) < Real.pi := by linarith only [Real.pi_pos]
  obtain ⟨cut,hin,hcol,hreg⟩ :=
    hband.prepare r hu hs hBC h₁ hd hm le_rfl hQ hl hB
  obtain ⟨k,hk,hg,μ,hμ,hval⟩ :=
    hin.smooth_correction rad (m.prepared B hu cut) hb hA.injective hreg hA.coreCharts
      (hA.regular_of_chosen hf hi hv) hu hs (B := B) rfl rfl hcol
  obtain ⟨e'⟩ := geom.remainder m hh hk (hc hA.radialCharts k hk hg)
  exact ⟨k,absorb_remainder e' hμ hval⟩

theorem standard_of_quadratic {g h k : Tensor} (he : QuadraticEstimate g h k) :
    StandardTarget := by
  obtain ⟨_, ρ, _, hρ, h⟩ := he
  obtain ⟨inv, hpos, _⟩ := h (ρ/2) (half_pos hρ) (half_lt_self hρ)
  exact standard_of_atlas ⟨_,inv,hpos⟩

end Twisted
end

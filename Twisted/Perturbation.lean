import Twisted.Geometric

/-! Order of choices in the limiting argument. No assumptions on the
completed tensor or on its varying-plane Taylor remainder enter this
criterion. The perturbation sequence can depend on the end radius. -/
noncomputable section
set_option autoImplicit false
namespace Twisted
open Atlas Hopf Motion LabelExtension BandRealization Filter

/-- Evidence required on a single perturbed background, before the
uniform end estimate and the entire second-order correction. -/
structure Perturbation (d : Data) (C δ : ℝ) where
  model : Background.Model d
  first : Variation d.h₁
  band : Variation d.kBand
  A : ℝ → Label ≃ Label
  charts : AngularCharts d.b A
  forward : AngularCharts.SmoothForward A
  backward : AngularCharts.SmoothInverse A
  velocities : AngularCharts.ChosenVelocities d.b A
  a : FieldOnCylinder
  L : ℝ
  localGeometry : LocalGeometry d a L
  budget : Budget d
  angles : Label → Angular
  isotopy : Isotopy d.b angles
  tangential : Tangential d
  amplitude : ℝ
  speed₀ : ℝ
  speedπ : ℝ
  modes : Isotopy.BandData isotopy tangential budget amplitude speed₀ speedπ
  bound : ℝ
  uniform : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |d.Q₁ t q| ≤ bound
  regularity : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels
  low : budget.low ≤ 1/2
  controlled : C * Real.pi ≤ budget.bound
  radius : d.δ ≤ δ

theorem Perturbation.estimate {d : Data} {C δ : ℝ} (p : Perturbation d C δ)
    {r : Reference} (hr : ReferenceFacts r)
    (hq : OpenRadial d.Q C) (he : EndMargin d δ) :
    ∃ k : Tensor, QuadraticEstimate d.g d.h₁ k :=
  geometric_estimate p.model p.first p.band p.charts p.forward p.backward p.velocities
    p.localGeometry hr p.modes hq p.uniform p.regularity (he.mono p.radius) p.low p.controlled

def PerturbationsAt (d₀ : Data) (δ : ℝ) : Prop :=
  ∃ (d : ℕ → Data) (C : ℝ), RoundLimit atTop d d₀ C ∧
    ∃ᶠ n in atTop, Nonempty (Perturbation (d n) C δ)

theorem estimate_of_limit {d₀ : Data} {C₀ : ℝ} {r : Reference}
    (hQ : OpenRadial d₀.Q C₀) (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hRef : ∀ q, special q → ∀ i, periodMean d₀ i q = r.value i q)
    (hr : ReferenceFacts r)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → PerturbationsAt d₀ δ) :
    ∃ g h k : Tensor, QuadraticEstimate g h k := by
  obtain ⟨δ,hδ,hs,h₀⟩ := reference_radius hQ hm hRef (reference_margin hr)
  obtain ⟨d,C,hd,hp'⟩ := hp δ hδ hs
  have he := hd.transfer (h₀.mono (show δ ≤ 2*δ by linarith))
  obtain ⟨n,⟨p⟩,hq,hw⟩ := (hp'.and_eventually (hd.radial.and he)).exists
  exact ⟨(d n).g, (d n).h₁, p.estimate hr hq hw⟩

theorem standard_of_limit {d₀ : Data} {C₀ : ℝ} {r : Reference}
    (hQ : OpenRadial d₀.Q C₀) (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hRef : ∀ q, special q → ∀ i, periodMean d₀ i q = r.value i q)
    (hr : ReferenceFacts r)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → PerturbationsAt d₀ δ) : StandardTarget := by
  obtain ⟨_,_,_,he⟩ := estimate_of_limit hQ hm hRef hr hp
  exact standard_of_quadratic he

end Twisted
end

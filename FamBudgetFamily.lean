import FamBudgetSmooth

/-! Section 12 assembly. One may replace the values of Q off the open
cylinder. The change commutes with RoundLimit and makes the closed-interval
bound a consequence of the open bound and compactness of the band jets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Schedule
open Atlas Hopf Motion Weighted LabelExtension BandRealization Filter Topology

/-- Set the scale and choose representatives of the two irrelevant endpoint
values of Q. All metric and tensor fields are unchanged. -/
def stage (d : Data) (a : Choice) (C : ℝ) : Data := by
  classical
  exact {d with
    scale := a.scale C
    Q := fun t q => if regular t then d.Q t q else -(a.scale C * d.band t q)}

namespace stage
variable {d : Data} {a : Choice} {C : ℝ}

theorem on_regular {t : ℝ} (h : regular t) :
    (stage d a C).Q t = d.Q t := by
  funext q
  simp [stage,h]

theorem off_regular {t : ℝ} (h : ¬regular t) (q : Label) :
    (stage d a C).Q₁ t q = 0 := by
  simp [Data.Q₁,stage,h,Data.band]

theorem radial (h : OpenRadial d.Q C) : OpenRadial (stage d a C).Q C where
  bound := by intro t ht q; rw [on_regular ht]; exact h.bound t ht q
  radial := by
    intro q
    exact (h.radial q).congr (fun t ht => congrFun (on_regular ht) q)
  transverse := by intro t ht; rw [on_regular ht]; exact h.transverse t ht

theorem round {I : Type*} {L : Filter I} {D : I → Data} {u : I → Choice} {d₀ : Data}
    (h : RoundLimit L D d₀ C) :
    RoundLimit L (fun i => stage (D i) (u i) C) d₀ C where
  radial := h.radial.mono (fun _ hi => radial hi)
  source := by
    intro t ht q
    refine (h.source t ht q).congr ?_
    intro z
    exact congrFun (on_regular ht).symm z.2
  flow := h.flow
  clairaut := h.clairaut

theorem calc_regular {κ M : ℝ} (h : RegularCalculation d κ M) :
    RegularCalculation (stage d a C) κ M := by
  intro c x hx hw he
  obtain ⟨t,q,G,A,B,ht,hpoint,hg,hQ,hlin,hrest⟩ := h c x hx hw he
  refine ⟨t,q,G,A,B,ht,hpoint,hg,?_,hlin,hrest⟩
  rw [on_regular ht]
  exact hQ

def model (m : Background.Model d) : Background.Model (stage d a C) :=
  ⟨m.inv,m.initial,m.N,m.large,m.latitudeCut,m.ψ,m.ε,m.width,m.εpos,m.width_pos,m.mix,
    m.component,m.metricFormula,m.flatPair⟩

def band (r : RawBand d) : RawBand (stage d a C) :=
  ⟨r.B,r.xx,r.tt,r.tx⟩

theorem bounded (h : OpenRadial d.Q C) (r : RawBand d) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |(stage d a C).Q₁ t q| ≤ K := by
  obtain ⟨K,hK,hbd⟩ := r.bounded
  refine ⟨|C| + |a.scale C| * K,?_⟩
  intro t _ q
  by_cases ht : regular t
  · unfold Data.Q₁
    rw [on_regular ht]
    refine (abs_add_le _ _).trans (add_le_add ((h.bound t ht q).trans (le_abs_self _)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbd t ht q) (abs_nonneg _)
  · rw [off_regular ht,abs_zero]
    positivity

theorem regularity (h : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q) regularLabels)
    (r : RawBand d) (n : ℕ) :
    ContDiffOn ℝ n (onLabel (stage d a C).Q₁) regularLabels := by
  have hu := (h n).add ((contDiffOn_const (c := a.scale C)).mul (r.smooth n))
  apply hu.congr
  rintro ⟨t,x⟩ hp
  let q : Label := ⟨x,hp.2⟩
  change onLabel _ (t,q.val) = onLabel d.Q (t,q.val) + a.scale C * onLabel d.band (t,q.val)
  rw [onLabel_eq,onLabel_eq,onLabel_eq,Data.Q₁,on_regular hp.1]
  rfl

end stage

/-- Geometric inputs independent of the selection of the quantitative
bounds. The only smoothness hypothesis on Q concerns Q itself. -/
structure Geometry (d : Data) where
  model : Background.Model d
  first : Variation d.h₁
  band : Variation d.kBand
  A : ℝ → Label ≃ Label
  charts : AngularCharts d.b A
  forward : AngularCharts.SmoothForward A
  backward : AngularCharts.SmoothInverse A
  velocities : AngularCharts.ChosenVelocities d.b A
  κ : ℝ
  M : ℝ
  pos : 0 < κ
  nonneg : 0 ≤ M
  coframes : Adapted d.g d.h₁ κ M
  regular : RegularCalculation d κ M
  smoothQ : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q) regularLabels

/-- Pole values and first jets at the scheduled amplitude. -/
structure EndJets (d : Data) (a : Choice) (C : ℝ) where
  ζ : Label → ℝ
  g : Isotopy d.b (a.angles d.δ d.b ζ)
  R : ℝ
  s : Speeds g a C R
  r : RawBand d
  left : ∀ q, r.B.value 0 q = s.L * d.b.clairaut q ^ 2
  right : ∀ q, r.B.value Real.pi q = s.L * d.b.clairaut (g.G (1/s.L) q) ^ 2
  poles : ∀ i q, PoleData i (g.source s.L i q)
    (fun t => r.tensor.jet i (d.b.φ t q))

theorem build {d : Data} {a : Choice} {C δ : ℝ}
    (h : Geometry d) (p : EndJets d a C)
    (hq : OpenRadial d.Q C) (hδ : d.δ ≤ δ) :
    Nonempty (Weighted.Construction (stage d a C) C δ) := by
  obtain ⟨K,hK⟩ := stage.bounded (a := a) hq p.r
  exact ⟨{
    model := stage.model h.model
    first := h.first
    band := h.band
    A := h.A
    charts := h.charts
    forward := h.forward
    backward := h.backward
    velocities := h.velocities
    κ := h.κ
    M := h.M
    pos := h.pos
    nonneg := h.nonneg
    coframes := h.coframes
    regular := stage.calc_regular h.regular
    budget := a.budget C _ rfl
    angles := a.angles d.δ d.b p.ζ
    isotopy := p.g
    tangential := (stage.band p.r).tensor
    amplitude := p.s.L
    speed₀ := p.s.M
    speedπ := p.s.P
    modes := p.s.modes (d := stage d a C) (ζ := p.ζ) (stage.band p.r).tensor rfl
      p.left p.right p.r.jets p.poles
    bound := K
    uniform := hK
    regularity := stage.regularity h.smoothQ p.r
    low := le_rfl
    controlled := a.controlled C _ rfl
    radius := hδ }⟩

theorem family {D : ℕ → Data} {u : ℕ → Choice} {d₀ : Data} {C δ : ℝ}
    (h : RoundLimit atTop D d₀ C)
    (p : ∃ᶠ n in atTop, Nonempty (Geometry (D n)) ∧
      Nonempty (EndJets (D n) (u n) C) ∧ (D n).δ ≤ δ) :
    FamilyAt d₀ δ := by
  refine ⟨fun n => stage (D n) (u n) C,C,stage.round h,?_⟩
  apply (p.and_eventually h.radial).mono
  rintro n ⟨⟨⟨hn⟩,⟨pn⟩,hδ⟩,hq⟩
  exact build hn pn hq hδ

end Twisted.Schedule

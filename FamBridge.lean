import FamLocal
import FamBudgetFamily

/-! Assemble the moving flow, Schur minimum and scheduled angular data.
The hypotheses here are geometric, in particular they do not assume the
strict moment inequalities for a non-round metric or convergence of the
minimized coefficients. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Atlas Weighted Hopf Filter Topology LabelExtension Schedule

structure Sequence (a κ C R : ℝ) (D : ℕ → Data) where
  ha : 0 < a
  hk : 0 < κ
  hc : 0 ≤ C
  P : ℕ → Probe.Domain → Probe
  ref : Probe.Domain → Probe
  pd : ∀ z ∈ regularLabels, (ref z).definite
  reference : ∀ t, regular t → ∀ q, Probe.source ref t q = Geo.base.Q t q
  reg : ∀ n, Probe.Regular (P n)
  uniform : ∀ n z, z ∈ regularLabels → Probe.Controlled κ C R (P n z)
  value : ∀ n, (D n).Q = Probe.source (P n)
  conv : ∀ t, regular t → ∀ q : Label,
    Tendsto (fun z : ℕ × Label => P z.1 (t,z.2.val)) (atTop ×ˢ 𝓝 q) (𝓝 (ref (t,q.val)))
  A : ℕ → ℝ → Label ≃ Label
  forward : ∀ n, AngularCharts.SmoothForward (A n)
  inverse : ∀ n, AngularCharts.SmoothInverse (A n)
  chart : ∀ n, (D n).b = cylinder ha (amplitude n) (forward n) (inverse n)

namespace Sequence
variable {a κ C R : ℝ} {D : ℕ → Data}

theorem round (f : Sequence a κ C R D) :
    RoundLimit atTop D Geo.base (R + ceilingLoss κ C) := by
  apply moving f.ha (fun n => by rw [f.chart];rfl) (fun n => by rw [f.chart];rfl)
  · apply Eventually.of_forall
    intro n
    rw [f.value n]
    exact (f.reg n).open_radial f.hk f.hc (f.uniform n)
  · intro t ht q
    simp_rw [f.value,← f.reference t ht q]
    exact Probe.value_limit (f.pd _ ⟨ht,q.property⟩)
      (Eventually.of_forall fun z => (f.reg z.1).pd (t,z.2.val) ⟨ht,z.2.property⟩)
      (f.conv t ht q)

theorem end_estimate (f : Sequence a κ C R D) {w : ℝ} (hw : EndMargin Geo.base w) :
    ∀ᶠ n in atTop, EndMargin (D n) w := f.round.transfer hw

structure Frames (d : Data) (κ C : ℝ) where
  model : Background.Model d
  first : Variation d.h₁
  band : Variation d.kBand
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe d.g d.h₁ κ C c p)
  regular : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p ≠ 0 →
    Nonempty (Coframe d.g d.h₁ κ C c p)
  flat : ∀ c x, x ∈ unitFrames d.g c → Atlas.w x.1 ≠ 0 →
    frameSection d.g d.h₁ 0 c x 0 ≤ 0 → Nonempty (Probe.Readout d κ C c x)

def geometry (f : Sequence a κ C R D) {n : ℕ} (g : Frames (D n) κ C) : Geometry (D n) where
  model := g.model
  first := g.first
  band := g.band
  A := f.A n
  charts := by rw [f.chart]; exact angular _ _ _ _
  forward := f.forward n
  backward := f.inverse n
  velocities := by rw [f.chart]; exact velocities _ _ _ _
  κ := κ
  M := C
  pos := f.hk
  nonneg := f.hc
  coframes := by
    intro c p hp
    by_cases hw : Atlas.w p = 0
    · exact g.core c p hp hw
    · exact g.regular c p hp hw
  regular := Probe.regular_calculation f.hk g.first g.flat
  smoothQ := by rw [f.value]; exact (f.reg n).on_sphere


theorem family (f : Sequence a κ C R D) {w : ℝ} {u : ℕ → Choice}
    (h : ∃ᶠ n in atTop, Nonempty (Frames (D n) κ C) ∧
      Nonempty (EndJets (D n) (u n) (R + ceilingLoss κ C)) ∧ (D n).δ ≤ w) :
    FamilyAt Geo.base w := by
  apply Schedule.family (u:=u) f.round
  apply h.mono
  rintro n ⟨⟨e⟩,hn⟩
  exact ⟨⟨f.geometry e⟩,hn⟩

theorem sufficient (f : Sequence a κ C R D) {w : ℝ} {u : ℕ → Choice}
    (h₀ : EndMargin Geo.base w)
    (h : ∃ᶠ n in atTop, Nonempty (Frames (D n) κ C) ∧
      Nonempty (EndJets (D n) (u n) (R + ceilingLoss κ C)) ∧ (D n).δ ≤ w) :
    StandardTarget := by
  obtain ⟨_,_,hh,hf⟩ := f.family h
  obtain ⟨n,⟨p⟩,hr,he⟩ := (hf.and_eventually (hh.radial.and (hh.transfer h₀))).exists
  obtain ⟨_,hk⟩ := p.estimate_from_bounds Geo.base_matched hr he
  exact standard_of_quadratic hk

end Sequence
end Twisted.Glide
end

import Twisted.MovingJet
import Twisted.MetricOpen

/-!
# Restricting the derivative estimates to the metric interval

The two variations need only be smooth symmetric compatible tensors.
The inverse used for curvature is determined by the metric.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted

structure DerivativeData (d : Data) (k : Atlas.Tensor) where
  ρ : ℝ
  δ : ℝ
  L : ℝ
  μ : ℝ
  B : ℝ
  C : ℝ
  radius_pos : 0 < ρ
  margin_pos : 0 < δ
  core_pos : 0 < L
  trace_pos : 0 < μ
  shift_bound : 1 ≤ B
  cubic_nonneg : 0 ≤ C
  first : Atlas.Variation d.h₁
  second : Atlas.Variation k
  jet : ℝ → Label → TiltJet
  identify : ∀ t q, regular t → d.Q t q = (jet t q).minimum
  cover : ∀ f : Atlas.Frame,
    let K := fun s => Atlas.sec (Atlas.family d.g d.h₁ k s) (Atlas.inverseField (Atlas.family d.g d.h₁ k s))
    Motion.Far (fun s => K s f) ρ δ C ∨
    Motion.Core (fun s => K s f) ρ L C ∨
    ∃ p : Motion.GraphPath d f,
      Motion.OnGraph p K (jet p.t p.q) (d.b.lin k p.t p.q) ρ μ B C

theorem DerivativeData.realize {d : Data} {k : Atlas.Tensor}
    (h : DerivativeData d k) (m : Background.Model d) :
    Nonempty (MovingJets d k) := by
  obtain ⟨r,hr,hm⟩ := m.initial.open_family h.first h.second
  refine ⟨{
    ρ := min r h.ρ
    δ := h.δ
    L := h.L
    μ := h.μ
    B := h.B
    C := h.C
    radius_pos := lt_min hr h.radius_pos
    margin_pos := h.margin_pos
    core_pos := h.core_pos
    trace_pos := h.trace_pos
    shift_bound := h.shift_bound
    cubic_nonneg := h.cubic_nonneg
    inv := fun s => Atlas.inverseField (Atlas.family d.g d.h₁ k s)
    metric := fun s hs hs' => hm s (by rw [abs_of_nonneg hs]; exact (lt_min_iff.mp hs').1)
    jet := h.jet
    identify := h.identify
    cover := ?_ }⟩
  intro f
  rcases h.cover f with hf | hc | ⟨p,hp⟩
  · exact Or.inl ⟨hf.1, fun s hs hs' => hf.2 s hs (lt_min_iff.mp hs').2⟩
  · obtain ⟨a,b,ha,hb,he⟩ := hc
    exact Or.inr (Or.inl ⟨a,b,ha,hb,fun s hs hs' => he s hs (lt_min_iff.mp hs').2⟩)
  · obtain ⟨h₁,h₂,h₃,h₄,he⟩ := hp
    exact Or.inr (Or.inr ⟨p,h₁,h₂,h₃,h₄,fun s hs hs' =>
      he s hs (lt_min_iff.mp hs').2⟩)

end Twisted
end

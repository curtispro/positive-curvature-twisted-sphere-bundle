import FamChosen

/-! Remaining geometric estimates with the charts and first variation fixed.
No chart, inverse, first variation or kernel identity is an input here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Schedule.Spin
open Atlas Glide Weighted Filter Topology LabelExtension

structure Tensors where
  g : ℕ → Atlas.Tensor
  k : ℕ → Atlas.Tensor
  P : ℕ → Probe.Domain → Probe

variable {u ρ κ C R B : ℝ} {P : ℕ → ℝ → Prop}

def datum {Y : Adaptive u ρ B P} (e : Y.Active) (T : Tensors) (n : ℕ) : Data :=
  { initial n Y.hu Y.hρ Y.hs with
    b := e.chart n
    g := T.g n
    kBand := T.k n
    h₁ := e.first n
    Q := Probe.source (T.P n) }

variable {Y : Adaptive u ρ (R + ceilingLoss κ C) P}

/-- These estimates have to hold at the same indices as the pole formulas. -/
structure FrameChecks (e : Y.Active) (T : Tensors) (n : ℕ) where
  model : Background.Model (datum e T n)
  band : Variation (T.k n)
  coframe : ∀ c p, p ∈ Metric.closedBall (0 : Atlas.X) 1 →
    Nonempty (Coframe (T.g n) (e.first n) κ C c p)
  flat : ∀ c x, x ∈ unitFrames (T.g n) c → Atlas.w x.1 ≠ 0 →
    frameSection (T.g n) (e.first n) 0 c x 0 ≤ 0 →
      Nonempty (Probe.Readout (datum e T n) κ C c x)

structure Checks (e : Y.Active) (T : Tensors) : Prop where
  hk : 0 < κ
  hc : 0 ≤ C
  smooth : ∀ n, Probe.Regular (T.P n)
  bounded : ∀ n z, z ∈ regularLabels → Probe.Controlled κ C R (T.P n z)
  frames : ∀ᶠ n in atTop, Nonempty (FrameChecks e T n)
  samples : ∀ t, ∀ ht : regular t, ∀ q : Label, ∃ f : ℕ × Label → Graph,
    (∀ z, (f z).p = T.P z.1 (t,z.2.val)) ∧
    ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label => (f z).poly v -
      Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
      (atTop ×ˢ 𝓝 q) (𝓝 0)

variable {e : Y.Active} {T : Tensors}

def Checks.realize (h : Checks e T) : Realization u ρ κ C R Y where
  D := datum e T
  hk := h.hk
  hc := h.hc
  P := T.P
  smooth := h.smooth
  bounded := h.bounded
  source _ := rfl
  A := e.A
  forward n := (e.diffeo n).1
  inverse n := (e.diffeo n).2
  chart _ := rfl
  width _ := rfl
  frames := h.frames.mono (by
    rintro n ⟨g⟩
    exact ⟨⟨g.model,e.variation n,g.band,fun c p hp _ => g.coframe c p hp,
      fun c p hp _ => g.coframe c p hp,g.flat⟩⟩)
  samples := h.samples

theorem FrameChecks.stationary {n : ℕ} (f : FrameChecks e T n)
    (c : Chart) (x : Triple) (hx : x ∈ unitFrames (T.g n) c) (hw : Atlas.w x.1 ≠ 0)
    (h : frameSection (T.g n) (e.first n) 0 c x 0 ≤ 0) :
    deriv (frameSection (T.g n) (e.first n) 0 c x) 0 = 0 := by
  obtain ⟨r⟩ := f.flat c x hx hw h
  exact (r.variation _ (e.variation n)).trans (e.kernel n r.t r.q r.regular)

theorem Checks.end_margin (h : Checks e T) (hm : EndMargin Geo.base ρ) :
    ∀ᶠ n in atTop, EndMargin (datum e T n) ρ :=
  h.realize.limit.transfer hm

def Poles (e : Y.Active) (T : Tensors) : Prop :=
  ∃ᶠ n in atTop, Nonempty ((Y.x n).Match (datum e T n)
    ⟨Y.hu,Y.hd,rfl,rfl⟩ rfl)

/-- An open sufficient condition, with the actual first tensor inserted. -/
def Remaining : Prop :=
  ∃ (u ρ κ C R : ℝ) (Q : ℕ → ℝ → Prop)
    (Y : Adaptive u ρ (R + ceilingLoss κ C) Q) (e : Y.Active) (T : Tensors),
      EndMargin Geo.base ρ ∧ Checks e T ∧ Poles e T

theorem standard_of_remaining (h : Remaining) : Atlas.StandardTarget := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,hc,hp⟩ := h
  exact hc.realize.sufficient hm hp

end Twisted.Schedule.Spin
end

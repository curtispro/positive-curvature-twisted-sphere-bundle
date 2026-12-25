import FamPassActual
import FamPassFollows
import FamRealMetricLimit

/-! Interior sample limits on the chosen family. The only hypothesis involving
the curvature calculation is the pointwise identity for the probe in its
own coframe. No convergence of curvatures or of graph coefficients is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Weighted Filter Topology

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def chosenAxes (ε r : ℕ → ℝ) (t : ℝ) (z : ℕ × Label) (i : Idx) : PointVec :=
  Metric10.coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
    (ε z.1) (r z.1) (t,z.2.val) (frameVelocity z.2 i)

theorem chosen_columns {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : regular t) (q : Label) (v : schurSpace) :
    Tendsto (fun z => slopeCols (chosenAxes Y ε r t z) v) (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v)) :=
  columns_limit ht (Metric10.coform_limit Y he hr hr₀ ht q) v

end Twisted.Pass

namespace Twisted.Schedule.Spin.Adaptive.Active
open Geo Geo.Koszul Weighted Filter Topology Pass LabelExtension
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)

def ReadsChosen : Prop :=
  ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
    e.Reads he hr P z.1 t ht z.2 (coLinear (chosenAxes Y ε r t z))

theorem matches_of_reads (hr₀ : Tendsto r atTop (𝓝 0)) (hm : e.ReadsChosen he hr P) :
    e.Matches he hr P :=
  e.matches_of_coframe he hr P (chosenAxes Y ε r)
    (fun _ ht q i => Metric10.coform_limit Y he hr hr₀ ht q i) hm

theorem samples_of_reads (hr₀ : Tendsto r atTop (𝓝 0)) (hm : e.ReadsChosen he hr P)
    (hs : ∀ n z, z ∈ regularLabels → ∀ v w, (P n z).B v w = (P n z).B w v)
    (hp : ∀ n, Probe.Regular (P n)) (t : ℝ) (ht : regular t) (q : Label) :
    ∃ f : ℕ × Label → Graph, (∀ z, (f z).p = P z.1 (t,z.2.val)) ∧
    ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label => (f z).poly v -
      Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
      (atTop ×ˢ 𝓝 q) (𝓝 0) :=
  e.moving_samples he hr P hr₀ (e.matches_of_reads he hr P hr₀ hm) hs hp t ht q

end Twisted.Schedule.Spin.Adaptive.Active
end

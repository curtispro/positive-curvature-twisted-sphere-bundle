import FamRealMetricFixed

/-! The regular coframe identities and the equality of the fixed
coefficient come from the chart calculation. The remaining estimates
concern only the cores and bounds on the explicit probes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Actual Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
local notation "P" => (Actual.probe e he hr)
local notation "D" => (datum e (e.tensors ε r (Actual.probe e he hr)))

def actual_raw (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
    (hK : Kills (Actual.six e he hr n (t,q.val) 0))
    {c : Chart} {x : X} (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    Raw (D n) c x (P n (t,q.val)) where
  L := e.basis n (ε n) (r n) c x
  metric := PacketChart.actual_metric e he hr n ht q hp ho
  back := PacketChart.actual_back e he hr n ht q hp ho hK
  first := PacketChart.actual_first e he hr n ht q hp ho

theorem actual_fixed_eq (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q) :
    (P n (t,q.val)).fixed = fixed (D n) t q :=
  PacketChart.actual_fixed e he hr n ht q ho

structure Estimates (n : ℕ) : Prop where
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe (D n).g (D n).h₁ κ C c p)
  kills : ∀ t, regular t → ∀ q : Label, Kills (Actual.six e he hr n (t,q.val) 0)
  bound : ∀ t, regular t → ∀ q : Label, |(P n (t,q.val)).fixed| ≤ R
  patches : ∀ t, regular t → ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
    Nonempty (Weights κ C η (Probe.side i (P n (s,q.val))))

theorem estimates_tests {n : ℕ} (ho : Oriented Y n) (h : e.Estimates he hr n) :
    e.Tests he hr n := by
  refine ⟨⟨h.core,?_,?_,h.bound,?_,h.patches⟩,h.kills⟩
  · intro t ht q c p hp _
    exact ⟨e.actual_raw he hr n ht q (ho t q) (h.kills t ht q) hp⟩
  · exact fun t ht q => e.actual_fixed_eq he hr n ht q (ho t q)
  · exact fun _ _ _ v w => adjusted_symm _ v w

theorem estimated (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, e.Estimates he hr n) : Atlas.StandardTarget :=
  e.tested he hr hρ hr₀ hk hc ((h.and (oriented_eventual Y)).mono
    (fun _ h => e.estimates_tests he hr h.2 h.1))

end Twisted.Schedule.Spin.Adaptive.Active
end

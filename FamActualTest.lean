import FamActualReads

/-! Smoothness, positivity and stationarity in both coframe conventions,
including the mixed-row condition for the graph computation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Twisted.LeafChart
open Atlas Weighted Filter Topology LabelExtension Hopf Hopf.AngularCharts

variable {d : Data} {κ C η R : ℝ} {P : Probe.Domain → Probe} {p : Probe}

theorem Weights.definite (w : Weights κ C η p) (hk : 0 < κ) (h : 0 < η) :
    p.definite := by
  intro v hv
  have hs := ScaledBlocks.mass_pos (h.trans_le w.radial.1) (h.trans_le w.weight.1) hv
  exact lt_of_lt_of_le (mul_pos (lt_min hk (by norm_num)) hs)
    (w.blocks.mass_bound (h.le.trans w.weight.1) v)

theorem Weights.side (i : Bool) (w : Weights κ C η (Probe.side i p))
    (hk : 0 < κ) (h : 0 < η) : p.definite ∧ p.H 5 5 = 0 := by
  have hp := w.definite hk h
  have hz := w.rows.flat
  cases i
  · exact ⟨hp,hz⟩
  · refine ⟨?_,?_⟩
    · intro v hv
      have hn : Probe.move v ≠ 0 := by
        intro he
        apply hv
        rw [← Probe.undo_move v,he,map_zero]
      have hpos : 0 < p.right.B (Probe.move v) (Probe.move v) := hp _ hn
      rwa [Probe.right_B,Probe.undo_move] at hpos
    · simpa [Probe.side,Probe.right,Probe.sign,Probe.idx] using hz

theorem Cover.definite (F : Cover d κ C R P) (hk : 0 < κ)
    (t : ℝ) (ht : regular t) (q : Label) :
    (P (t,q.val)).definite ∧ (P (t,q.val)).H 5 5 = 0 := by
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  exact Weights.side i (h.self_of_nhds q).some hk hη

end Twisted.LeafChart
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Actual Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    
local notation "P" => (Actual.probe e he hr)
local notation "D" => (datum e (e.tensors ε r (Actual.probe e he hr)))

def Tests (n : ℕ) :=
  Cover (D n) κ C R (P n) ∧ ∀ t, regular t → ∀ q : Label,
    Actual.Kills (Actual.six e he hr n (t,q.val) 0)

theorem tested (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, e.Tests he hr n) :
    Atlas.StandardTarget := by
  have ht := h.and (oriented_eventual Y)
  apply e.standard_cover he hr P hρ hr₀ hk hc
  · intro t h₁ q
    have hh : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
    filter_upwards [hh.eventually ht] with z hz
    obtain ⟨⟨F,H⟩,ho⟩ := hz
    exact Actual.reading e he hr z.1 h₁ z.2 (ho _ _) (H t h₁ z.2) (F.definite hk t h₁ z.2).2
  · filter_upwards [ht] with n hn
    obtain ⟨⟨F,_⟩,ho⟩ := hn
    exact ⟨Actual.regular_probe e he hr n ho
      (fun z hz => (F.definite hk _ hz.1 ⟨z.2,hz.2⟩).1),F⟩

end Twisted.Schedule.Spin.Adaptive.Active
end

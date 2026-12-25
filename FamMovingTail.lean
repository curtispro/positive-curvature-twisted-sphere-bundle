import FamMovingChosen

/-! It suffices to estimate a tail of the actual family. A fixed
earlier value of the label function is immaterial to all limits.
No geometric coframes or estimates are used at discarded indices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

theorem Matches.congr {e : Y.Active} {P P' : ℕ → Probe.Domain → Probe}
    {he : ∀ n, 0 < ε n} {hr : ∀ n, 0 < r n} (h : e.Matches he hr P)
    (hP : P =ᶠ[atTop] P') : e.Matches he hr P' := by
  intro t ht q v hv
  obtain ⟨Z,hZ,hL⟩ := h t ht q v hv
  refine ⟨Z,hZ,?_⟩
  have hh : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  filter_upwards [hL,hh.eventually hP] with z hz hp
  obtain ⟨L,hl,hc⟩ := hz
  refine ⟨L,?_,hc⟩
  unfold Reads
  rw [← show P z.1 = P' z.1 from hp]
  exact hl

theorem checks_tail (hr₀ : Tendsto r atTop (𝓝 0)) (hk : 0 < κ) (hc : 0 ≤ C)
    (hm : e.Matches he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Nonempty (Coefficients (D n) κ C R (P n))) :
    ∃ Z : ℕ → Probe.Domain → Probe, Checks e (e.tensors ε r Z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let Z := fun n => P (max N n)
  have hp : P =ᶠ[atTop] Z := (eventually_ge_atTop N).mono fun n hn => by
    simp only [Z,max_eq_right hn]
  have hf (n : ℕ) := (hN (max N n) (le_max_left _ _))
  have hs (n : ℕ) : Probe.Regular (Z n) := (hf n).1
  have hz (n : ℕ) (z : Probe.Domain) (hz : z ∈ regularLabels) :
      ∀ v w, (Z n z).B v w = (Z n z).B w v :=
    (hf n).2.some.symm z.1 hz.1 ⟨z.2,hz.2⟩
  refine ⟨Z,hk,hc,hs,fun n => (hf n).2.some.controlled hk,?_,
    e.moving_samples he hr Z hr₀ (hm.congr hp) hz hs⟩
  filter_upwards [eventually_ge_atTop N,hp] with n hn hn'
  apply e.frames ε r Z n (he n) (hr n) hk _ (hs n)
  have heq : datum e (e.tensors ε r Z) n = D n := by
    simp only [datum,tensors,hn']
  rw [heq,← hn']
  exact (hN n hn).2.some

theorem standard_tail (hρ : EndMargin Geo.base ρ)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hk : 0 < κ) (hc : 0 ≤ C)
    (hm : e.Matches he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Nonempty (Coefficients (D n) κ C R (P n))) :
    Atlas.StandardTarget := by
  obtain ⟨_,hZ⟩ := e.checks_tail he hr P hr₀ hk hc hm h
  exact standard_of_checks hZ hρ (fun _ => rfl)

end Twisted.Schedule.Spin.Adaptive.Active
end

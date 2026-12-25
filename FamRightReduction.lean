import FamRightGeometry

/-! Reduction for the actual nonround metric and the two chosen
variations. Only eventual coframe calculations enter. -/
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

theorem cover_limit (hr₀ : Tendsto r atTop (𝓝 0)) (hk : 0 < κ) (hc : 0 ≤ C)
    (hm : e.ReadsChosen he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Cover (D n) κ C R (P n)) :
    RoundLimit atTop D Geo.base (R + ceilingLoss κ C) := by
  apply Glide.moving (sq_pos_of_pos Y.hu) (fun _ => rfl) (fun _ => rfl)
  · exact h.mono fun n hn => hn.2.radial hn.1 hk hc
  intro t ht q
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let Z := fun n => P (max N n)
  have hp : P =ᶠ[atTop] Z := (eventually_ge_atTop N).mono fun n hn => by
    simp only [Z,max_eq_right hn]
  have hf (n : ℕ) := (hN (max N n) (le_max_left _ _))
  have hs (n : ℕ) : Probe.Regular (Z n) := (hf n).1
  have hz (n : ℕ) (z : Probe.Domain) (hz : z ∈ regularLabels) :
      ∀ v w, (Z n z).B v w = (Z n z).B w v :=
    (hf n).2.symm z.1 hz.1 ⟨z.2,hz.2⟩
  have hm' := (e.matches_of_reads he hr P hr₀ hm).congr hp
  obtain ⟨f,hf',hl⟩ := e.moving_samples he hr Z hr₀ hm' hz hs t ht q
  have hh := Graph.compare (a:=fun _ => 1) (fun _ => zero_lt_one) tol_pos tol_limit ht q hl
  refine hh.congr' ?_
  have ht' : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  filter_upwards [ht'.eventually hp] with z heq
  rw [hf',← show P z.1 = Z z.1 from heq]
  rfl

theorem standard_cover (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C) (hm : e.ReadsChosen he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Cover (D n) κ C R (P n)) :
    Atlas.StandardTarget := by
  have hL := e.cover_limit he hr P hr₀ hk hc hm h
  have hf : FamilyAt Geo.base ρ := by
    apply Schedule.family (u:=poleChoice Y) hL
    apply (even_frequently.and_eventually h).mono
    rintro n ⟨hn,hp,hc'⟩
    exact ⟨⟨e.geometry_from_cover P he hr n hk hc hc' hp⟩,
      certified_poles (e:=e) (T:=e.tensors ε r P) rfl hn,le_rfl⟩
  obtain ⟨_,_,hl,hf⟩ := hf
  obtain ⟨n,⟨p⟩,h₁,h₂⟩ := (hf.and_eventually (hl.radial.and (hl.transfer hρ))).exists
  obtain ⟨_,hk'⟩ := p.estimate_from_bounds Geo.base_matched h₁ h₂
  exact standard_of_quadratic hk'

end Twisted.Schedule.Spin.Adaptive.Active
end

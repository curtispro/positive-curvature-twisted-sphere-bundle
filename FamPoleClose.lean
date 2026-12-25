import FamPoleBridge
import FamPolePassage

/- The two prescribed pole jets are realized by the same compatible tensor,
   at every even index. Hence no pole-matching hypothesis enters the result. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Weighted Filter Topology

theorem certified_poles {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    {e : Y.Active} {T : Tensors} {n : ℕ} (hb : T.k n = e.band n) (hn : Even n) :
    Nonempty (EndJets (datum e T n) (poleChoice Y n) B) :=
  e.end_jets n T hb hn (BandJet.passage Y.hu Y.hρ (Y.x n).profile)

theorem even_frequently : ∃ᶠ n : ℕ in atTop, Even n := by
  rw [frequently_atTop]
  exact fun N => ⟨N+N,by omega,N,rfl⟩

variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop}
  {Y : Adaptive u ρ (R + ceilingLoss κ C) Q} {e : Y.Active} {T : Tensors}

theorem family_of_checks (h : Checks e T) (hb : ∀ n, T.k n = e.band n) :
    FamilyAt Geo.base ρ := by
  apply Schedule.family (u:=poleChoice Y) h.realize.limit
  apply (even_frequently.and_eventually h.realize.frames).mono
  rintro n ⟨hn,⟨g⟩⟩
  exact ⟨⟨h.realize.geometry g⟩,certified_poles (hb n) hn,(h.realize.width n).le⟩

theorem standard_of_checks (h : Checks e T) (hm : EndMargin Geo.base ρ)
    (hb : ∀ n, T.k n = e.band n) : Atlas.StandardTarget := by
  obtain ⟨_,_,hL,hf⟩ := family_of_checks h hb
  obtain ⟨n,⟨p⟩,hr,he⟩ := (hf.and_eventually (hL.radial.and (hL.transfer hm))).exists
  obtain ⟨_,hk⟩ := p.estimate_from_bounds Geo.base_matched hr he
  exact standard_of_quadratic hk

end Twisted.Schedule.Spin.Adaptive.Active
end

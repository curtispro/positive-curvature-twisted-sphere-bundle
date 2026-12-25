import FamPhysical
import FamClosing

/-! Simultaneous choice including smooth inverse angular maps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule.Spin
open Filter Topology Glide Weighted
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}

namespace Normal
theorem physical {ρ ε : ℝ} (n k : ℕ) (B R : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2) (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    ∃ t, ∃ ht : 0 < t, t < min 1 ε ∧ Small (initialSetup n hu hρ hs hd) k ε t ∧
    Both (initialSetup n hu hρ hs hd) t ∧
    ∃ X : Plan n u ρ B (smallChoice t ht), R < X.L ∧ Q (1/X.L) ∧
      Close X.G k ε (1/X.L) ∧ Close X.G k ε (-(1/X.L)) := by
  let h := initialSetup n hu hρ hs hd
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), Small h k ε t :=
    (eventually_small h he k).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < min 1 ε :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min zero_lt_one he))] with t ht hu
      exact ⟨ht,hu⟩
  obtain ⟨t,⟨ht,ht'⟩,hs',hb⟩ := (hl.and (hsmall.and ((changes h).filter_mono nhdsWithin_le_nhds))).exists
  let p := smallChoice t ht
  let f := (h.isotopy p).G
  have hc := close_gluing h p k he
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hz : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → Q s ∧ Close f k ε s ∧ Close f k ε (-s) := by
    filter_upwards [hQ,hc,hn.eventually hc] with s h₁ h₂ h₃
    exact fun hp => ⟨h₁ hp,h₂,h₃⟩
  obtain ⟨X,hL,hT,_⟩ := Plan.exists_plan n p B R hu hρ hs hd he hz
  exact ⟨t,ht,ht',hs',hb,X,hL,hT⟩

end Normal

def Adaptive.Active (Y : Adaptive u ρ B Q) : Prop :=
  ∀ n, Normal.Both (initialSetup n Y.hu Y.hρ Y.hs Y.hd) (Y.τ n)

theorem activated (B : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2)
    (hQ : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) :
    ∃ Y : Adaptive u ρ B Q, Y.Active := by
  have H := fun n : ℕ => Normal.physical n (n+4) B (n:ℝ) hu hρ hs hd (tol_pos n) (hQ n)
  have K := fun n => (H n).choose_spec.choose_spec
  have J := fun n => (K n).2.2.2.choose_spec
  exact ⟨⟨hu,hρ,hs,hd,fun n => (H n).choose, fun n => (H n).choose_spec.choose,
    fun n => ⟨(K n).1,(K n).2.1⟩,fun n => (K n).2.2.2.choose,
    fun n => (J n).1,fun n => (J n).2.1,fun n => (J n).2.2⟩,fun n => (K n).2.2.1⟩

theorem physical_selection :
    ∃ ρ u : ℝ, EndMargin Geo.base ρ ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < u ∧ u < ρ/2 ∧
      ∀ B : ℝ, ∀ P : ℕ → ℝ → Prop,
        (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → P n t) → ∃ Y : Adaptive u ρ B P, Y.Active := by
  obtain ⟨ρ,u,hm,hρ,hs,hu,hd,_⟩ := selection
  exact ⟨ρ,u,hm,hρ,hs,hu,hd,fun B _ hP => activated B hu hρ hs hd hP⟩

end Twisted.Schedule.Spin
end

import FamRayRegions
import FamEndFrameUniform
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}


def OrdinaryBound (u ρ : ℝ) (he : Valid ε) : Prop :=
  ∃ C b : ℝ, 0 < b ∧ ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active), ∀ᶠ n in atTop, ∀ j t, regular t → depth j t < b → ∀ q : Label,
      Ordinary C (depth j t) (Probe.side j (sample he e n (t,q.val))).H

theorem all_ends (he : Valid ε) (h : OrdinaryBound u ρ he) :
    ∃ C R b : ℝ, 0 < b ∧ ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), ∀ᶠ n in atTop, ∀ j t, regular t → depth j t < b → ∀ q : Label,
        Local C R (depth j t) (FamCollar.weight ε (tolerance n) (depth j t))
          (Probe.side j (sample he e n (t,q.val))) := by
  obtain ⟨C,b,hb,h⟩ := h
  obtain ⟨M,R,_,_,hm⟩ := axial
  obtain ⟨a,ha,hh⟩ := uniform_back
  refine ⟨max M C,R,min b (min a First9.width),
    lt_min hb (lt_min ha First9.width_spec.1),?_⟩
  intro B Q Y e
  filter_upwards [h e,hh e he,EndFrame.ready_eventual Y] with n h₁ h₂ h₃ j t ht hd q
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hd
  obtain ⟨hd',hs⟩ := lt_min_iff.mp hv
  exact local_of_bounds (pos ht j).le (weight_pos he (tol_pos n) (pos ht j)).le
    (hm e he n h₃ j t ht hs q) (h₁ j t ht hu q)
    (Actual.stationary_side e (ε:=fun _ => ε) (width he) tol_pos n ht q (h₃.orient _ _) j)
    (h₂ j t ht hd' q).1

theorem assembly (hm : EndMargin Geo.base ρ) (hρ : 0 < ρ) (hs : ρ < 1/4)
    (hu : 0 < u) (hd : u < ρ/2) (he : Valid ε)
    (h : OrdinaryBound u ρ he) : Atlas.StandardTarget := by
  obtain ⟨C₁,R₁,b,hb,h₁⟩ := all_ends he h
  let a := min b 1 / 2
  have ha : 0 < a := half_pos (lt_min hb one_pos)
  have hb' : a < min b 1 := half_lt_self (lt_min hb one_pos)
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp hb'
  obtain ⟨k,C₂,R₂,hk,h₂⟩ := TiltBound.on_bands u ρ he a ha ha₂
  obtain ⟨C₀,hC₀,h₀⟩ := Metric10.CoreBack.uniform hu
  let C := max C₀ (max C₁ C₂)
  let R := max R₁ R₂
  let κ := min k (1/100)
  have hk' : 0 < κ := lt_min hk (by norm_num)
  have hC' : 0 ≤ C := hC₀.trans (le_max_left _ _)
  obtain ⟨Y,e⟩ := activated (Q:=fun _ _ => True) (R + ceilingLoss κ C) hu hρ hs hd
    (fun _ => Eventually.of_forall (fun _ _ => trivial))
  refine e.estimated (ε:=fun _ => ε) (width he) tol_pos hm tol_limit hk' hC' ?_
  filter_upwards [h₀,h₁ e,h₂ e,Actual.kills_eventual e (ε:=fun _ => ε) (width he) tol_pos]
    with n hcenter hend hmid hkill
  have hr : Regions C κ R a ε (tolerance n) (sample he e n) := by
    constructor
    · intro i t ht ht' q
      exact (hend i t ht (ht'.trans_lt ha₁) q).mono (pos ht i).le
        (weight_pos he (tol_pos n) (pos ht i)).le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    · intro t ht hl hr q
      exact (hmid t ht hl hr q).mono (min_le_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
  exact ⟨hcenter e (min_le_right _ _) (le_max_left _ _) he.1 (tol_pos n),hkill,
    fun _ ht => hr.bound ⟨ha,ha₂.le⟩ ht,fun _ ht => hr.patches he (tol_pos n) ⟨ha,ha₂.le⟩ ht⟩

theorem standard_of_ordinary
    (h : ∀ {u ρ ε : ℝ}, 0 < u → ∀ he : Valid ε, OrdinaryBound u ρ he) : Atlas.StandardTarget := by
  obtain ⟨ρ,u,hm,hρ,hs,hu,hd,_⟩ := physical_selection
  obtain ⟨ε,he⟩ := TiltBound.exists_valid
  exact assembly hm hρ hs hu hd he (h hu he)

end Twisted.Inward
end

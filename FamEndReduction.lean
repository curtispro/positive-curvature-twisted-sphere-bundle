import FamEndCombine
import FamCoreBackResult
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
open scoped ContDiff
variable {ε r t x D κ C a R u ρ B : ℝ}

/-- The constants outside a shrinking neighborhood of the poles
are allowed to depend on the neighborhood. -/
def OnBands (u ρ : ℝ) (he : Valid ε) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ κ C R, 0 < κ ∧ MidControl u ρ κ C R a he

/-- Only the unscaled estimates are requested on the end intervals.
The collar width is chosen before the angular schedule. -/
def OnEnds (u ρ : ℝ) (he : Valid ε) : Prop :=
  ∃ D C R b : ℝ, 0 ≤ D ∧ 0 < b ∧ EndControl u ρ D C R b he

theorem standard (hm : EndMargin Geo.base ρ) (hρ : 0 < ρ) (hs : ρ < 1/4)
    (hu : 0 < u) (hd : u < ρ/2) (he : Valid ε)
    (hc : OnEnds u ρ he) (hi : OnBands u ρ he) : Atlas.StandardTarget := by
  obtain ⟨D,C₁,R₁,b,hD,hb,h₁⟩ := hc
  obtain ⟨a,ha,hab⟩ := shrink hD (lt_min hb zero_lt_one)
  obtain ⟨k,C₂,R₂,hk,h₂⟩ := hi a ha.1 (lt_min_iff.mp hab).2
  obtain ⟨C₀,hC₀,h₀⟩ := Metric10.CoreBack.uniform hu
  let C := max C₀ (max C₁ C₂)
  let R := max R₁ R₂
  let κ := min k (1/100)
  have hk' : 0 < κ := lt_min hk (by norm_num)
  have hC' : 0 ≤ C := hC₀.trans (le_max_left _ _)
  obtain ⟨Y,e⟩ := activated (Q:=fun _ _ => True) (R + ceilingLoss κ C) hu hρ hs hd
    (fun _ => Eventually.of_forall (fun _ _ => trivial))
  refine combine e he hm hk' hC' hD ha ?_ ?_
  · intro B Q Y' e'
    filter_upwards [h₀] with n hn
    exact hn e' (min_le_right _ _) (le_max_left _ _) he.1 (tol_pos n)
  filter_upwards [h₁ e,h₂ e] with n hend hmid
  constructor
  · intro i t ht ht' q
    have hpos : 0 < depth i t := by
      cases i
      · exact ht.1
      · exact sub_pos.mpr ht.2
    exact (hend i t ht (ht'.trans (lt_min_iff.mp hab).1.le) q).mono he (tol_pos n) hpos
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
  · intro t ht hl hr q
    exact (hmid t ht hl hr q).mono (min_le_left _ _)
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)

theorem standard_of_estimates (h : ∀ {ρ u ε : ℝ}, EndMargin Geo.base ρ →
    0 < ρ → ρ < 1/4 → 0 < u → u < ρ/2 → ∀ he : Valid ε,
      OnEnds u ρ he ∧ OnBands u ρ he) : Atlas.StandardTarget := by
  obtain ⟨ρ,u,hm,hρ,hs,hu,hd,_⟩ := physical_selection
  obtain ⟨ε,he⟩ := exists_valid
  exact standard hm hρ hs hu hd he (h hm hρ hs hu hd he).1 (h hm hρ hs hu hd he).2

end Twisted.TiltBound
end

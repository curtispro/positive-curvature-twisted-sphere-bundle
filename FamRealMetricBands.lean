import FamRealMetricTrackLower
import FamEndReduction
import FamPassStationary

/-! Simultaneous lower and upper estimates in the actual coframe on
all fixed regular bands, uniformly in every admissible schedule. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted Filter Topology Schedule Spin Pass.Band

theorem on_bands (u ρ : ℝ) {ε : ℝ} (he : Valid ε) : OnBands u ρ he := by
  intro a ha _
  have ha' := half_pos ha
  obtain ⟨κ,hκ,hl⟩ := FamCollar.compact_band ha'
  obtain ⟨C,R,_,_,hu⟩ := ref_bounds ha'
  refine ⟨κ/2,C,R,half_pos hκ,?_⟩
  intro B Q Y e
  have h₁ := Pass.Band.lower e (ε:=fun _ => ε) (width he) tol_pos tol_limit ha' hκ hl
  have h₂ := Pass.Band.upper e (ε:=fun _ => ε) (width he) tol_pos tol_limit ha' hu
  have h₃ := Actual.stationary_eventual e (ε:=fun _ => ε) (width he) tol_pos
  filter_upwards [h₁,h₂,h₃] with n hn hu hz t ht h₀ h₁ q
  let p : Pt := (⟨t,ht⟩,q)
  have hp : p ∈ region (a/2) :=
    ⟨⟨h₀,show t ≤ Real.pi - a/2 by linarith⟩,Set.mem_univ _⟩
  exact ⟨hn p hp,rows (hu p hp).1 (hz t ht q false),(hu p hp).2.le⟩

theorem standard_of_ends (h : ∀ {ρ u ε : ℝ}, EndMargin Geo.base ρ →
    0 < ρ → ρ < 1/4 → 0 < u → u < ρ/2 → ∀ he : Valid ε, OnEnds u ρ he) :
    Atlas.StandardTarget := by
  refine standard_of_estimates ?_
  intro ρ u ε hm hρ hs hu hd he
  exact ⟨h hm hρ hs hu hd he,on_bands u ρ he⟩

end Twisted.TiltBound
end

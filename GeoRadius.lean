import GeoSection
import GeoLevi

/-! A nonzero neighborhood of the special levels with both bounds.
No perturbed family is required for this conclusion. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology Weighted Atlas

/-- A reference record. Only the flow, Clairaut function and Q enter
the limiting comparisons. Auxiliary correction slots are unused. -/
def base : Data where
  b := Relabel.cylinder
  g := roundCylinder
  h₁ := First9.first
  kBand := 0
  Q := coefficient width
  scale := 0
  F := 0
  cut := 0
  β := 0
  δ := 1/8
  δpos := by norm_num
  δsmall := by norm_num

theorem base_comparison : Comparison base := round_comparison base
theorem base_bound : ∃ C, OpenRadial base.Q C := round_bound base
theorem base_matched : Matched (actualMeans base) := both_means

theorem radius :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ EndMargin base (2*r) := by
  obtain ⟨_,hQ⟩ := base_bound
  exact reference_radius hQ (fun _ => rfl) (fun _ _ _ => rfl) base_matched

theorem open_levels :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧
      ∀ q, (|roundClairaut q| ≤ 2*r ∨ 1-2*r ≤ |roundClairaut q|) →
        ∀ i, 1/2 < sectionMean width q i := radius

/-- One sufficiently narrow band suffices. Its width may be chosen
after the reference calculation, before constructing the perturbation. -/
theorem one_band :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ EndMargin base (2*r) ∧
      ∀ w, 0 < w → w ≤ r → FamilyAt base w → StandardTarget := by
  obtain ⟨r,hr,hs,h₀⟩ := radius
  refine ⟨r,hr,hs,h₀,?_⟩
  rintro w _ hw ⟨d,C,hl,hp⟩
  have hwin := hl.transfer (h₀.mono (show w ≤ 2*r by linarith))
  obtain ⟨n,⟨p⟩,hq,hm⟩ := (hp.and_eventually (hl.radial.and hwin)).exists
  obtain ⟨_,hk⟩ := p.estimate_from_bounds base_matched hq hm
  exact standard_of_quadratic hk

theorem suffices_frequently (h : ∃ᶠ w in 𝓝[>] (0:ℝ), FamilyAt base w) :
    StandardTarget := by
  obtain ⟨r,hr,_,_,h₀⟩ := one_band
  have H : ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < w ∧ w < r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨w,hp,hw,hwr⟩ := (h.and_eventually H).exists
  exact h₀ w hw (le_of_lt hwr) hp

end Twisted.Geo
end

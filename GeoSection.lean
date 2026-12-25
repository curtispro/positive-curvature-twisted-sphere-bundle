import GeoResult
import GeoAttained
import GeoConnection
import GeoDirections

/-! Attainment and the two actual period means with a single choice of width. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology Koszul
variable {t : ℝ}

/-- The first-kind curvature formula evaluated on every independent pair.
The six minors are in the order 01,02,03,21,31,23. -/
def sectionValues (ht : regular t) (q : Label) (g : Form) : Set ℝ :=
  {r | ∃ x y, minors x y ≠ 0 ∧
    r = wedgeSquare x y (firstCurvature ht q g) / area ht q g x y}

theorem sectionValues_eq (ht : regular t) (q : Label) (g : Form)
    (hg : (atMat ht q g).PosDef) :
    sectionValues ht q g = values ht q g := by
  have h : firstCurvature ht q g = curvature ht q g :=
    funext fun i => funext fun j => funext fun k => funext fun l =>
      firstCurvature_eq ht q hg.det_pos.ne' i j k l
  simp only [sectionValues,values,h,area_pos_iff ht q g hg]

theorem minimum_attained (δ : ℝ) (ht : regular t) (q : Label) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (atMat ht q (roundLine δ s)).PosDef ∧
      IsLeast (sectionValues ht q (roundLine δ s)) (fiberMin ht q (roundLine δ s)) := by
  filter_upwards [roundLine_pos δ ht q] with s hs
  rw [sectionValues_eq ht q _ hs]
  exact ⟨hs, fiber_attained ht q _ hs,
    fun _ hr => csInf_le (values_compact ht q _ hs).bddBelow hr⟩

theorem actual_limit (δ : ℝ) (ht : regular t) (q : Label) :
    Tendsto (fun s => sInf (sectionValues ht q (roundLine δ s)) / s^2)
      (𝓝[≠] 0) (𝓝 (coefficient δ t q)) := by
  apply (coefficient_limit δ ht q).congr'
  filter_upwards [(roundLine_pos δ ht q).filter_mono nhdsWithin_le_nhds] with s hs
  rw [sectionValues_eq ht q _ hs]
  rfl

theorem round_section :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ Atlas.Variation (h₁ δ) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (h₁ δ) t q = 0) ∧
      (∀ t (ht : regular t) (q : Label),
        (∀ᶠ s in 𝓝 (0 : ℝ), (atMat ht q (roundLine δ s)).PosDef ∧
          IsLeast (sectionValues ht q (roundLine δ s)) (fiberMin ht q (roundLine δ s))) ∧
        Tendsto (fun s => sInf (sectionValues ht q (roundLine δ s)) / s^2)
          (𝓝[≠] 0) (𝓝 (coefficient δ t q))) ∧
      (∃ C, OpenRadial (coefficient δ) C) ∧
      (∀ q i, sectionMean δ q i = gaugeMoment (h₁ δ) q i) ∧
      ∀ q, special q → 1/2 < sectionMean δ q .minus ∧ 1/2 < sectionMean δ q .plus := by
  refine ⟨width,width_spec.1,width_spec.2.1,first_variation,first_kernel,
    fun _ ht q => ⟨minimum_attained _ ht q,actual_limit _ ht q⟩,?_,
    period_identity width_spec.1 width_spec.2.1,both_means⟩
  rw [coefficient_eq]
  exact geomQ_open width_spec.1 width_spec.2.1

theorem explicit_means :
    ∃ N : ℕ, ∀ n ≥ N, 0 < explicitWidth n ∧ explicitWidth n < 1/4 ∧
      Atlas.Variation (explicitTensor n) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (explicitTensor n) t q = 0) ∧
      ∀ q, special q → 1/2 < sectionMean (explicitWidth n) q .minus ∧
        1/2 < sectionMean (explicitWidth n) q .plus := by
  simp only [sectionMean_eq]
  exact mean_sequence

end Twisted.Geo
end

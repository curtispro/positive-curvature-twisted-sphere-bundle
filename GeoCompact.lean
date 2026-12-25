import Mathlib

/-! Uniform positivity in the perturbation parameter on a compact sphere
of directions. Only local positivity in the product filter is required. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo.Koszul
open Filter Topology

theorem stable_pos (F : ℝ → (Fin 6 → ℝ) → ℝ)
    (hom : ∀ s a z, F s (a • z) = a^2 * F s z)
    (h : ∀ z, 0 < ‖z‖ →
      ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝 z, 0 < F p.1 p.2) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, z ≠ 0 → 0 < F s z := by
  let K := Metric.sphere (0 : Fin 6 → ℝ) 1
  have hc : IsCompact K := isCompact_sphere _ _
  have hu : ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝ˢ K, 0 < F p.1 p.2 := by
    apply hc.mem_prod_nhdsSet_of_forall
    intro z hz
    apply h
    rw [show ‖z‖ = 1 from by simpa [K,Metric.mem_sphere] using hz]
    exact zero_lt_one
  filter_upwards [hu.curry] with s hs
  intro z hz
  have he : ‖z‖⁻¹ • z ∈ K := by
    unfold K
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz
  have hp : 0 < F s (‖z‖⁻¹ • z) := hs.self_of_nhdsSet _ he
  rw [hom] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem stable_nonneg (F : ℝ → (Fin 6 → ℝ) → ℝ)
    (hom : ∀ s a z, F s (a • z) = a^2 * F s z)
    (h : ∀ z, 0 < ‖z‖ →
      ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝 z, 0 < F p.1 p.2) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, 0 ≤ F s z := by
  filter_upwards [stable_pos F hom h] with s hs
  intro z
  by_cases hz : z = 0
  · have he : F s 0 = 0 := by simpa using hom s 0 0
    rw [hz,he]
  · exact (hs z hz).le

end Twisted.Geo.Koszul
end

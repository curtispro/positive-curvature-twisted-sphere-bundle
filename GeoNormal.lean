import GeoKoszulBack

/-!
# The normal wedge of the round reference

All entries that couple 23 to first-order tilts vanish. Its diagonal
entry is strictly positive. The positive orbit contribution is evaluated
in the normalized radial variable x.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Geo.Koszul
open PolarCalculation
variable {t : ℝ} (ht : regular t) (q : Label)

attribute [local simp] gamma_back_00 gamma_back_01 gamma_back_02 gamma_back_03
  gamma_back_10 gamma_back_11 gamma_back_12 gamma_back_13
  gamma_back_20 gamma_back_21 gamma_back_22 gamma_back_23
  gamma_back_30 gamma_back_31 gamma_back_32 gamma_back_33

local macro "evaluate_normal" : tactic => `(tactic|
  simp [curvature,linear,pair_back,dir,bracket,← D_U,← D_L,← D_M])

theorem back_0223 : curvature ht q back 0 2 2 3 = 0 := by
  evaluate_normal

theorem back_0323 : curvature ht q back 0 3 2 3 = 0 := by
  evaluate_normal

theorem back_2123 : curvature ht q back 2 1 2 3 = 0 := by
  evaluate_normal

theorem back_3123 : curvature ht q back 3 1 2 3 = 0 := by
  evaluate_normal

theorem back_2302 : curvature ht q back 2 3 0 2 = 0 := by
  evaluate_normal

theorem back_2303 : curvature ht q back 2 3 0 3 = 0 := by
  evaluate_normal

theorem back_2321 : curvature ht q back 2 3 2 1 = 0 := by
  evaluate_normal

theorem back_2331 : curvature ht q back 2 3 3 1 = 0 := by
  evaluate_normal

theorem back_2323 : curvature ht q back 2 3 2 3 =
    ((f₁ t)^2 + (1-(f₂ t)^2))^2 - 4*(1-(f₂ t)^2) -
      f₁ t * f₂ t * deriv f₁ t * deriv f₂ t := by
  evaluate_normal
  ring

open Radial.Scaled in
private theorem normal_orbit_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < (Radial.Scaled.a x + (1-Radial.Scaled.b x))^2 - 4*(1-Radial.Scaled.b x) := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  have hP := (pos hx).2.2.2.1
  have he : (Radial.Scaled.a x + (1-Radial.Scaled.b x))^2 - 4*(1-Radial.Scaled.b x) =
      12*x^4*(1-x)^4/(P x)^2 := by
    unfold Radial.Scaled.a Radial.Scaled.b
    field_simp
    unfold Radial.Scaled.U Radial.Scaled.V Radial.Scaled.F Radial.Scaled.G Radial.Scaled.P Radial.Scaled.s
    ring
  rw [he]
  positivity

open Radial.Scaled in
private theorem normal_rate_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < p₁ x ∧ p₂ x < 0 := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,_⟩ := pos hx
  constructor
  · unfold p₁ p
    positivity
  · unfold p₂ Radial.Scaled.q
    rw [neg_mul,neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)

theorem back_2323_pos : 0 < curvature ht q back 2 3 2 3 := by
  have hx := Radial.Scaled.radial_interior ht
  obtain ⟨hr,hs⟩ := normal_rate_pos _ hx
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  have h₁ : 0 < deriv f₁ t := (f₁_derivative ht).deriv.symm ▸ mul_pos hr hf
  have h₂ : deriv f₂ t < 0 := (f₂_derivative ht).deriv.symm ▸ mul_neg_of_neg_of_pos hs hg
  rw [back_2323,f₁_sq ht,f₂_sq ht]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos (mul_pos hf hg) h₁) h₂).trans
    (normal_orbit_pos _ hx))

end Twisted.Geo.Koszul
end

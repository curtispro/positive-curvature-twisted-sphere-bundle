import GeoChange

/-! Linear and constant terms in the translated two-block quadratic form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open PolarCalculation

theorem cost_diff {r c a e g f k x y : ℝ} (h : 0 < r*a-c^2)
    (he : e = f + r*x + c*y) (hg : g = k + c*x + a*y) :
    cost r c a e g - cost r c a f k = x*(e+f) + y*(g+k) := by
  rw [cost,cost,he,hg]
  rw [← sub_div, div_eq_iff h.ne']
  ring

namespace Change
variable (h : Change)

theorem za_add (v w y a b c : R) :
    h.za (v+a) (w+b) (y+c) = h.za v w y + h.za a b c := by
  rw [za,za,za,D_add,U_add]
  ring

theorem zb_add (v w y a b c : R) :
    h.zb (v+a) (w+b) (y+c) = h.zb v w y + h.zb a b c := by
  rw [zb,zb,zb,D_add,U_add]
  ring

theorem aa_zero : aa h.gauged = 0 := by simp only [aa,gauged,bare,D_zero,L_zero,mul_zero,sub_zero]
theorem ab_zero : ab h.gauged = 0 := by simp only [ab,gauged,bare,D_zero,M_zero,mul_zero,sub_zero]

theorem aa_sum : aa h.raw + aa h.gauged = h.a1 := by rw [h.aa_eq,h.aa_zero,zero_add,add_zero]
theorem ab_sum : ab h.raw + ab h.gauged = h.a2 := by rw [h.ab_eq,h.ab_zero,zero_add,add_zero]
theorem ba_sum : ba h.raw + ba h.gauged = 2*D h.w + h.b1 := by
  rw [h.ba_eq]
  simp only [ba,gauged,bare,U_zero]
  ring
theorem bb_sum : bb h.raw + bb h.gauged = 2*D h.v + h.b2 := by
  rw [h.bb_eq]
  simp only [bb,gauged,bare,U_zero]
  ring
theorem ca_sum : ca h.raw + ca h.gauged = 4*U h.w - 8*h.v + h.c1 := by
  rw [h.ca_eq]
  simp only [ca,gauged,bare,L_zero]
  ring
theorem cb_sum : cb h.raw + cb h.gauged = 4*U h.v + 8*h.w + h.c2 := by
  rw [h.cb_eq]
  simp only [cb,gauged,bare,M_zero]
  ring

variable {t : ℝ} (ht : regular t) (q : Label)

theorem za_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) (v w y : R) :
    atR ht q (h.za v w y) = 4 * f₁ t^2 * f₂ t^2 * f₁ t * rowA ht q v w y := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  simp only [za,s,map_mul,map_sub,map_add,map_ofNat,map_one,hP,hQ,hD,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  ring

theorem zb_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) (v w y : R) :
    atR ht q (h.zb v w y) = 4 * f₁ t^2 * f₂ t^2 * f₂ t * rowB ht q v w y := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  simp only [zb,s,map_mul,map_sub,map_add,map_ofNat,map_one,hP,hQ,hD,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  ring

theorem sumE1_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) :
    atR ht q h.sumE1 = 4 * f₁ t^2 * f₂ t^2 * f₁ t * (E1 ht q h.raw + E1 ht q h.gauged) := by
  rw [sumE1,← h.aa_sum, ← h.ba_sum, ← h.ab_sum, h.za_add,map_add,
    h.za_scale ht q hP hQ hD,h.za_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumE2_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) :
    atR ht q h.sumE2 = 4 * f₁ t^2 * f₂ t^2 * f₂ t * (E2 ht q h.raw + E2 ht q h.gauged) := by
  rw [sumE2,← h.ab_sum, ← h.bb_sum, ← h.aa_sum, h.zb_add,map_add,
    h.zb_scale ht q hP hQ hD,h.zb_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumG1_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) :
    atR ht q h.sumG1 = 4 * f₁ t^2 * f₂ t^2 * f₁ t * (G1 ht q h.raw + G1 ht q h.gauged) := by
  rw [sumG1,← h.ba_sum, ← h.ca_sum, ← h.bb_sum, h.za_add,map_add,
    h.za_scale ht q hP hQ hD,h.za_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumG2_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) :
    atR ht q h.sumG2 = 4 * f₁ t^2 * f₂ t^2 * f₂ t * (G2 ht q h.raw + G2 ht q h.gauged) := by
  rw [sumG2,← h.bb_sum, ← h.cb_sum, ← h.ba_sum, h.zb_add,map_add,
    h.zb_scale ht q hP hQ hD,h.zb_scale ht q hP hQ hD,← mul_add]
  rfl

end Change
end Twisted.Geo
end

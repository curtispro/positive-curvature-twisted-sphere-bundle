import FamMetricPolar
import FamMetricRadial
/-! A nonsingular quadratic expression near either core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open Geo (roundCoeffs roundCylinder)
open Relabel (bilinear transform frame bilinear_pullback eval_bilinear θ_left θ_right dθ_left dθ_right)
private theorem pull_left {t : ℝ} (ht : t < 1) (q : Label) (v : Relabel.Frame) :
    bilinear (Relabel.pullback roundCoeffs) t q v v =
      v.dt ^ 2 + v.k ^ 2 + Gauge9.f₁sq t * v.i ^ 2 + Gauge9.f₂sq t * v.j ^ 2 := by
  rw [bilinear_pullback]
  simp [roundCoeffs,bilinear,transform,Relabel.C,Relabel.S,Relabel.rate,θ_left ht.le,dθ_left ht]
  ring

private theorem pull_right {t : ℝ} (ht : 2 < t) (q : Label) (v : Relabel.Frame) :
    bilinear (Relabel.pullback roundCoeffs) t q v v =
      v.dt ^ 2 + v.k ^ 2 + Gauge9.f₁sq (Real.pi-t) * v.i ^ 2 +
      Gauge9.f₂sq (Real.pi-t) * v.j ^ 2 := by
  rw [bilinear_pullback]
  simp [roundCoeffs,bilinear,transform,Relabel.C,Relabel.S,Relabel.rate,θ_right ht.le,dθ_right ht,
    show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring,Gauge9.f₂sq]
  ring

theorem length_regular (c : Chart) {p : E} (hw : w p ≠ 0) (hl : chartDepth c p < 1)
    (u : E) :
    let q := labelValue c p
    let V := fderiv ℝ (ambientCoords c) p u
    eval roundCylinder c p u u = V.1 ^ 2 + σ₃ q V.2 ^ 2 +
      Gauge9.f₁sq (chartDepth c p) * σ₁ q V.2 ^ 2 +
      Gauge9.f₂sq (chartDepth c p) * σ₂ q V.2 ^ 2 := by
  dsimp only
  rw [roundCylinder,eval_bilinear _ c hw]
  rw [chartDepth_eq c hw] at hl ⊢
  by_cases h : c.2 = true
  · simp only [if_pos h] at hl ⊢
    have hh : 2 < time c p := by linarith only [Real.pi_gt_three,hl]
    exact pull_right hh _ _
  · simp only [if_neg h] at hl ⊢
    exact pull_left hl _ _

def denom (y : ℝ) := y^2 + 4*y + 1

theorem denom_pos {y : ℝ} (hy : 0 ≤ y) : 0 < denom y := by unfold denom; positivity

/-- This formula has no division by the radial coordinate. -/
def cart (c : Chart) (p u : E) : ℝ :=
  let y := fiberSquare c p
  let d := fderiv ℝ (B c) p u
  (1 - y*(y+4)/denom y) * ((u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4) +
    (y+4)/denom y * σ₀ d d +
    (7-2*y-y^2)/((1+y)^2*denom y) * (σ₀ (B c p) d)^2 -
    (σ₂ (B c p) d)^2 / denom y

private theorem length_algebra (y h i j k : ℝ) (hy : 0 ≤ y) :
    (2 * (1 / (1+y) * h))^2 + k^2 + y*(y+4)/denom y*i^2 + (4*y+1)/denom y*j^2 =
    (1 - y*(y+4)/denom y) * (k^2 + j^2) +
    (y+4)/denom y * (h^2 + y*(i^2 + j^2 + k^2)) +
    (7-2*y-y^2)/((1+y)^2*denom y) * (y*h^2) -
    (y*j)^2 / denom y := by
  have hd := denom_pos hy
  field_simp
  unfold denom
  ring

private theorem spinor_algebra (q v : E) (x h : ℝ) (hq : σ₀ q q = 1) (hv : σ₀ q v = 0) :
    let d := x • v + h • q
    σ₀ d d = h^2 + x^2 * (σ₁ q v ^ 2 + σ₂ q v ^ 2 + σ₃ q v ^ 2) ∧
    σ₀ (x • q) d ^ 2 = x^2 * h^2 ∧ σ₂ (x • q) d = x^2 * σ₂ q v := by
  have he := σ_norm q v
  rw [hv,hq,zero_pow (by decide : 2 ≠ 0),zero_add,one_mul] at he
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (simp [σ₀]; ring)) h^2*hq + 2*x*h*hv
  · have hh : σ₀ (x • q) (x • v + h • q) = x*h := by
      linear_combination (norm := (simp [σ₀]; ring)) x*h*hq + x^2*hv
    rw [hh,mul_pow]
  · simp [σ₂]; ring

theorem cart_eq (c : Chart) {p : E} (hw : w p ≠ 0) (hl : chartDepth c p < 1) (u : E) :
    eval roundCylinder c p u u = cart c p u := by
  have hz : Gauge9.z (chartDepth c p) = r c p ^ 2 := by
    simp [Gauge9.z,Hopf.ρ,chartDepth,r,Real.tan_arctan]
  have ht : regular (chartDepth c p) := by
    rw [chartDepth_eq c hw]
    split
    · exact Gauge9.reflected_regular (time_regular c hw)
    · exact time_regular c hw
  obtain ⟨hd,ht'⟩ := radial_derivatives c hw u
  have hq : σ₀ (labelValue c p) (labelValue c p) = 1 := σ₀_unit (label c p hw)
  obtain ⟨ha,hb,hc⟩ := spinor_algebra _ _ (r c p) (fderiv ℝ (r c) p u) hq
    (ambient_tangent hw u)
  rw [length_regular c hw hl,cart]
  rw [Gauge9.f₁sq_eq ht,Gauge9.f₂sq_eq ht,hz,ht',hd,B_eq,ha,hb,hc,← base_length c hw,
    ← r_sq c p]
  exact length_algebra _ _ _ _ _ (sq_nonneg _)

theorem cart_smooth (c : Chart) (u : E) : ContDiff ℝ ∞ (fun p => cart c p u) := by
  have hs := B_smooth c
  have hd := (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))
  have ha : ContDiff ℝ ∞ (fun p => fderiv ℝ (B c) p u) := hd
  have hy := fiberSquare_smooth c
  have he := D_smooth c
  have hg : ContDiff ℝ ∞ (fun p => denom (fiberSquare c p)) := by unfold denom; fun_prop
  have hn (p : E) := denom_pos (fiberSquare_nonneg c p)
  have hm (p : E) := fiberSquare_nonneg c p
  have hj (p : E) := D_pos c p
  unfold cart σ₀ σ₂
  dsimp only
  fun_prop (disch := intro p; specialize hn p; specialize hm p; specialize hj p; positivity)

end Twisted.RoundAtlas
end

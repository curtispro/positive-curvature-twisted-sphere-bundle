import FamMetricFlatten
/-! Exact identification with the diagonal regular profiles, including the
intermediate region where the reference frame rotates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open FamCollar (left right χ)
open PolarCalculation (reflected)
open Kernel9 (Coeffs)
open Relabel (bilinear pullback transform)

variable {ε a t : ℝ}

def flatCoeffs (ε a : ℝ) : Coeffs :=
  ⟨1,0,0,0,1,0,0,(fun t _ => left ε a t ^ 2),0,(fun t _ => right ε a t ^ 2)⟩

theorem right_profile (ε a : ℝ) (ht : regular t) :
    right ε a t ^ 2 = Gauge9.f₂sq t + bump ε a t := by
  change Real.sqrt (RadialBlock.collar (χ ε a) t) ^ 2 = _
  rw [Real.sq_sqrt (FamCollar.positive_square ε a ht).le,
    RadialBlock.collar,bump,deficit_eq ht]
  ring

theorem left_profile (ε a : ℝ) (ht : regular t) :
    left ε a t ^ 2 = Gauge9.f₁sq t + bump ε a (reflected t) := by
  change right ε a (reflected t) ^ 2 = _
  rw [right_profile ε a (PolarCalculation.reflected_regular ht),reflected,Gauge9.f₂sq_reflect]

private theorem change_frame (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (q : Label) (v w : Relabel.Frame) :
    bump ε a (reflected t) * (transform t q v).i * (transform t q w).i +
      bump ε a t * (transform t q v).j * (transform t q w).j =
      bumpBoth ε a t * v.j * w.j := by
  rcases le_total t 1 with ht | ht
  · have hh : a ≤ reflected t := by unfold reflected; linarith [Real.pi_gt_three]
    simp [bumpBoth,bump_zero hε ha hh,transform,Relabel.C,Relabel.S,Relabel.θ_left ht]
  have hh := bump_zero hε ha (ha'.trans ht)
  rcases le_total 2 t with h | h
  · simp [bumpBoth,hh,transform,Relabel.C,Relabel.S,Relabel.θ_right h,
      show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring]
  · have hl : a ≤ reflected t := by unfold reflected; linarith [Real.pi_gt_three]
    simp [bumpBoth,hh,bump_zero hε ha hl]

private theorem bilinear_eq (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (ht : regular t) (q : Label) (v w : Relabel.Frame) :
    bilinear (pullback Geo.roundCoeffs) t q v w + bumpBoth ε a t * v.j * w.j =
      bilinear (pullback (flatCoeffs ε a)) t q v w := by
  rw [Relabel.bilinear_pullback,Relabel.bilinear_pullback,← change_frame hε ha ha' q v w]
  simp only [Geo.roundCoeffs,bilinear,flatCoeffs,left_profile ε a ht,right_profile ε a ht]
  ring

theorem eval_flattened (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (c : Chart) {p : E} (hw : w p ≠ 0) (u v : E) :
    eval (flattened ε a) c p u v =
      eval (pullback (flatCoeffs ε a)).tensor c p u v := by
  rw [flattened,Kernel9.eval_add,eval_regular c hw,Geo.roundCylinder,
    Relabel.eval_bilinear _ c hw,Relabel.eval_bilinear _ c hw,addition,
    Kernel9.eval_pair,Kernel9.value,dif_pos hw]
  exact bilinear_eq hε ha ha' (time_regular c hw) (label c p hw)
    (Relabel.frame (label c p hw) (fderiv ℝ (ambientCoords c) p u))
    (Relabel.frame (label c p hw) (fderiv ℝ (ambientCoords c) p v))

theorem atlasMatrix_flattened (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (ht : regular t) (q : Label) :
    Geo.atlasMatrix (flattened ε a) t q = Geo.coeffMatrix (flatCoeffs ε a) t q := by
  rw [← Geo.atlasMatrix_pullback ht q]
  have hw : w (Relabel.cylinder.point t q) ≠ 0 :=
    point_nonzero (ρ_pos ht) (Relabel.shift t q)
  ext i j
  rw [Geo.atlasMatrix,Geo.atlasMatrix,Matrix.of_apply,Matrix.of_apply,eval_flattened hε ha ha' _ hw]

theorem flattened_metric_family (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    {h k : Atlas.Tensor} (hh : Atlas.Variation h) (hk : Atlas.Variation k) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, |s| < radius →
      Atlas.IsMetric (Atlas.family (flattened ε a) h k s)
        (Atlas.inverseField (Atlas.family (flattened ε a) h k s)) :=
  (flattened_metric hε ha ha').open_family hh hk

end Twisted.RoundAtlas
end

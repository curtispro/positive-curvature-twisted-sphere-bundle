import FamRayAdj
import FamEndFrameAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff

open Actual Atlas PacketChart Hopf.AngularCharts


open ScaledBlocks (Mat perturbation axis scale)
open Twisted.Profile (dot)
open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)

theorem descale {R : Mat6} (hs : ∀ i j, R i j = R j i)
    {ε r z : ℝ} (he : 0 < ε) (hr : 0 < r) (hx : regular z)
    (hw : 0 < FamCollar.weight ε r z) (o : Angular) (m₁ m₂ : ℝ)
    (h : let d := diagScale (Real.sqrt (fSquared z)) (Real.sqrt (Metric10.coeff ε r z))
         ∀ i j, (radialJet ε r z o m₁ m₂).raw i j = R i j * prod d i * prod d j)
    (v : Vec) :
    adjusted R v v = scaled z (FamCollar.χ ε r z) (dot (FamCollar.χ ε r) z)
      (dot (dot (FamCollar.χ ε r)) z) o v := by
  let f := Real.sqrt (fSquared z)
  let b := Real.sqrt (Metric10.coeff ε r z)
  let w := FamCollar.weight ε r z
  have hf : 0 < f := Real.sqrt_pos.mpr (fs_pos hx)
  have hb : 0 < b := Real.sqrt_pos.mpr (coeff_pos ε r hx)
  have hf' (i : Fin 5) : factors f b i ≠ 0 := by
    fin_cases i <;> simp [factors,hf.ne',hb.ne']
  have hu (i j : Fin 5) (hij : i ≤ j) :
      adj R i j = normalized ε r z o i j * axis z w i * axis z w j := by
    apply mul_right_cancel₀ (hf' j)
    have H := (raised h i j hij).symm.trans (shifted_eq he hr hx hw o m₁ m₂ i j hij)
    change adj R i j * factors f b i * factors f b j =
      normalized ε r z o i j * (factors f b i * axis z w i) * (factors f b j * axis z w j) at H
    apply mul_right_cancel₀ (hf' i)
    linear_combination H
  have hall (i j : Fin 5) : adj R i j = normalized ε r z o i j * axis z w i * axis z w j := by
    rcases le_total i j with h|h
    · exact hu i j h
    rw [adj_symm R hs,hu j i h,norm_symm _ _ _ _ j i,mul_right_comm]
  rw [adj_form _ hs]
  change perturbation _ _ = perturbation (normalized ε r z o) (scale z w v)
  simp only [perturbation,hall,ScaledBlocks.axis_scale]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Twisted.Inward
end

import FamActualCoefficients

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)

local notation "L" => coLinear (chosenAxes Y ε r t (n,q))
local notation "A" => inverseBasis Y ε r n t q
local notation "m" => read ht q (metricField Y he hr n)
local notation "h₁" => read ht q (firstField e n)
local notation "p₀" => probe e he hr n (t,q.val)

include ht ho in
theorem first_six (x y : PointVec) :
    deriv (fun s : ℝ => wedgeSquare x y (curv (m+s • h₁))) 0 =
      form (p₀).H (wedge (L x) (L y)) := by
  have hd (i j : Weighted.Six) : DifferentiableAt ℝ
      (fun s => six e he hr n (t,q.val) s i j) 0 := by
    have h := mixedPair_smooth e he hr n ht q ho (Atlas.e (lead i)) (Atlas.e (tail i))
      (Atlas.e (lead j)) (Atlas.e (tail j)) 1
    exact (h.comp (f:=fun s => ((t,q.val),s)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt le_rfl
  simp_rw [raw_matrix e he hr n ht q ho x y]
  apply HasDerivAt.deriv
  unfold form
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (((hd i j).hasDerivAt.mul_const _).mul_const _)

include ho in
theorem fixed_six (x y : PointVec) (hx : L x = ![1,0,0,0]) (hy : L y = ![0,0,0,1]) :
    deriv (deriv (fun s : ℝ => wedgeSquare x y (curv (m+s • h₁)))) 0 / 2 =
      (p₀).fixed := by
  have h (s : ℝ) : wedgeSquare x y (curv (m+s • h₁)) =
      mixedPair e he hr n ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] ((t,q.val),s) := by
    rw [mixedPair,deformation_read e he hr n ht q,← hx,← hy]
    have hv (v : PointVec) : liftAxis Y ε r n (L v) (t,q.val) = v :=
      inverse_axis e he hr n ht q ho v
    rw [hv,hv]
    rfl
  simp_rw [h]
  rfl

include ho in
theorem reading (hK : Kills (six e he hr n (t,q.val) 0))
    (hz : (p₀).H 5 5 = 0) : ReadMatrix p₀ m h₁ L := by
  refine ⟨packet_invertible e he hr n ht q,packet_metric Y he hr n ht q ho,?_,
    first_six e he hr n ht q ho,fixed_six e he hr n ht q ho,hz⟩
  intro x y
  have h := raw_matrix e he hr n ht q ho x y 0
  rw [zero_smul,add_zero,adjusted_wedge hK] at h
  exact h

end Twisted.Actual
end

import FamActualMinor

/-! Explicit transverse matrix, derivative array and fixed coefficient.
Every entry uses only the chosen metric, the first tensor and the
chosen chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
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

def six (z : Probe.Domain) (s : ℝ) : Mat6 := fun i j =>
  mixedPair e he hr n (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j)) (z,s)

def probe (z : Probe.Domain) : Probe where
  B := adjusted (six e he hr n z 0)
  H := fun i j => deriv (fun s => six e he hr n z s i j) 0
  fixed := fixedProbe e he hr n z

theorem regular_probe (h : Oriented Y n)
    (hp : ∀ z ∈ regularLabels, (probe e he hr n z).definite) :
    Probe.Regular (probe e he hr n) where
  pd := hp
  matrix a b k := by
    have h' (i j : Weighted.Six) : ContDiffOn ℝ k
        (fun z => six e he hr n z 0 i j) regularLabels :=
      zeroPair_smooth e he hr n h (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) k
    have ha (a b : Vec) : ContDiffOn ℝ k (fun z => pair (six e he hr n z 0) a b)
        regularLabels :=
      (ContDiffOn.sum (fun (i : Fin 5) _ => ContDiffOn.sum (fun (j : Fin 5) _ =>
        (((h' i.castSucc j.castSucc).mul contDiffOn_const).mul contDiffOn_const)))).sub
        (((h' 5 3).add (h' 3 5)).mul contDiffOn_const)
    exact ((ha a b).add (ha b a)).div_const 2
  row i j k := firstPair_smooth e he hr n h (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) k
  fixed k := fixedProbe_smooth e he hr n h k

def inverseBasis (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) :=
  ((coMatrix (ambientAxes Y ε r n (t,q.val)))⁻¹).mulVecLin

local notation "L" => coLinear (chosenAxes Y ε r t (n,q))
local notation "A" => inverseBasis Y ε r n t q
local notation "m" => read ht q (metricField Y he hr n)
local notation "h₁" => read ht q (firstField e n)

include e he hr ht ho in
theorem inverse_axis (x : PointVec) : A (L x) = x :=
  (chosen_bijective e he hr n ht q ho).1 (liftAxis_eq e he hr n ht q ho (L x))

include ho in
theorem raw_matrix (x y : PointVec) (s : ℝ) :
    wedgeSquare x y (curv (m + s • h₁)) =
      form (six e he hr n (t,q.val) s) (wedge (L x) (L y)) := by
  have ha := six_formula A (L x) (L y) (m + s • h₁)
  rw [inverse_axis e he hr n ht q ho,inverse_axis e he hr n ht q ho] at ha
  have hm : six e he hr n (t,q.val) s = fun i j =>
      pairing (m + s • h₁) (left A i) (right A i) (left A j) (right A j) := by
    funext i j
    rw [six,mixedPair,deformation_read e he hr n ht q]
    rfl
  rw [hm]
  exact ha

end Twisted.Actual
end

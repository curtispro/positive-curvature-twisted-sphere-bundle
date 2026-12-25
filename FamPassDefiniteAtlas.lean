import FamPassDefinite

/-! Positivity is pointwise for every active parameter. The coframe
identification is uniform in the regular time and label for large indices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def axisSum (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) (v : PointVec) :=
  ∑ i, v i • axisVector e n t q i

include ht in
theorem pull_axisSum (v : PointVec) :
    Glide.pull (e.A n) t q (axisSum e n t q v) = tangentSum q v := by
  simp only [axisSum,map_sum,map_smul,axis_read ht q e n,tangentSum]

include ht in
theorem axisSum_nonzero {v : PointVec} (hv : v ≠ 0) : axisSum e n t q v ≠ 0 := by
  intro h
  apply tangentSum_nonzero q hv
  rw [← pull_axisSum e n ht q,h,map_zero]

theorem packet_atlas (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      Atlas.eval (e.background n (ε n) (r n)) ((e.chart n).chart t q) ((e.chart n).point t q)
        (axisSum e n t q x) (axisSum e n t q y) := by
  rw [packet_inner]
  have h := Metric10.read (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q (axisSum e n t q x) (axisSum e n t q y)
  rw [pull_axisSum e n ht q,pull_axisSum e n ht q] at h
  exact h.symm

include e in
theorem packet_positive : (Matrix.of (read ht q (metricField Y he hr n)).1).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    simp only [read,Matrix.of_apply,metricField_eq]
    exact Metric10.forms_symm _ _ _ _ _ _
  · intro v hv
    rw [star_trivial]
    have hp := (e.background_metric n (he n) (hr n)).definite
      ((e.chart n).chart t q) ((e.chart n).point t q) _ (axisSum_nonzero e n ht q hv)
    rw [← packet_atlas e he hr n ht q] at hp
    convert hp using 1
    simp only [Matrix.mulVec,dotProduct,inner,Finset.mul_sum,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

include e in
theorem packet_invertible : (Matrix.of (read ht q (metricField Y he hr n)).1).det ≠ 0 :=
  (packet_positive e he hr n ht q).det_pos.ne'

include e in
theorem packet_eventual : ∀ᶠ n in atTop, ∀ t, ∀ ht : regular t, ∀ q : Label,
    (Matrix.of (read ht q (metricField Y he hr n)).1).det ≠ 0 ∧
    ∀ x y, inner (read ht q (metricField Y he hr n)) x y =
      PureTrace.dot (coLinear (chosenAxes Y ε r t (n,q)) x)
        (coLinear (chosenAxes Y ε r t (n,q)) y) := by
  filter_upwards [Metric10.orient_eventual Y] with n hn t ht q
  exact ⟨packet_invertible e he hr n ht q,packet_metric Y he hr n ht q (hn t q)⟩

end Twisted.Pass
end

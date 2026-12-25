import FamCodaPair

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
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

def vector (e : Y.Active) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) (i : I4) :=
  axisSum e n t q (liftAxis Y ε r n (Atlas.e i) (t,q.val))

include ht in
theorem entries (i j : Weighted.Six) :
    A₀ i j = R4 g₀ (inverseField g₀) c₀ x₀
      (vector e ε r n t q (lead i)) (vector e ε r n t q (tail i))
      (vector e ε r n t q (lead j)) (vector e ε r n t q (tail j)) := by
  have hp : SamePoint c₀ x₀ c₀ x₀ := .refl _ _
  have hg := e.background_metric n (he n) (hr n)
  have hl : Link (e.A n) c₀ g₀ (metricField Y he hr n) :=
    link (e.diffeo n).1 hg (background_read e he hr n)
  have hm := hl.plane_pair ht (patch_at e n ht q hp) (assemble_span e n ht q hp)
    (packet_invertible e he hr n ht q)
  rw [six,mixedPair,deformation_read e he hr n ht q,zero_smul,add_zero,hm,
    fixed_point e n ht q hp]
  simp only [assemble_eq e n ht q hp,chartChange_refl,fderiv_id,ContinuousLinearMap.id_apply]
  rfl

include ht he hr ho in
theorem vector_axes : vector e ε r n t q 0 = (e.chart n).T t q ∧
    vector e ε r n t q 3 = (e.chart n).X t q := by
  have hh := Metric10.regBasis_axes (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q
  let L := Metric10.regBasis ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) (e.A n) c₀ x₀
  have h (i : I4) : L (vector e ε r n t q i) = Atlas.e i := by
    have h₁ := liftAxis_eq e he hr n ht q ho (Atlas.e i)
    rw [coLinear_chart e n ht q] at h₁
    exact h₁
  have hi : Function.Injective L := by
    intro x y hxy
    obtain ⟨u,rfl⟩ := (axis_bijective e n ht q).2 x
    obtain ⟨v,rfl⟩ := (axis_bijective e n ht q).2 y
    have heq : coLinear (chosenAxes Y ε r t (n,q)) u = coLinear (chosenAxes Y ε r t (n,q)) v := by
      rw [coLinear_chart e n ht q,coLinear_chart e n ht q]
      exact hxy
    rw [(chosen_bijective e he hr n ht q ho).1 heq]
  exact ⟨hi ((h 0).trans hh.1.symm),hi ((h 3).trans hh.2.symm)⟩

end Twisted.Actual
end

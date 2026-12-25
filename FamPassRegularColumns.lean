import FamPassRegularPacket

/-! Ambient inverse columns for an arbitrary constant vector of the moving
orthonormal frame. Their restrictions give the exact plane lifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology
open scoped ContDiff
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

theorem invColumn_smooth {F : Domain → Idx → PointVec} {x : Domain}
    (h : ContDiffAt ℝ ∞ F x) (hd : (coMatrix (F x)).det ≠ 0) (v : PointVec) :
    ContDiffAt ℝ ∞ (fun y => invColumn (F y) v) x := by
  apply contDiffAt_infty.mpr
  intro k
  have he : ∀ i j, ContDiffAt ℝ k (fun y => coMatrix (F y) i j) x := by
    intro i j
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_infty.mp h k) j) i
  have hm := Atlas.inverse_contDiffAt (M:=fun y => coMatrix (F y)) he hd
  apply contDiffAt_pi.mpr
  intro i
  unfold invColumn Matrix.mulVec dotProduct
  exact ContDiffAt.sum fun j _ => (hm i j).mul contDiffAt_const

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def OrientedAt (Y : Adaptive u ρ B Q) (n : ℕ) (t : ℝ) (q : Label) :=
  0 < Metric10.orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)

def Oriented (Y : Adaptive u ρ B Q) (n : ℕ) :=
  ∀ t, ∀ q : Label, OrientedAt Y n t q

theorem oriented_eventual (Y : Adaptive u ρ B Q) : ∀ᶠ n in atTop, Oriented Y n :=
  Metric10.orient_eventual Y

variable (ho : OrientedAt Y n t q)

def ambientAxes (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (x : Domain) (i : Idx) :=
  Metric10.coform ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) x (velocity i x)

theorem ambientAxes_eq (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) :
    ambientAxes Y ε r n (t,q.val) = chosenAxes Y ε r t (n,q) := rfl

include ht ho he hr in
theorem ambientAxes_smooth : ContDiffAt ℝ ∞ (ambientAxes Y ε r n) (t,q.val) := by
  apply contDiffAt_pi.mpr
  intro i
  have h := Metric10.coform_smooth (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (he n) (hr n)
    (z:=((t,q.val),velocity i (t,q.val))) ht ho
  exact h.comp (f:=fun x : Domain => (x,velocity i x)) (t,q.val) (contDiffAt_id.prodMk (contDiff_infty.mpr (velocity_all i)).contDiffAt)

include e ht ho he hr in
theorem chosen_det : (coMatrix (chosenAxes Y ε r t (n,q))).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact (chosen_bijective e he hr n ht q ho).1

def liftAxis (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (v : PointVec) (x : Domain) : PointVec :=
  invColumn (ambientAxes Y ε r n x) v

include e ht ho he hr in
theorem liftAxis_smooth (v : PointVec) :
    ContDiffAt ℝ ∞ (liftAxis Y ε r n v) (t,q.val) :=
  by
    apply invColumn_smooth (ambientAxes_smooth he hr n ht q ho)
    rw [ambientAxes_eq]
    exact chosen_det e he hr n ht q ho

include e ht ho he hr in
theorem liftAxis_eq (v : PointVec) :
    coLinear (chosenAxes Y ε r t (n,q)) (liftAxis Y ε r n v (t,q.val)) = v :=
  by
    rw [liftAxis,ambientAxes_eq]
    exact column_spec (chosen_det e he hr n ht q ho) v

end Twisted.Pass
end

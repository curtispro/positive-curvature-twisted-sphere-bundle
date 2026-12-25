import FamReturnFirst
import FamBandGlue

/-! A concrete deformed first variation before the two additional
    normal rotations and the four mixed gauge terms. This includes the
    nontrivial contact deformation in the angular gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Schedule.Spin.Plan
open Glide Resonant Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}
variable (x : Plan n u ρ C p)

def preTilt : Gluing (u^2) (amplitude n) where
  l _ := 0
  r _ := 0
  Q q := x.glue 2 q
  R := labelExt x.glue 2
  leftSmooth _ := contDiff_const
  rightSmooth _ := contDiff_const
  mapSmooth := labelExt_smooth x.glue_smooth.1
    (t:=2) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩
  restrict := labelExt_eq x.glue 2
  leftInv _ _ := rfl
  rightInv _ _ := rfl
  commutes t q := by
    rw [x.glue_right le_rfl,x.glue_right le_rfl,x.G_spin,
      ← flow_add (sq_pos_of_pos x.hu),add_comm,flow_add (sq_pos_of_pos x.hu)]

theorem preTilt_ends : Ends x.glue x.preTilt := by
  constructor
  · intro t _ ht q
    simp only [preTilt,neg_zero,End8.spinI_zero]
    exact x.glue_left (by linarith) q
  · intro t _ ht q
    simp only [preTilt,neg_zero,End8.spinI_zero]
    rw [x.glue_right (by linarith [Real.pi_gt_three] : 2 ≤ t),x.glue_right le_rfl]

def kFirst : Atlas.Tensor :=
  x.preTilt.first (sq_pos_of_pos x.hu) x.glue_smooth.1 x.glue_smooth.2
    (returns (sq_pos_of_pos x.hu) (large n))

theorem kFirst_variation : Atlas.Variation x.kFirst :=
  x.preTilt.first_variation _ _ _ _

theorem kFirst_kernel (t : ℝ) (q : Label) (ht : regular t) :
    x.angularCylinder.lin x.kFirst t q = 0 :=
  x.preTilt.first_kernel _ _ _ _ x.preTilt_ends t q ht

theorem kFirst_core (c : Atlas.Chart) (w : Atlas.X) (hw : Atlas.w w = 0) :
    ∀ᶠ y in 𝓝 w, ∀ i j, x.kFirst c y i j =
      Glide.Lift.tangential (u^2) (amplitude n) c y i j :=
  x.preTilt.first_germ _ _ _ _ c w hw

theorem kFirst_XX (t : ℝ) (q : Label) (ht : regular t) :
    x.angularCylinder.pull x.kFirst x.angularCylinder.X x.angularCylinder.X t q =
      Kernel9.bMinus t * End8.minus q + Kernel9.bPlus t *
        End8.plus (flow (u^2) (amplitude n) (Real.pi/4) (x.G (1/x.L) q)) := by
  have he := (x.preTilt.first_entries (sq_pos_of_pos x.hu) x.glue_smooth.1
    x.glue_smooth.2 (returns (sq_pos_of_pos x.hu) (large n)) x.preTilt_ends).xx t q ht
  refine he.trans ?_
  simp only [Kernel9.kXX,Gluing.Fm,Gluing.Fp,preTilt,Return7.tilted,Real.cos_zero,
    Real.sin_zero,one_mul,zero_mul,sub_zero,x.glue_right (t:=2) le_rfl]

end Twisted.Schedule.Spin.Plan

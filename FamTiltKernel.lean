import FamTiltEnds
import FamTiltNormal

/-! The selected normal shifts and the selected contact deformation in
    the same smooth cylinder. The end identifications follow directly
    from the cutoff formulas. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Schedule.Spin.Plan
open Glide Resonant Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}
variable (x : Plan n u ρ C p) {s : ℝ} (hs : |s| < 1)

def normShift (i : Side) (s : ℝ) : Atlas.X → ℝ :=
  Normal.ambient (initialSetup n x.hu x.hρ x.hs x.h) i s

theorem normShift_eq (i : Side) (s : ℝ) (q : Label) :
    x.normShift i s q.val = Normal.shift (initialSetup n x.hu x.hρ x.hs x.h) i s q :=
  Normal.ambient_eq _ _ _ _

def tiltData : Gluing (u^2) (amplitude n) where
  l := x.normShift .minus s
  r := x.normShift .plus s
  Q := x.preTilt.Q
  R := x.preTilt.R
  restrict := x.preTilt.restrict
  mapSmooth := x.preTilt.mapSmooth
  commutes := x.preTilt.commutes
  leftSmooth := Normal.ambient_smooth (initialSetup n x.hu x.hρ x.hs x.h) .minus hs
  rightSmooth := Normal.ambient_smooth (initialSetup n x.hu x.hρ x.hs x.h) .plus hs
  leftInv := Normal.ambient_inv (initialSetup n x.hu x.hρ x.hs x.h) .minus s
  rightInv := Normal.ambient_inv (initialSetup n x.hu x.hρ x.hs x.h) .plus s

variable (l : TiltFamily (x.normShift .minus s)) (r : TiltFamily (x.normShift .plus s))

def tiltAtlas := tiltedAtlas l r x.glue

theorem tiltAtlas_smooth : SmoothForward (x.tiltAtlas l r) ∧ SmoothInverse (x.tiltAtlas l r) :=
  tiltedAtlas_smooth l r x.glue_smooth

theorem tiltEnds : Ends (x.tiltAtlas l r) (x.tiltData hs) := by
  constructor
  · intro t _ ht q
    rw [tiltAtlas,tilted_left _ _ _ (by linarith),x.glue_left (by linarith)]
    rfl
  · intro t _ ht q
    have hh : 2 ≤ t := by linarith [Real.pi_gt_three]
    rw [tiltAtlas,tilted_right _ _ _ hh,x.glue_right hh]
    change _ = End8.spinI (-x.normShift .plus s (x.glue 2 q).val) (x.glue 2 q)
    rw [x.glue_right le_rfl]


def tiltCylinder : Cylinder :=
  cylinder (sq_pos_of_pos x.hu) (amplitude n) (x.tiltAtlas_smooth l r).1 (x.tiltAtlas_smooth l r).2

def tiltFirst : Atlas.Tensor :=
  (x.tiltData hs).first (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n))

theorem tilt_variation : Atlas.Variation (x.tiltFirst hs l r) :=
  (x.tiltData hs).first_variation (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n))

theorem tilt_kernel (t : ℝ) (q : Label) (ht : regular t) :
    (x.tiltCylinder l r).lin (x.tiltFirst hs l r) t q = 0 :=
  (x.tiltData hs).first_kernel (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n))
      (x.tiltEnds hs l r) t q ht

theorem tilt_core (c : Atlas.Chart) (w : Atlas.X) (hw : Atlas.w w = 0) :
    ∀ᶠ y in 𝓝 w, ∀ i j, x.tiltFirst hs l r c y i j =
      Glide.Lift.tangential (u^2) (amplitude n) c y i j :=
  (x.tiltData hs).first_germ (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n)) c w hw

end Twisted.Schedule.Spin.Plan

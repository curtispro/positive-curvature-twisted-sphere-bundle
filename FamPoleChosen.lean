import FamPoleRead

/- A simultaneous band tensor for every member of the selected sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin
open Glide Resonant BandRealization Filter Topology

namespace Plan
variable {n : ℕ} {u ρ C : ℝ} {p : Choice} (x : Plan n u ρ C p)

def normalJet : BandJet.Bundle := BandJet.bundle x.hu x.hρ x.profile
def band := x.normalJet.tensor x.L (u^2) (amplitude n)

theorem band_variation : Atlas.Variation x.band :=
  x.normalJet.variation x.L (sq_pos_of_pos x.hu) (amplitude n)

end Plan

namespace Adaptive.Active
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active) (n : ℕ)

def band (_e : Y.Active) (n : ℕ) : Atlas.Tensor := (Y.x n).band

include e in
theorem band_variation : Atlas.Variation (e.band n) := (Y.x n).band_variation

def ends : Gluing (u^2) (amplitude n) := (Y.x n).tiltData (bound Y n)

def lower (_e : Y.Active) (n : ℕ) : Pole := (Y.x n).normalJet.lo (Y.x n).L (ends (Y:=Y) n)

def upper (_e : Y.Active) (n : ℕ) : Pole := (Y.x n).normalJet.hiPole (Y.x n).L (ends (Y:=Y) n)

variable {T : Tensors}

theorem band_pulls (hT : T.k n = e.band n) :
    BandJet.width.Pulls (e.lower n) (e.upper n) (datum e T n) :=
  (Y.x n).normalJet.pulls (Y.x n).L (ends (Y:=Y) n) (sq_pos_of_pos Y.hu)
    (e.diffeo n).1 (e.diffeo n).2 rfl hT
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))

theorem lower_K (q : Label) :
    (e.lower n).K q.val = (Y.x n).L * roundClairaut q ^ 2 := rfl

theorem upper_K (q : Label) :
    (e.upper n).K q.val =
      (Y.x n).L * roundClairaut ((Y.x n).G (1/(Y.x n).L) q) ^ 2 := by
  rw [upper,BandJet.Bundle.right_val]
  change _ * roundClairaut ((Y.x n).glue 2 q) ^ 2 = _
  rw [(Y.x n).glue_right le_rfl]
  exact congrArg (fun x : ℝ => (Y.x n).L * x ^ 2) (conserved _ _ _ _)

def sample (Y : Adaptive u ρ B Q) (n : ℕ) (i : Side) (q : Label) (t : ℝ) :=
  (Y.x n).normalJet.rotated i ((Y.x n).normShift i (Y.τ n) q.val)
    (flow (u^2) (amplitude n) t q).val

theorem lower_J (q : Label) (t : ℝ) :
    (e.lower n).J ((e.chart n).φ t q).val = sample Y n .minus q t := by
  change (e.lower n).J (flow (u^2) (amplitude n) t q).val = _
  rw [lower,BandJet.Bundle.left_jet,Gluing.leftInv]
  rfl

theorem upper_J (q : Label) (t : ℝ) :
    (e.upper n).J ((e.chart n).φ t q).val =
    sample Y n .plus ((Y.x n).G (1/(Y.x n).L) q) (Real.pi/4+t) := by
  change (e.upper n).J (flow (u^2) (amplitude n) t q).val = _
  rw [upper,BandJet.Bundle.right_jet,Gluing.commutes,Gluing.rightInv]
  let x := Y.x n
  change x.normalJet.rotated .plus ((ends (Y:=Y) n).r (x.glue 2 q).val)
      (flow _ _ t (x.glue 2 q)).val = _
  rw [x.glue_right le_rfl,Gluing.rightInv,←flow_add (sq_pos_of_pos Y.hu),add_comm t]
  rfl

end Adaptive.Active
end Twisted.Schedule.Spin
end

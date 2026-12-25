import SumPuncture
import SumInversion

/-! Punctured projective charts on the two sides of the neck. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth


def radialChart (b : Bool) : X ≃ₜ X := if b then Homeomorph.refl X else
  ⟨⟨flip,unflip,unflip_flip,flip_unflip⟩, flip_smooth.continuous, unflip_smooth.continuous⟩

theorem radialChart_smooth (b : Bool) : ContDiff ℝ ∞ (radialChart b) := by
  cases b
  · exact flip_smooth
  · exact contDiff_id

theorem radialChart_symm_smooth (b : Bool) : ContDiff ℝ ∞ (radialChart b).symm := by
  cases b
  · exact unflip_smooth
  · exact contDiff_id

def inChart (b a : Bool) (p : X) : BlowUp := affine (a,b) (radialChart b p)

theorem pc_inChart {a d : Bool} {p q : X} (b : Bool) :
    pc a p = pc d q ↔ inChart b a p = inChart b d q := by
  cases b
  · exact pc_eq.trans flip_compat
  · exact pc_eq

def sideMap (b : Bool) (x : Piece) : BlowUp :=
  inChart b (pc_cover x).choose (pc_cover x).choose_spec.choose

theorem sideMap_pc (b a : Bool) (p : X) : sideMap b (pc a p) = inChart b a p :=
  (pc_inChart b).mp (pc_cover (pc a p)).choose_spec.choose_spec

theorem sideMap_injective (b : Bool) : Function.Injective (sideMap b) := by
  intro x y
  obtain ⟨a,p,rfl⟩ := pc_cover x
  obtain ⟨d,q,rfl⟩ := pc_cover y
  rw [sideMap_pc,sideMap_pc]
  exact (pc_inChart b).mpr

theorem sideMap_continuous (b : Bool) : Continuous (sideMap b) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a,p,rfl⟩ := pc_cover x
  apply (pc_embedding a).continuousAt_iff.mp
  rw [show sideMap b ∘ pc a = affine (a,b) ∘ radialChart b from funext (sideMap_pc b a)]
  exact ((affine_continuous (a,b)).comp (radialChart b).continuous).continuousAt

theorem sideMap_mixed (a d : Bool) (p q : X) :
    sideMap true (pc a p) = sideMap false (pc d q) ↔
      w p ≠ 0 ∧ pc a (unflip (changeFiber p)) = pc d q := by
  rw [sideMap_pc,sideMap_pc,pc_eq]
  exact flip_mixed

end Twisted.Incidence.SumModel
end

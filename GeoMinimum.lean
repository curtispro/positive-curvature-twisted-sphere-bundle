import GeoLie

/-!
# The graph coefficient on the regular round cylinder

Coordinates in the orthonormal frame are ordered T, e₁, e₂, K.
The mixed background curvature uses all three unadjusted off-diagonal
entries. The third enters through the normal component of the wedge.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Geo
open PolarCalculation

def graphJet (t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  H + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) +
    rad₁ t * η₁^2 + 2 * curv₁ t * η₁ * ξ₂ + ang₁ t * ξ₂^2 +
    rad₂ t * η₂^2 - 2 * curv₂ t * η₂ * ξ₁ + ang₂ t * ξ₁^2 +
    2 * curv₃ t * (ξ₁ * η₂ - ξ₂ * η₁)

def graphMin (t H e₁ e₂ g₁ g₂ : ℝ) : ℝ :=
  H - cost (rad₁ t) (off₁ t) (ang₁ t) e₁ g₂ -
    cost (rad₂ t) (off₂ t) (ang₂ t) e₂ (-g₁)

def graphBlocks (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) : TiltJet where
  constantTerm := H
  first := ⟨rad₁ t, off₁ t, ang₁ t, e₁, g₂, rad₁_pos ht, det₁_pos ht⟩
  second := ⟨rad₂ t, off₂ t, ang₂ t, e₂, -g₁,
    (rad₂_eq ht).symm ▸ rad₁_pos (reflected_regular ht), det₂_pos ht⟩

theorem graphBlocks_eval (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) :
    (graphBlocks t ht H e₁ e₂ g₁ g₂).eval ξ₁ ξ₂ η₁ η₂ =
      graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ := by
  simp only [graphJet,graphBlocks,TiltJet.eval,Radial.tilt,Radial.Block.value,off₁,off₂]
  ring

theorem graphBlocks_min (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) :
    (graphBlocks t ht H e₁ e₂ g₁ g₂).minimum = graphMin t H e₁ e₂ g₁ g₂ := by
  simp only [graphBlocks,TiltJet.minimum,Radial.minimized,graphMin]
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,←add_sub_assoc,←add_sub_assoc,add_zero]
  rfl

theorem graph_minimum (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) :
    (∀ ξ₁ ξ₂ η₁ η₂, graphMin t H e₁ e₂ g₁ g₂ ≤ graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂) ∧
    (∃ ξ₁ ξ₂ η₁ η₂, graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ = graphMin t H e₁ e₂ g₁ g₂) := by
  let j := graphBlocks t ht H e₁ e₂ g₁ g₂
  constructor
  · intro a b c d
    rw [← graphBlocks_eval t ht,← graphBlocks_min t ht]
    exact j.lower a b c d
  · obtain ⟨a,b,c,d,h⟩ := (Radial.tilt_minimum 0 0 j.first j.second).2
    refine ⟨a,b,c,d,?_⟩
    rw [← graphBlocks_eval t ht,← graphBlocks_min t ht]
    exact congrArg (j.constantTerm + ·) h

end Twisted.Geo
end

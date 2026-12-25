import Twisted.Target

/-!
# Statement to be checked independently of the construction

The four fixed affine charts and their two overlap generators occur in Target.
The conclusion uses Mathlib smoothness, positive definite real matrices,
the matrix inverse and linear independence over ℝ. No gluing data or
curvature estimates occur as premises. This is still a coordinate statement.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
open scoped ContDiff

def matrixAt (g : Tensor) (c : Chart) (p : X) : Matrix I4 I4 ℝ :=
  Matrix.of (g c p)

def inverseField (g : Tensor) : Tensor :=
  fun c p i j => (matrixAt g c p)⁻¹ i j

def areaSquared (g : Tensor) (c : Chart) (p u v : X) : ℝ :=
  eval g c p u u * eval g c p v v - (eval g c p u v) ^ 2

def sectionalAt (g h : Tensor) (c : Chart) (p u v : X) : ℝ :=
  (∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
    curvature g h c p i j k l * u i * v j * u k * v l) / areaSquared g c p u v

/-- The closed coordinate goal for the first Hirzebruch surface.
The inverse is computed from g. All real two-planes are tested. -/
def StandardTarget : Prop :=
  ∃ g : Tensor,
    (∀ (c : Chart) (i j : I4), ContDiff ℝ ∞ (fun p : X => g c p i j)) ∧
    Compatible g ∧
    (∀ (c : Chart) (p : X), (matrixAt g c p).PosDef) ∧
    ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u, v] →
      0 < areaSquared g c p u v ∧ 0 < sectionalAt g (inverseField g) c p u v

end Twisted.Atlas
end

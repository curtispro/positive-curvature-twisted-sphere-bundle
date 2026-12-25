import Twisted.CoreDepth
import Twisted.SmoothLift

/-! The normal form at a core of the first Hirzebruch surface. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

def fiberScale (c : Chart) (p : X) : ℝ :=
  if c.2 then 4 / (1 + Complex.normSq (z p)) else 4 * (1 + Complex.normSq (z p))

def normalForm (c : Chart) (p u v : X) : ℝ :=
  fiberScale c p * (u 2 * v 2 + u 3 * v 3)

structure CoreJet (g k₀ k : Tensor) (c : Chart) (p : X) (B : ℝ) : Prop where
  value : ∀ i j, k c p i j = k₀ c p i j
  first : ∀ i j a, dg k c p i j a = dg k₀ c p i j a
  second : ∀ i j a b, ddg k c p i j a b = ddg k₀ c p i j a b -
    2 * B * normalForm c p (e a) (e b) * g c p i j

end Twisted.Atlas
end

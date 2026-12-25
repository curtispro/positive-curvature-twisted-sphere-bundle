import StepVariation
import StepRelabel
noncomputable section
set_option autoImplicit false
namespace Twisted.First9

/-- The first variation on the chart atlas with the right pole relabelled. -/
def h₁ (δ : ℝ) : Atlas.Tensor := (Relabel.pullback (coeffs δ)).tensor

theorem h₁_kernel (δ t : ℝ) (q : Label) (ht : regular t) :
    Relabel.cylinder.lin (h₁ δ) t q = 0 :=
  (Relabel.lin_pullback (coeffs δ) t q ht).trans (kernel δ t q ht)

theorem h₁_compatible (δ : ℝ) : Atlas.Compatible (h₁ δ) :=
  (Relabel.pullback (coeffs δ)).compatible

theorem h₁_symmetric (δ : ℝ) (c : Atlas.Chart) (p : Atlas.X) (i j : Fin 4) :
    h₁ δ c p i j = h₁ δ c p j i :=
  (Relabel.pullback (coeffs δ)).symmetry c p i j

end Twisted.First9
end

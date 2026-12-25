import StepBound
import StepCore
import StepFitLeft
import StepFitRight
import StepSlope
import StepPeriod

/-! Simultaneous positivity of the two matched Section 5 expressions. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.First9
open RealMoments (rawMeanSlope rawEndpoint P0)
open End8 (minus plus)

/-- The width is chosen once, before the label or the weight. -/
theorem matched_moments :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ q : Label, special q → ∀ i, 1/2 < total δ q i :=
  joint fits_left.small fits_right.small

noncomputable def width : ℝ := Classical.choose matched_moments

theorem width_spec :
    0 < width ∧ width < 1/4 ∧ ∀ q : Label, special q → ∀ i, 1/2 < total width q i :=
  Classical.choose_spec matched_moments

/-- The difference of the actual constants before integration by parts,
and the two raw slopes in the physical increasing-t convention. -/
def endpoints (q : Label) : Side → ℝ
  | .minus => -rawMeanSlope q .minus / 4 +
      (rawEndpoint plus (P0 q) - rawEndpoint minus q) / (4*Real.pi)
  | .plus => rawMeanSlope q .plus / 4 +
      (rawEndpoint minus q - rawEndpoint plus (P0 q)) / (4*Real.pi)

theorem endpoints_eq (q : Label) (i : Side) : endpoints q i = RealMoments.edge q i := by
  cases i
  · exact (RealMoments.raw_edge q).1
  · exact (RealMoments.raw_edge q).2

theorem endpoints_special {q : Label} (hq : special q) (i : Side) :
    endpoints q i = 36/5 := (endpoints_eq q i).trans (RealMoments.edge_eq hq i)

/-- Explicit variation with the same width at every point of the two cores. -/
def first : Atlas.Tensor := h₁ width

theorem first_variation : Atlas.Variation first := h₁_variation width

theorem first_kernel (t : ℝ) (q : Label) (ht : regular t) :
    Relabel.cylinder.lin first t q = 0 := h₁_kernel width t q ht

end Twisted.First9
end

import Twisted.Construction

/-!
# Extending the second variation over the two cores

The angular and time corrections have interior support. Only the square
of distance to the nearest core needs to be smooth at a core.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.OrbitCoordinates
open Atlas Filter
open scoped Topology
variable {b : Cylinder} (r : OrbitCoordinates b)

def depth (c : Chart) (p : X) : ℝ :=
  min (r.radialTime c p) (Real.pi - r.radialTime c p)

def RegularCharts : Prop :=
  ∀ c p, r.read c p ≠ none → ∃ a : X → OrbitPoint,
    (∀ᶠ y in 𝓝 p, r.read c y = some (a y)) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (fun y => (a y).t) p ∧
      ContDiffAt ℝ n (fun y => (a y).q.val) p ∧
      ContDiffAt ℝ n (fun y => (a y).T) p ∧
      ContDiffAt ℝ n (fun y => (a y).X) p

def CoreCharts : Prop :=
  ∀ c p, r.read c p = none → ∀ n : ℕ, ContDiffAt ℝ n (fun y => (r.depth c y)^2) p

end Twisted.OrbitCoordinates
end

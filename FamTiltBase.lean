import FamAdaptive

noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Hopf.AngularCharts
open scoped ContDiff

structure TiltFamily (h : Atlas.X → ℝ) where
  map : ℝ → Label ≃ Label
  eq : ∀ t, |t| ≤ 1 → ∀ q, map t q = End8.spinI (-(t*h q.val)) q
  forward : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → SmoothForward (fun t => map (r t))
  inverse : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → SmoothInverse (fun t => map (r t))

end Twisted.Glide

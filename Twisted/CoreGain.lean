import Twisted.CoreHessian
import Twisted.CoreShift
import Twisted.AngularCharts
import Twisted.RoundCharts

/-! The curvature change of the actual correction on a core plane. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf

theorem round_radial : RadialCharts coordinates := ⟨coordinates_none, coordinates_time⟩

theorem round_core : coordinates.CoreCharts := round_radial.core

end Twisted.Hopf

namespace Twisted.Atlas
open Hopf

def scaledTensor (C : ℝ) (k : Tensor) : Tensor := fun c p i j => C * k c p i j

theorem eval_scaledTensor (C : ℝ) (k : Tensor) (c : Chart) (p u v : X) :
    eval (scaledTensor C k) c p u v = C * eval k c p u v := by
  simp only [eval, scaledTensor, Finset.mul_sum, mul_assoc]

theorem Variation.scaled {k : Tensor} (hk : Variation k) (C : ℝ) :
    Variation (scaledTensor C k) := by
  refine ⟨fun c i j n => contDiff_const.mul (hk.smooth c i j n),
    fun c p i j => congrArg (C * ·) (hk.symmetry c p i j), ?_, ?_⟩
  · intro a b p hp u v
    rw [eval_scaledTensor, eval_scaledTensor, hk.transition.1 a b p hp]
  · intro a b p hp u v
    rw [eval_scaledTensor, eval_scaledTensor, hk.transition.2 a b p hp]

structure MixedUnit (g : Tensor) (f : Frame) : Prop where
  core : w f.point = 0
  normal : normalForm f.chart f.point f.u f.u = 1
  tangent : normalForm f.chart f.point f.v f.v = 0
  mixed : normalForm f.chart f.point f.u f.v = 0
  unit : eval g f.chart f.point f.v f.v = 1
  area : gram g f = 1

def secondCoefficient (g h k : Tensor) (f : Frame) : ℝ :=
  deriv (deriv (sectionalFamily g h k f)) 0 / 2

theorem MixedUnit.coefficient {b : Cylinder} {r : OrbitCoordinates b} (hr : RadialCharts r)
    {g inv h band k : Tensor} {C B : ℝ}
    (hg : IsMetric g inv) (hh : Variation h) (hb : Variation band)
    (hk : Variation k) (hf : r.CoreFormula g band k C B) {f : Frame} (hm : MixedUnit g f) :
    secondCoefficient g h k f = secondCoefficient g h (scaledTensor C band) f + B := by
  have hj : CoreJet g (scaledTensor C band) k f.chart f.point B :=
    coreJet_of_formula hr hg.variation hb hf f.chart hm.core
  have hc := (hj.sec_family_jet hg hh (hb.scaled C) hk
    hm.normal hm.tangent hm.mixed hm.unit hm.area).2
  unfold secondCoefficient
  rw [hc]
  ring

end Twisted.Atlas
end

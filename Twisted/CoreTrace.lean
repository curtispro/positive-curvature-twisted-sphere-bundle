import Twisted.CoreGain
import Twisted.CompactFrames

/-! An orthonormal basis of a mixed plane may rotate the normal and
tangential directions. The trace of normal projection is sufficient. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

def normalTrace (c : Chart) (x : Triple) : ℝ :=
  normalForm c x.1 x.2.1 x.2.1 + normalForm c x.1 x.2.2 x.2.2

theorem core_trace_gain {b : Cylinder} {r : OrbitCoordinates b} (hr : Hopf.RadialCharts r)
    {g inv h band k : Tensor} {C B : ℝ}
    (hg : IsMetric g inv) (hh : Variation h) (hb : Variation band)
    (hk : Variation k) (hf : r.CoreFormula g band k C B)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) (hp : w x.1 = 0)
    (ht : normalTrace c x = 1) :
    secondCoefficient g h k (unitFrame g c x hx) =
      secondCoefficient g h (scaledTensor C band) (unitFrame g c x hx) + B := by
  let f := unitFrame g c x hx
  let k₀ := scaledTensor C band
  have hj : CoreJet g k₀ k c x.1 B := coreJet_of_formula hr hg.variation hb hf c hp
  have he (s : ℝ) :
      sec (family g h k s) (inverseField (family g h k s)) f -
      sec (family g h k₀ s) (inverseField (family g h k₀ s)) f =
      s ^ 2 * B / gram (family g h k₀ s) f := by
    unfold sec
    rw [hj.gram_family (f := f) h s, ← sub_div,
      hj.numerator_family_sub (f := f) hg.variation hh (hb.scaled C) hk s]
    have hvu := (hg.eval_symm c x.1 x.2.2 x.2.1).trans hx.2.2.2
    unfold normalTrace at ht
    simp only [f, unitFrame, hx.2.1, hx.2.2.1, hx.2.2.2, hvu,
      mul_zero, zero_mul, mul_one, one_mul, sub_zero, ht]
  have hh' := (CoreJet.sec_family_jet_of_change (f := f) hg hh (hb.scaled C) hk he
    (gram_unitFrame g c x hx)).2
  change deriv (deriv (sectionalFamily g h k f)) 0 / 2 =
    deriv (deriv (sectionalFamily g h (scaledTensor C band) f)) 0 / 2 + B
  rw [hh']
  ring

end Twisted.Atlas
end

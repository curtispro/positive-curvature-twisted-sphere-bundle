import StepAction
import StepKernel

/-!
# The half-period integral and the real endpoint operator

The two spectral inverses are identified with integration along the
actual round flow, using the antipodal sign at the end of a half-period.
Both right derivatives and right translation by i then act on the same
real primitive used in the first variation.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Spectral8
open Interpolation
open Hopf (spin spin_add spin_zero)

def realField (v : Term → Vector) (q : Label) : ℝ :=
  (field 3 v q + field 1 v q).re

theorem realField_input : realField End8.input = End8.minus := rfl

theorem realField_continuous (v : Term → Vector) : Continuous (realField v) :=
  Complex.continuous_re.comp ((field_continuous 3 v).add (field_continuous 1 v))

theorem realField_odd (v : Term → Vector) : Kernel9.Odd (realField v) := by
  intro q
  simp only [realField,field_half,Complex.add_re,Complex.neg_re]
  ring

theorem realField_hasDerivK (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => realField v (spin s q))
      (realField (fun t => K t.n (v t)) q) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((field_hasDerivK 3 v q).fun_add (field_hasDerivK 1 v q))

theorem realField_hasDerivI (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => realField v (End8.spinI s q))
      (realField (fun t => Iop t.n (v t)) q) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((field_hasDerivI 3 v q).fun_add (field_hasDerivI 1 v q))

theorem realField_along_K (v : Term → Vector) :
    along spin (realField v) = realField (fun t => K t.n (v t)) :=
  funext fun q => (realField_hasDerivK v q).deriv

theorem realField_along_I (v : Term → Vector) :
    along End8.spinI (realField v) = realField (fun t => Iop t.n (v t)) :=
  funext fun q => (realField_hasDerivI v q).deriv

theorem realField_Q (v : Term → Vector) :
    (fun p => realField v (End8.spinI (Real.pi/2) p)) = realField (fun t => Qi t.n (v t)) := by
  funext p
  change (QField (field 3 v) p + QField (field 1 v) p).re = _
  rw [field_Q,field_Q]
  rfl

theorem realField_sub (v w : Term → Vector) :
    realField v - realField w = realField (fun t => v t - w t) := by
  funext q
  simp only [Pi.sub_apply,realField,← field_sub,Complex.add_re,Complex.sub_re]
  ring

theorem realField_hasDerivAt (v : Term → Vector) (q : Label) (s : ℝ) :
    HasDerivAt (fun x => realField v (spin x q))
      (realField (fun t => K t.n (v t)) (spin s q)) s := by
  have h := realField_hasDerivK v (spin s q)
  rw [← sub_self s] at h
  simpa only [← spin_add,sub_add_cancel] using h.comp_sub_const s s

theorem integrate_K (v : Term → Vector) :
    Kernel9.primitive (realField (fun t => K t.n (v t))) = realField v := by
  funext q
  let f := realField (fun t => K t.n (v t))
  have hc : Continuous (fun s => f (spin s q)) :=
    Hopf.cylinder.continuous_orbit_value (realField_continuous _) q
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun s => realField v (spin s q)) (f' := fun s => f (spin s q))
    (fun s _ => realField_hasDerivAt v q s) (hc.intervalIntegrable _ _)
  change Kernel9.primitive f q = _
  rw [Kernel9.primitive,he]
  simp only [spin_zero,realField_odd v q]
  ring

theorem realField_invK (v : Term → Vector) :
    Kernel9.primitive (realField v) = realField (fun t => invK t.n (v t)) := by
  have he : realField (fun t => K t.n (invK t.n (v t))) = realField v := by
    have h (ℓ : ℕ) : field ℓ (fun t => K t.n (invK t.n (v t))) = field ℓ v :=
      field_congr ℓ (fun t ht _ hj => K_invK ht _ hj)
    funext q
    rw [realField,realField,h,h]
  exact (congrArg Kernel9.primitive he.symm).trans (integrate_K _)

theorem U_minus :
    Kernel9.U End8.minus = fun q => (primitive 3 q + primitive 1 q).re := by
  rw [Kernel9.U,← realField_input,realField_invK,realField_invK]
  rfl

def realY (F : Label → ℝ) (q : Label) : ℝ :=
  let u := Kernel9.U F
  along spin (along spin ((fun p => u (End8.spinI (Real.pi/2) p)) -
    along End8.spinI u)) q / 8

theorem realY_minus (q : Label) :
    realY End8.minus q = (YField (primitive 3) q + YField (primitive 1) q).re := by
  dsimp only [realY,Kernel9.U]
  rw [← realField_input,realField_invK,realField_invK,realField_Q,realField_along_I,
    realField_sub,realField_along_K,realField_along_K]
  simp only [YField,primitive,field_I,field_Q,field_sub,field_K,realField,
    Complex.add_re,Complex.div_ofNat_re]
  ring

theorem realY_expansion (q : Label) :
    realY End8.minus q =
      ((terms.map fun t => End8.rep 3 t.n (weightedY 3 t) q.val).sum +
      (terms.map fun t => End8.rep 1 t.n (weightedY 1 t) q.val).sum).re := by
  rw [realY_minus,Y_F,Y_F]

end Twisted.Spectral8
end

import StepRelabel
import StepRegular

/-!
# Regularity of the moving Hopf tensor
The gauge terms may have poles outside the regular open cylinder. Thus we
only use ambient smoothness at regular times for those coefficients.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Relabel
open Kernel9 Atlas
open scoped ContDiff

theorem regular_reindex {f : FieldOnCylinder} (hf : RegularField f) :
    RegularField (reindex f) := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨fun p => F (p.1,Hopf.rotate (-θ p.1) p.2), ?_, fun t p ht => h t (unshift t p) ht⟩
  intro p hp
  exact (hF (p.1,Hopf.rotate (-θ p.1) p.2) hp).comp p unshift_smooth.contDiffAt

theorem pullback_regular {a : Coeffs} (h : a.Regular) : (pullback a).Regular := by
  have htk := regular_reindex h.tk
  have hkk := regular_reindex h.kk
  have hki := regular_reindex h.ki
  have hkj := regular_reindex h.kj
  have hii := regular_reindex h.ii
  have hij := regular_reindex h.ij
  have hjj := regular_reindex h.jj
  have hr := RegularField.of_smooth smooth_rate
  have hc := RegularField.of_smooth smooth_C
  have hs := RegularField.of_smooth smooth_S
  have hk := htk.sub (hr.mul hkk)
  have hi := (regular_reindex h.ti).sub (hr.mul hki)
  have hj := (regular_reindex h.tj).sub (hr.mul hkj)
  have hci := (hc.mul hii).add (hs.mul hij)
  have hcj := (hc.mul hij).add (hs.mul hjj)
  have hsi := (hc.mul hij).sub (hs.mul hii)
  have hsj := (hc.mul hjj).sub (hs.mul hij)
  exact ⟨((regular_reindex h.tt).sub (hr.mul htk)).sub (hr.mul hk), hk,
    (hc.mul hi).add (hs.mul hj), (hc.mul hj).sub (hs.mul hi), hkk,
    (hc.mul hki).add (hs.mul hkj), (hc.mul hkj).sub (hs.mul hki),
    (hc.mul hci).add (hs.mul hcj), (hc.mul hcj).sub (hs.mul hci),
    (hc.mul hsj).sub (hs.mul hsi)⟩

theorem pullback_variation {a : Coeffs} (h : a.Regular)
    (hcore : ∀ c p, w p = 0 → ∀ i j,
      ContDiffAt ℝ ∞ (fun y => (pullback a).tensor c y i j) p) :
    Variation (pullback a).tensor := (pullback_regular h).variation hcore

end Twisted.Relabel
end

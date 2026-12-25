import FamBandContact
import FamBudgetSignal

noncomputable section
set_option autoImplicit false
namespace Twisted.Resonant
open Schedule

theorem Flow.sign {δ : ℝ} {v : Cover → Cover} (F : Flow v) (hd : 0 < δ)
    (hs : ∀ z : Cover, ¬active δ z.1 → v z = 0) (t : ℝ) (z : Cover) (hz : z.1 ≠ 0) :
    0 < (F.G t z).1 * z.1 := by
  have hc : Continuous (fun u => (F.G u z).1 * z.1) :=
    (F.joint.comp (continuous_const.prodMk continuous_id)).fst.mul continuous_const
  by_contra! h
  obtain ⟨s,hzero⟩ := intermediate_value_univ t 0 hc
    (show (0:ℝ) ∈ Set.Icc ((F.G t z).1 * z.1) ((F.G 0 z).1 * z.1) from
      ⟨h,by rw [F.start]; exact mul_self_nonneg _⟩)
  have he : (F.G s z).1 = 0 := (mul_eq_zero.mp hzero).resolve_right hz
  have hv := hs (F.G s z) (fun ha => by have h := ha.1; rw [he,abs_zero] at h; linarith)
  have hf := F.stationary hv (-s)
  rw [← F.add,neg_add_cancel,F.start] at hf
  exact hz ((congrArg Prod.fst hf).trans he)

end Twisted.Resonant
end

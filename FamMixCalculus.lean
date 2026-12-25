import FamActivated
import FamTiltKernel

/-! Products of smooth one-forms and coefficients in the inverse spin chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Glide.Mix
open LabelExtension Kernel9
open scoped ContDiff

abbrev Input := ℝ × Atlas.X
abbrev Args := Input × Input × Input
def valid : Set Args := {z | z.1 ∈ regularLabels}

theorem coefficient {f : FieldOnCylinder} (hf : RegularField f) (n : ℕ) :
    ContDiffOn ℝ n (fun z : Args => onLabel f z.1) valid := by
  obtain ⟨g,hg,he⟩ := hf
  have ha : ContDiffOn ℝ n g regularLabels := fun x hx =>
    (contDiffAt_infty.mp (hg x hx.1) n).contDiffWithinAt
  have hb : ContDiffOn ℝ n (fun z : Args => g z.1) valid :=
    ha.comp contDiffOn_fst (fun _ hx => hx)
  apply hb.congr
  intro z hz
  have ht : z.1 ∈ regularLabels := hz
  let q : Label := ⟨z.1.2,ht.2⟩
  exact (onLabel_eq f z.1.1 q).trans (he z.1.1 q ht.1).symm

variable {F H : Input → Input →ₗ[ℝ] ℝ}

theorem symPair (n : ℕ)
    (hf : ContDiff ℝ n (fun z : Input × Input => F z.1 z.2))
    (hh : ContDiff ℝ n (fun z : Input × Input => H z.1 z.2)) :
    ContDiffOn ℝ n (fun z : Args =>
      F z.1 z.2.1 * H z.1 z.2.2 + H z.1 z.2.1 * F z.1 z.2.2) valid := by
  have h₁ : ContDiff ℝ n (fun z : Args => (z.1,z.2.1)) := contDiff_fst.prodMk contDiff_snd.fst
  have h₂ : ContDiff ℝ n (fun z : Args => (z.1,z.2.2)) := contDiff_fst.prodMk contDiff_snd.snd
  exact (((hf.comp h₁).mul (hh.comp h₂)).add ((hh.comp h₁).mul (hf.comp h₂))).contDiffOn

end Twisted.Glide.Mix
end

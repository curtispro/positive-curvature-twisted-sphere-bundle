import FamAdaptive

/-! The four mixed first-order fields after subtracting the two pole profiles.
The same collar width works for all labels and all four components. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide.Mix
open Kernel9 End8

def ki (δ : ℝ) : FieldOnCylinder :=
  fun t q => First9.ki δ t q + bPlus t * First9.Hp' q

def kj (δ : ℝ) : FieldOnCylinder :=
  fun t q => First9.kj δ t q - bMinus t * Hm q

theorem ki_regular (δ : ℝ) : RegularField (ki δ) :=
  (First9.ki_regular δ).add
    ((RegularField.radial_of_smooth bPlus_smooth).mul (RegularField.label First9.hp_smooth))

theorem kj_regular (δ : ℝ) : RegularField (kj δ) :=
  (First9.kj_regular δ).sub
    ((RegularField.radial_of_smooth bMinus_smooth).mul (RegularField.label First9.hm_smooth))

theorem fields_regular (δ : ℝ) : RegularField First9.ti ∧ RegularField First9.tj ∧
    RegularField (ki δ) ∧ RegularField (kj δ) :=
  ⟨First9.ti_regular,First9.tj_regular,ki_regular δ,kj_regular δ⟩

theorem vanish {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t)
    (he : t ≤ δ ∨ Real.pi - t ≤ δ) (q : Label) :
    First9.ti t q = 0 ∧ First9.tj t q = 0 ∧ ki δ t q = 0 ∧ kj δ t q = 0 := by
  have hc : First9.cutoff δ t = 0 :=
    he.elim (First9.cut_left hδ) (First9.cut_right hδ)
  have hj : First9.ti t q = 0 ∧ First9.tj t q = 0 := by
    rcases he with hl | hr
    · have h := First9.left_jet hδ hd ht hl q
      exact ⟨h.2.2.1,h.2.2.2.1⟩
    · have h := First9.right_jet hδ hd ht hr q
      exact ⟨h.2.2.1,h.2.2.2.1⟩
  exact ⟨hj.1,hj.2,by simp [ki,First9.ki,hc],by simp [kj,First9.kj,hc]⟩

theorem vanish_width {t : ℝ} (ht : regular t)
    (he : t ≤ First9.width ∨ Real.pi - t ≤ First9.width) (q : Label) :
    First9.ti t q = 0 ∧ First9.tj t q = 0 ∧
      ki First9.width t q = 0 ∧ kj First9.width t q = 0 :=
  vanish First9.width_spec.1 First9.width_spec.2.1 ht he q

end Twisted.Glide.Mix

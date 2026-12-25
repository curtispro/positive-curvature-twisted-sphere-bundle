import SumRadial
import SumPuncture
import SumInversion
/-! In the punctured affine plane at the deleted projective point, the
transition between the two pieces is precisely real radial inversion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

lemma unflip_fiber_ne {p : X} (h : w p ≠ 0) : w (unflip (changeFiber p)) ≠ 0 := by
  rw [unflip_w,changeFiber,pack_z,pack_w,map_inv₀]
  exact mul_ne_zero (inv_ne_zero (by simpa)) (flip_denom_ne _)

lemma radial_factor (a : Bool) (p : X) (h : w p ≠ 0) :
    w p * (↑(Complex.normSq (line a (z p) 0 / w p) +
      Complex.normSq (line a (z p) 1 / w p)) : ℂ) =
      w (unflip (changeFiber p)) := by
  have hu : Complex.normSq (line a (z p) 0) + Complex.normSq (line a (z p) 1) =
      1 + Complex.normSq (z p) := by
    cases a <;> simp [line,add_comm]
  have hc : conj (w p) ≠ 0 := by simpa
  rw [Complex.normSq_div,Complex.normSq_div,← add_div,hu,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,unflip_w,changeFiber,pack_z,pack_w,map_inv₀]
  rw [Complex.normSq_eq_conj_mul_self]
  field_simp

theorem radial_pc (a : Bool) (p : X) (h : w p ≠ 0) :
    pc a (unflip (changeFiber p)) =
      pt (radial (line a (z p) 0 / w p) (line a (z p) 1 / w p)).1
        (radial (line a (z p) 0 / w p) (line a (z p) 1 / w p)).2
          (radial_ne (pt_ne a p h)) := by
  rw [pc_pt a _ (unflip_fiber_ne h),pt_eq]
  have he : z (unflip (changeFiber p)) = z p := by rw [unflip_z,changeFiber,pack_z]
  simp only [radial,div_div,radial_factor a p h,he,and_self]

theorem radial_pt (r s : ℂ) (h : r ≠ 0 ∨ s ≠ 0) :
    ∃ a p, w p ≠ 0 ∧ pc a p = pt r s h ∧
      pc a (unflip (changeFiber p)) = pt (radial r s).1 (radial r s).2 (radial_ne h) := by
  have hp : ∃ a p, w p ≠ 0 ∧ line a (z p) 0 / w p = r ∧ line a (z p) 1 / w p = s := by
    rcases h with hr|hs
    · refine ⟨false,pack (s/r) r⁻¹,?_⟩
      simp [pack_z,pack_w,line,hr]
    · refine ⟨true,pack (r/s) s⁻¹,?_⟩
      simp [pack_z,pack_w,line,hs]
  obtain ⟨a,p,hw,hr,hs⟩ := hp
  refine ⟨a,p,hw,?_,?_⟩
  · rw [pc_pt a _ hw,pt_eq]
    exact ⟨hr,hs⟩
  rw [radial_pc a _ hw,pt_eq,hr,hs]
  exact ⟨rfl,rfl⟩
end Twisted.Incidence.SumModel
end

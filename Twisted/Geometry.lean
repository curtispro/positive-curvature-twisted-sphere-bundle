import Twisted.Target

/-!
# The atlas transitions

The fiber inversion and base transition are involutions on the overlaps.
The larger coordinate statement can be inspected by importing just Twisted.Target.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

theorem pack_z (a b : ℂ) : z (pack a b) = a := by
  cases a
  rfl

theorem pack_w (a b : ℂ) : w (pack a b) = b := by
  cases b
  rfl

theorem unpack (p : X) : pack (z p) (w p) = p := by
  funext i
  fin_cases i <;> rfl

theorem base_twice (r : Bool) (p : X) (h : z p ≠ 0) :
    changeBase r (changeBase r p) = p := by
  refine Eq.trans ?_ (unpack p)
  cases r
  · change pack (z (pack (z p)⁻¹ (z p * w p)))⁻¹
      (z (pack (z p)⁻¹ (z p * w p)) * w (pack (z p)⁻¹ (z p * w p))) = _
    rw [pack_z, pack_w, inv_inv, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  · change pack (z (pack (z p)⁻¹ (w p / z p)))⁻¹
      (w (pack (z p)⁻¹ (w p / z p)) / z (pack (z p)⁻¹ (w p / z p))) = _
    rw [pack_z, pack_w, inv_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv,
      mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem fiber_twice (p : X) : changeFiber (changeFiber p) = p := by
  simp only [changeFiber, pack_z, pack_w, inv_inv, unpack]

end Twisted.Atlas
end

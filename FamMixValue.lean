import FamMixForms
import FamMixCoeff

/-! The mixed part of the first variation in the moving cylinder frame.
The four coefficients are evaluated on unit labels and set to zero
off the unit sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Glide.Mix
open LabelExtension
local notation "E" => ℝ × Atlas.X

private def symmetricPair (f g : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := f u • g + g u • f
  map_add' := by intro u v; simp only [map_add,add_smul]; abel
  map_smul' := by intro c u; simp [mul_smul,smul_add]

def value (a p δ : ℝ) (z : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  onLabel First9.ti z • symmetricPair (T a p z) (I a p z) +
  onLabel First9.tj z • symmetricPair (T a p z) (J a p z) +
  onLabel (ki δ) z • symmetricPair (K a p z) (I a p z) +
  onLabel (kj δ) z • symmetricPair (K a p z) (J a p z)

theorem value_apply (a p δ : ℝ) (z u v : E) :
    value a p δ z u v =
      onLabel First9.ti z * (T a p z u * I a p z v + I a p z u * T a p z v) +
      onLabel First9.tj z * (T a p z u * J a p z v + J a p z u * T a p z v) +
      onLabel (ki δ) z * (K a p z u * I a p z v + I a p z u * K a p z v) +
      onLabel (kj δ) z * (K a p z u * J a p z v + J a p z u * K a p z v) := rfl

theorem value_symm (a p δ : ℝ) (z u v : E) : value a p δ z u v = value a p δ z v u := by
  rw [value_apply,value_apply]
  ring

theorem value_zero (a p : ℝ) {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4)
    (ht : regular t) (he : t ≤ δ ∨ Real.pi - t ≤ δ) (q : Label) :
    value a p δ (t,q.val) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vanish hδ hd ht he q
  simp [value,onLabel_eq,h₁,h₂,h₃,h₄]

theorem value_germs (a p : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) :
    ∃ b : ℝ, 0 < b ∧ ∀ t (q : Label), regular t →
      t < b ∨ Real.pi - b < t → value a p δ (t,q.val) = 0 := by
  refine ⟨δ,hδ,?_⟩
  intro t q ht he
  apply value_zero a p hδ hd ht _ q
  exact he.imp (fun h => h.le) (fun h => by linarith)

theorem value_TT (a p δ : ℝ) (z : E) : value a p δ z (1,0) (1,0) = 0 := by
  simp [value_apply,I_time,J_time]

theorem value_TX (a p δ t : ℝ) (q : Label) :
    value a p δ (t,q.val) (1,0) (0,field a p q.val) = 0 := by
  simp [value_apply,I_time,J_time,I_field,J_field]

theorem value_XX (a p δ t : ℝ) (q : Label) :
    value a p δ (t,q.val) (0,field a p q.val) (0,field a p q.val) = 0 := by
  simp [value_apply,I_field,J_field]

end Twisted.Glide.Mix
end







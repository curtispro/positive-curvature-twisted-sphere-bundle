import StepCost

/-! Reflection across the equator for both transverse mixed fields.
The orientation of the spin coordinate reverses with the inward parameter.
All formulas for the six jet entries hold for arbitrary real functions,
using the total derivative convention. -/

noncomputable section
set_option autoImplicit false
namespace Twisted.PolarCalculation

def mirror (u : ℝ → ℝ → ℝ) (s t : ℝ) := -u (-s) (Real.pi-t)

@[simp] theorem mirror_twice (u : ℝ → ℝ → ℝ) : mirror (mirror u) = u := by
  funext s t
  simp [mirror]

theorem mirror_time (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (mirror u s) t = deriv (u (-s)) (reflected t) := by
  unfold mirror reflected
  rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]

theorem mirror_spin (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (fun z => mirror u z t) s = deriv (fun z => u z (reflected t)) (-s) := by
  unfold mirror reflected
  rw [deriv.fun_neg, deriv_comp_neg (fun z => u z (Real.pi-t)), neg_neg]

theorem mirror_B₁ (v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinB f₁ (mirror v) s t = spinB f₂ v (-s) (reflected t) := by
  rw [spinB, spinB, mirror_time, f₂, reflect_twice]

theorem mirror_B₂ (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinB f₂ (mirror u) s t = spinB f₁ u (-s) (reflected t) := by
  rw [spinB, spinB, mirror_time]
  rfl

private theorem deriv_reflection (f g : ℝ → ℝ) (h : ∀ x, f x = g (reflected x)) (t : ℝ) :
    deriv f t = -deriv g (reflected t) := by
  rw [show f = (fun x => g (Real.pi-x)) from funext h, deriv_comp_const_sub]
  rfl

theorem mirror_E₁ (v : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (spinB f₁ (mirror v) s) t = -deriv (spinB f₂ v (-s)) (reflected t) :=
  deriv_reflection _ _ (mirror_B₁ v s) t

theorem mirror_E₂ (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (spinB f₂ (mirror u) s) t = -deriv (spinB f₁ u (-s)) (reflected t) :=
  deriv_reflection _ _ (mirror_B₂ u s) t

theorem mirror_C₁ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinC₁ (mirror v) (mirror u) s t = spinC₂ u v (-s) (reflected t) := by
  rw [spinC₁, spinC₂, mirror_spin, mirror, mul_neg, sub_neg_eq_add, f₂, reflect_twice]
  rfl

theorem mirror_C₂ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinC₂ (mirror v) (mirror u) s t = spinC₁ u v (-s) (reflected t) := by
  rw [spinC₂, spinC₁, mirror_spin, mirror, mul_neg, ← sub_eq_add_neg]
  rfl

theorem mirror_G₁ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinG₁ (mirror v) (mirror u) s t = -spinG₂ u v (-s) (reflected t) := by
  rw [spinG₁, spinG₂, deriv_reflection _ (spinC₂ u v (-s)) (mirror_C₁ u v s) t,
    mirror_B₂, lam₃_reflect]
  simp only [mirror_B₁]
  rw [deriv_comp_neg (fun z => spinB f₂ v z (reflected t))]
  ring

theorem mirror_G₂ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinG₂ (mirror v) (mirror u) s t = -spinG₁ u v (-s) (reflected t) := by
  rw [spinG₂, spinG₁, deriv_reflection _ (spinC₁ u v (-s)) (mirror_C₂ u v s) t,
    mirror_B₁, lam₃_reflect]
  simp only [mirror_B₂]
  rw [deriv_comp_neg (fun z => spinB f₁ u z (reflected t))]
  ring

theorem jetQ_neg_slopes (t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ (-E₁) (-G₂) (-E₂) (-G₁) = jetQ t B₁ B₂ E₁ G₂ E₂ G₁ := by
  unfold jetQ cost
  ring

theorem spinQ_mirror (u v : ℝ → ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : regular t) :
    spinQ (mirror v) (mirror u) s t = spinQ u v (-s) (Real.pi-t) := by
  rw [spinQ_jetQ, mirror_B₁, mirror_B₂, mirror_E₁, mirror_E₂, mirror_G₁, mirror_G₂,
    jetQ_neg_slopes, jetQ_reflect ht]
  rfl

end Twisted.PolarCalculation

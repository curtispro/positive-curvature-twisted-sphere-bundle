import FamTiltBoundError
/-! C3 controls the full transverse matrix, including the derivative
of the physical rotation speed. The constants are chosen conservatively
to supply the exact endRegion constructor of Section4. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

variable {P H : Mat} {B : Vec → ℝ}

theorem collar (h : Cutoff χ d e) (hw : 0 < W χ d e) (hx : 0 < x)
    (hn : Near η K U V k l) (he : Remainders C x (W χ d e) P H)
    (hc : 0 ≤ C) (hs : η + 3*C*x^2 ≤ 1/2560)
    (hb : ∀ v, B v = leading x χ d e K U V k l v + perturbation (P+H) v)
    (κ : ℝ) :
    Weighted.Model κ x (W χ d e) B ∧
    ∀ v, 1/104 * mass x (W χ d e) v ≤ B v := by
  let E := shift χ d e K U V k l + normalized x (W χ d e) (P+H)
  have em (i j : Fin 5) : |E i j| ≤ 1/2560 := by
    unfold E
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (shift_bound h hw hn i j)
      (he.bound hx hw h.bounded hc i j)).trans hs)
  have eq (v : Vec) : B v = (reference x χ d e).value v + perturbation E (scale x (W χ d e) v) := by
    have hadd (A B : Mat) (u : Vec) :
        perturbation (A+B) u = perturbation A u + perturbation B u := by
      simp only [perturbation,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    unfold E
    rw [hb,scaled_leading hw,hadd (shift χ d e K U V k l),normalize hx hw,add_assoc]
  refine ⟨.endRegion hx rfl (expansion h hx) (by norm_num) em eq,fun v => ?_⟩
  have hm := perturbation_bound E em (scale x (W χ d e) v)
  have hm' : 0 ≤ ∑ i, (scale x (W χ d e) v i)^2 := by positivity
  rw [mass_scale hw.le] at hm hm'
  rw [eq]
  linarith only [hm',round_margin h x v,(abs_le.mp hm).1]

theorem uniform (C : ℝ) (hc : 0 ≤ C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      (1:ℝ)/5120 + 3*C*x^2 ≤ 1/2560 := by
  let z := 1/(15360*(C+1))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨Real.sqrt z,Real.sqrt_pos.mpr hz,fun x hx hu => ?_⟩
  have ht := pow_le_pow_left₀ hx.le hu 2
  rw [Real.sq_sqrt hz.le] at ht
  have he : 15360*(C+1)*x^2 ≤ 1 := by
    unfold z at ht
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ht
  linarith only [he,sq_nonneg x]

theorem core {κ : ℝ} (hκ : κ ≤ 1/256) (hK : |K-4| ≤ 1/128)
    (hb : ∀ v, B v = form K (3*K/4) (37/16) (v 1) (v 0)) :
    Weighted.Model κ 0 0 B := by
  have h : First K (3*K/4) (37/16) := by
    refine ⟨hK,?_,by norm_num⟩
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hK).1,(abs_le.mp hK).2]
  apply Weighted.Model.center rfl
  intro v
  rw [hb,add_comm]
  exact (mul_le_mul_of_nonneg_right hκ (by positivity)).trans (h.coercive _ _)

end Twisted.TiltBound
end

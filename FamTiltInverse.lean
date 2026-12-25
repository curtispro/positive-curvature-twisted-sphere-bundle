import FamAdaptive

/-! A global inverse for a smooth perturbation of the identity.
    A contraction produces each preimage. The finite-dimensional inverse
    function theorem then identifies the resulting inverse locally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace Twisted.Schedule.Spin
open Filter
open scoped NNReal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : E → E}

theorem tilt_nonsingular (hf : Differentiable ℝ F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) (x : E) :
    ∃ D : E ≃L[ℝ] E, HasFDerivAt F (D : E →L[ℝ] E) x := by
  let D := fderiv ℝ F x
  have hi : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change fderiv ℝ F x v = 0 at hv
    have h := ((fderiv ℝ (F - id) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg v))
    rw [fderiv_sub (hf x) (differentiableAt_id),fderiv_id,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,hv,zero_sub,norm_neg] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have hs := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective D hi (LinearMap.range_eq_top.mpr hs),
    (hf x).hasFDerivAt⟩

theorem tilt_inverse_general (hf : ∀ k : ℕ, ContDiff ℝ k F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) :
    ∃ G, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      ∀ k : ℕ, ContDiff ℝ k G := by
  have hd : Differentiable ℝ F := (hf 1).differentiable (by simp)
  have hl : LipschitzWith (1/2:ℝ≥0) (F - id) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hd.sub differentiable_id)
    intro x
    apply NNReal.coe_le_coe.mp
    simpa using hbound x
  let T := fun (y x : E) => y - ((F - id : E → E) x)
  have hc (y : E) : ContractingWith (1/2:ℝ≥0) (T y) := by
    refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro u v
    unfold T
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hl.norm_sub_le u v
  let G := fun y => ContractingWith.fixedPoint (T y) (hc y)
  have hL : Function.LeftInverse G F := by
    intro x
    exact ((hc (F x)).fixedPoint_unique (x:=x)
      (by change F x - (F x - x) = x; abel)).symm
  have hR : Function.RightInverse G F := by
    intro y
    have h := (hc y).fixedPoint_isFixedPt
    change y - (F (G y) - G y) = G y at h
    calc
      F (G y) = y - (y - (F (G y) - G y)) + G y := by abel
      _ = y := by rw [h]; abel
  refine ⟨G,hL,hR,?_⟩
  intro n
  rw [contDiff_iff_contDiffAt]
  intro y
  suffices ∀ x, ContDiffAt ℝ (↑(n+1:ℕ)) G (F x) by
    exact ((hR y) ▸ this (G y) : ContDiffAt ℝ (↑(n+1:ℕ)) G y).of_le
      (by exact_mod_cast Nat.le_succ n)
  intro x
  obtain ⟨D,hD⟩ := tilt_nonsingular hd hbound x
  have h := (hf (n+1)).contDiffAt (x:=x)
  have hn : (1 : WithTop ℕ∞) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  apply (h.to_localInverse hD hn).congr_of_eventuallyEq
  filter_upwards [(h.hasStrictFDerivAt' hD hn).eventually_right_inverse] with z hz
  exact (congrArg G hz).symm.trans (hL _)

end

theorem tilt_inverse {F : ℝ × Atlas.X → ℝ × Atlas.X}
    (hf : ∀ k : ℕ, ContDiff ℝ k F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) :
    ∃ G, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      ∀ k : ℕ, ContDiff ℝ k G :=
  tilt_inverse_general hf hbound

end Twisted.Schedule.Spin
end

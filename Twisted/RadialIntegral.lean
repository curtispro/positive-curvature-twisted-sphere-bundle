import Twisted.IntegralProof

/-!
# A direct lower bound for the real integral in Section 6

The statement uses one interval integral, with no cell decomposition
or additional numerical assumptions in its hypotheses.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Radial

/-- The cell sum equals the unpartitioned integral of the rational function.
This uses continuity on the full closed interval, including the endpoints. -/
theorem referenceJ_integral :
    referenceJ = 72 / 5 + ∫ x in (0 : ℝ)..1, referenceDensity x := by
  have cont : ContinuousOn referenceDensity (Set.Icc (0 : ℝ) 1) :=
    (CellProof.horner_cont numCoeffs).continuousOn.div₀
      (CellProof.horner_cont denCoeffs).continuousOn
      (fun x hx => (CellProof.den_pos x hx.1 hx.2).ne')
  have split (n : ℕ) (hn : n ≤ 128) :
      ((List.range n).map referenceCell).sum =
        ∫ x in (0 : ℝ)..((n : ℝ) / 128), referenceDensity x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu : ((n : ℝ) + 1) / 128 ≤ 1 := by
        have hc : (n : ℝ) + 1 ≤ 128 := by exact_mod_cast hn
        linarith
      have h₀ : 0 ≤ (n : ℝ) / 128 := by positivity
      have h₁ : (n : ℝ) / 128 ≤ ((n : ℝ) + 1) / 128 := by linarith
      rw [List.range_succ, List.map_append, List.sum_append,
        ih (Nat.le_of_succ_le hn), List.map_singleton, List.sum_singleton,
        referenceCell, Nat.cast_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((cont.mono (Set.Icc_subset_Icc le_rfl (h₁.trans hu))).intervalIntegrable_of_Icc h₀)
        ((cont.mono (Set.Icc_subset_Icc h₀ hu)).intervalIntegrable_of_Icc h₁)
  unfold referenceJ referenceCells
  rw [split 128 le_rfl]
  norm_num

/-- Strict gain for the specified rational density on the whole interval. -/
theorem certified_integral_gain :
    (111 : ℝ) / 100 < 72 / 5 + ∫ x in (0 : ℝ)..1, referenceDensity x := by
  rw [← referenceJ_integral]
  exact certified_reference_gain

end Twisted.Radial
end

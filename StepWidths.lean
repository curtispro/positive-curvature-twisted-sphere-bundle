import StepFinish

/-! A formula with a natural number parameter and no choice of an individual width. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.First9

def explicitWidth (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def explicitTensor (n : ℕ) : Atlas.Tensor := h₁ (explicitWidth n)

theorem explicit_sequence :
    ∃ N : ℕ, ∀ n ≥ N, 0 < explicitWidth n ∧ explicitWidth n < 1/4 ∧
      Atlas.Variation (explicitTensor n) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (explicitTensor n) t q = 0) ∧
      ∀ q, special q → 1/2 < gaugeMoment (explicitTensor n) q .minus ∧
        1/2 < gaugeMoment (explicitTensor n) q .plus := by
  obtain ⟨ε,he,hle,h⟩ := all_small
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n hn
  have hp : 0 < explicitWidth n := by unfold explicitWidth; positivity
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hw : explicitWidth n < ε := by
    rw [explicitWidth,div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ he]
    linarith
  exact ⟨hp,hw.trans_le hle,h₁_variation _,h₁_kernel _,
    fun q hq => ⟨h _ hp hw q hq .minus,h _ hp hw q hq .plus⟩⟩

end Twisted.First9
end

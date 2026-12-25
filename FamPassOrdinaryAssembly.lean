import FamPassOrdinaryBounds
import FamRayAssembly

/-! The local first variation bound gives the exact non-radial row
    requirement on the actual pencil in the global assembly. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Inward
open TiltBound (Valid)

theorem ordinary_of_chart {u ρ ε C δ : ℝ}
    (hd : 0 < δ) (h : ChartRows u C δ) (he : Valid ε) : OrdinaryBound u ρ he := by
  obtain ⟨a,ha,_,h₁⟩ := ordinary_transfer hd h
  refine ⟨C,a,ha,?_⟩
  intro B Q Y e
  filter_upwards [h₁ e] with n hn j t ht hx q
  exact hn he j t ht hx.le q

theorem standard_of_chart_rows
    (h : ∀ {u : ℝ}, 0 < u → ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ChartRows u C δ) :
    Atlas.StandardTarget := by
  apply standard_of_ordinary
  intro u ρ ε hu he
  obtain ⟨C,_,δ,hd,h₁⟩ := h hu
  exact ordinary_of_chart hd h₁ he

end Twisted.Inward
end

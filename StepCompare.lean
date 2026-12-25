import StepFinish
import StepSpecial

/-!
# Remaining comparison to the sectional curvature coefficient
This file is conditional. No geometric identity is an axiom.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.First9
open RealMoments (rawMeanSlope rawEndpoint P0)
open End8 (minus plus)

/-- What is still needed for a geometric source Q carried by the Data record.
The raw values and slopes in this statement are computed functions. -/
structure Comparison (d : Data) : Prop where
  coords : d.b = Relabel.cylinder
  tensor : d.h₁ = first
  gauge : ∀ q, special q → ∃ D : ℝ → ℝ,
    (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
    (∀ t, regular t →
      (∫ s in (0:ℝ)..2*Real.pi, d.Q t (Hopf.spin s q)) / (2*Real.pi) =
        (∫ s in (0:ℝ)..2*Real.pi, chartDensity d.h₁ q s t) / (2*Real.pi) +
          deriv (deriv D) t / 4) ∧
    D 0 = rawEndpoint minus q ∧ D Real.pi = rawEndpoint plus (P0 q) ∧
    deriv D 0 = rawMeanSlope q .minus ∧ deriv D Real.pi = rawMeanSlope q .plus

theorem Comparison.means {d : Data} {C : ℝ} (h : Comparison d) (hQ : OpenRadial d.Q C)
    (q : Label) (hq : special q) (i : Side) : 1/2 < periodMean d i q := by
  obtain ⟨D,hD,ha,h₀,hπ,hl,hr⟩ := h.gauge q hq
  have hφ : d.b.φ = Hopf.spin := by rw [h.coords]; rfl
  have he := periodMean_eq_total_raw (δ:=width) (q:=q) hQ hφ hD
    (fun t ht => by
      have hq' := ha t ht
      simp only [h.tensor, first, fun s => chartDensity_eq width q s t ht] at hq'
      exact hq') h₀ hπ hl hr i
  rw [he]
  exact width_spec.2.2 q hq i

theorem Comparison.standard {d : Data} {C : ℝ} (h : Comparison d) (hQ : OpenRadial d.Q C)
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → Weighted.FamilyAt d δ) : Atlas.StandardTarget :=
  Weighted.standard_of_special_means (fun _ => by rw [h.coords]; rfl) hQ (h.means hQ) hp

end Twisted.First9
end

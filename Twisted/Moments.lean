import Twisted.FixedReference
import Twisted.Cylinder
import Twisted.Radial
import Twisted.Band
import Twisted.Interpolation

/-!
# Closing the two averaged inequalities

The calculations below pass from the quantitative inputs to a single time for
both ends using the finite blocks of Draft III, Section 12.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

/-- The two reference moments at one meridian or equator orbit, before
the change of background. The radial integrals and the three levels are fixed in FixedReference. -/
structure Reference where
  D₀ : Label → ℝ
  Dπ : Label → ℝ
  error : Side → Label → ℝ
  value : Side → Label → ℝ

def Matched (r : Reference) : Prop :=
  ∀ q, special q → (1 : ℝ) / 2 < r.value .minus q ∧ (1 : ℝ) / 2 < r.value .plus q

/-- The arithmetic inputs to the geometric interpolation step. -/
def TableCorrect : Prop :=
  (∀ i : Fin 10, Interpolation.normalized 3 Interpolation.coeff3 i =
    (Interpolation.target3 i : ℚ)) ∧
  (∀ i : Fin 10, Interpolation.normalized 1 Interpolation.coeff1 i =
    (Interpolation.target1 i : ℚ))

/-- These are the required bridges from the arithmetic to the two end jets. -/
structure ReferenceFacts (r : Reference) : Prop where
  phase : ∀ q, special q → r.D₀ q = r.Dπ q
  matching : ∀ i q, special q → |r.error i q| < (11 : ℝ) / 200
  endFormulas : TableCorrect → ∀ q, special q →
    r.value .minus q = Radial.referenceJ / 2 + (r.Dπ q - r.D₀ q) / (4 * Real.pi) + r.error .minus q ∧
    r.value .plus q = Radial.referenceJ / 2 + (r.D₀ q - r.Dπ q) / (4 * Real.pi) + r.error .plus q

/-- An orbit-average formula from the angular construction, for a single label.
Δ denotes the already normalized change of the tangential endpoint values. -/
structure Angular where
  frame : Band.Frame
  x : ℝ
  y : ℝ
  ε : ℝ
  Δ : ℝ
  rightG : ℝ
  unit : x ^ 2 + y ^ 2 ≤ 1
  eps_pos : 0 < ε
  eps_small : ε ≤ 1 / 2

namespace Angular

def size (a : Angular) : ℝ := a.x ^ 2 + a.y ^ 2

def value (a : Angular) : Side → ℝ
  | .minus => (Band.leftValue a.frame a.x a.y a.ε - a.Δ) / 2
  | .plus => (a.rightG + a.Δ) / 2

def PolynomialControl (a : Angular) (gain err : ℝ) : Prop :=
  gain ≤ Band.margin a.frame a.ε / 2 ∧
  |a.Δ - Band.transfer a.frame a.x a.y a.ε| ≤ err ∧
  |a.rightG - Band.rightValue a.frame a.x a.y a.ε| ≤ err

/-- For the manuscript choice take d equal to the share of the first
longitude mean wherever their sum is nonzero. Only the bounds on this
share and the realized shift enter the numerical implication. -/
def MeanControl (a : Angular) (gain err : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ gain ≤ d * Band.margin a.frame a.ε ∧
    gain ≤ (1-d) * Band.margin a.frame a.ε ∧
    |a.Δ - Band.meanTransfer (Band.leftValue a.frame a.x a.y a.ε)
      (Band.rightValue a.frame a.x a.y a.ε) d| ≤ err ∧
    |a.rightG - Band.rightValue a.frame a.x a.y a.ε| ≤ err

def Controlled (a : Angular) (gain err : ℝ) : Prop :=
  a.MeanControl gain err ∨ a.PolynomialControl gain err

theorem estimate (a : Angular) (gain err : ℝ) (h : a.Controlled gain err) (i : Side) :
    gain * a.size - err ≤ a.value i := by
  rcases h with h | h
  · obtain ⟨d, hd, hd', hl, hr, hΔ, hG⟩ := h
    have hm := Band.original_glued a.frame a.unit a.eps_pos a.eps_small hd hd' hl hr hΔ hG
    cases i with
    | minus => exact hm.1
    | plus => exact hm.2
  have hp : 0 ≤ a.size := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := Band.glued_moments a.frame a.unit a.eps_pos a.eps_small h.2.1 h.2.2
  have hc : gain * a.size - err ≤ Band.margin a.frame a.ε / 2 * a.size - err :=
    sub_le_sub (mul_le_mul_of_nonneg_right h.1 hp) (le_refl err)
  cases i with
  | minus => exact hc.trans he.1
  | plus => exact hc.trans he.2

end Angular

structure Budget (d : Data) where
  gap : ℝ
  low : ℝ
  bound : ℝ
  gain : ℝ
  err : ℝ
  gap_pos : 0 < gap
  gain_pos : 0 < gain
  err_nonneg : 0 ≤ err
  scale_pos : 0 < d.scale
  initial : 2 * gap ≤ low
  dominates : bound + 2 * gap ≤ d.scale * gain
  smallError : d.scale * err ≤ gap

/-- Use n consecutive intervals of length 2π, centered jointly at zero. -/
def blockTime (n : ℕ) : ℝ := Real.pi * (n : ℝ)

def blockMean (d : Data) (n : ℕ) (i : Side) (F : FieldOnCylinder) (q : Label) : ℝ :=
  timeMean d.b.φ (blockTime n) (moment i F) q

/-- Analytic obligations in (5)–(7). The end bound for a whole number
of blocks follows mathematically by applying (6) at the start of each
block. Uniform approximation is needed only for the band term.
The gluing error is separate from the averaging error. -/
structure MomentFacts (d : Data) (r : Reference) (b : Budget d)
    (a : Label → Angular) : Prop where
  persistence : Matched r → ∀ n : ℕ, 0 < n → ∀ i q, ¬ d.middle q →
    b.low ≤ blockMean d n i d.Q q
  bounded : ∀ n : ℕ, 0 < n → ∀ i q, -b.bound ≤ blockMean d n i d.Q q
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  uniformBand : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
    |d.scale * blockMean d n i d.band q - d.scale * (a q).value i| ≤ ε
  combine : ∀ n : ℕ, 0 < n → ∀ i q, blockMean d n i d.Q₁ q =
    blockMean d n i d.Q q + d.scale * blockMean d n i d.band q
  cutoffCost : ∀ n : ℕ, 0 < n → ∀ i q,
    blockMean d n i d.Q₁ q - b.gap / 4 ≤ d.avg (blockTime n) i q

end Twisted
end

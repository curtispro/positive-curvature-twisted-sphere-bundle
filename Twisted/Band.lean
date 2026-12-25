import Mathlib

/-!
The two angles in Sections 10 and 11 of Twisted-construction.tex.

This module includes the transfer from (4) and a polynomial alternative
with the same two target inequalities. This removes the need to divide by a mean vanishing
at the edge of the band. The inputs x and y are A and B₁ in the draft.
The existence of a core tensor realizing these inputs is a separate issue.
-/

set_option autoImplicit false

noncomputable section
namespace Twisted.Band

/-- c and s are the cosine and sine of the right reference angle.
The sign of k distinguishes the two orientations. -/
structure Frame where
  c : ℝ
  s : ℝ
  k : ℝ
  circle : c ^ 2 + s ^ 2 = 1
  align : 4 * c * s = k
  small : k ^ 2 < 1
  nz : k ≠ 0

/-- The hypotheses allow arbitrarily small nonzero choices of s. -/
def ofSmallSin (s : ℝ) (hs : s ≠ 0) (ht : s ^ 2 < 1 / 16) : Frame := by
  let c := Real.sqrt (1 - s ^ 2)
  have hc : 0 < 1 - s ^ 2 := by linarith
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hc.le
  have hpos : 0 < c := Real.sqrt_pos.2 hc
  refine ⟨c, s, 4 * c * s, ?_, rfl, ?_, ?_⟩
  · linarith
  · calc
      (4 * c * s) ^ 2 = 16 * c ^ 2 * s ^ 2 := by ring
      _ ≤ 16 * 1 * s ^ 2 := by
        have hle : c ^ 2 ≤ 1 := by linarith [sq_nonneg s]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg s)
      _ < 1 := by linarith
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hpos.ne') hs

variable (f : Frame)

/-- Cosine and sine of the left reference angle. -/
def a : ℝ := f.c - f.k * f.s
def b : ℝ := f.s - f.k * f.c

/-- Coefficients of q' in the two label variables. -/
def r : ℝ := f.s + f.k * f.c
def t : ℝ := -f.c - f.k * f.s

def p (x y : ℝ) : ℝ := a f * x + b f * y
def q (x y : ℝ) : ℝ := (-x + f.k * y) * f.c + (-y + f.k * x) * f.s
def dp (x y : ℝ) : ℝ := -b f * x + a f * y
def dq (x y : ℝ) : ℝ := r f * x + t f * y
def weight : ℝ := 1 + 2 * f.k ^ 2
def gap : ℝ := (f.k * (f.c ^ 2 - f.s ^ 2)) ^ 2

/-- Reversing the orbit takes the data at the two ends to the same form with
the opposite coupling. -/
theorem reversal (k x y : ℝ) :
    (-y + k * x, -(-x + k * y)) = (-y + (-k) * (-x), -(-x) + (-k) * y) := by
  apply Prod.ext <;> dsimp <;> ring

theorem amplitude (R z : ℝ) :
    (R * Real.cos z) ^ 2 + (R * Real.sin z) ^ 2 = R ^ 2 := by
  calc
    (R * Real.cos z) ^ 2 + (R * Real.sin z) ^ 2 =
        R ^ 2 * (Real.sin z ^ 2 + Real.cos z ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem cancellation (x y : ℝ) : q f x y = -p f x y := by
  unfold p q a b
  ring

theorem left_unit : a f ^ 2 + b f ^ 2 = 1 := by
  unfold a b
  calc
    (f.c - f.k*f.s)^2 + (f.s - f.k*f.c)^2 =
        (1 + f.k ^ 2) * (f.c ^ 2 + f.s ^ 2) - f.k * (4 * f.c * f.s) := by ring
    _ = 1 := by rw [f.circle, f.align]; ring

theorem right_norm : r f ^ 2 + t f ^ 2 = weight f := by
  unfold r t weight
  calc
    (f.s + f.k*f.c)^2 + (-f.c - f.k*f.s)^2 =
        (1 + f.k ^ 2) * (f.c ^ 2 + f.s ^ 2) + f.k * (4 * f.c * f.s) := by ring
    _ = 1 + 2 * f.k ^ 2 := by rw [f.circle, f.align]; ring

theorem weight_bounds : 1 ≤ weight f ∧ weight f ≤ 3 := by
  unfold weight
  constructor <;> linarith [sq_nonneg f.k, f.small]

theorem gap_pos : 0 < gap f := by
  have h : (f.c ^ 2 - f.s ^ 2) ^ 2 = 1 - f.k ^ 2 / 4 := by
    calc
      (f.c ^ 2 - f.s ^ 2) ^ 2 =
          (f.c ^ 2 + f.s ^ 2) ^ 2 - (4 * f.c * f.s) ^ 2 / 4 := by ring
      _ = 1 - f.k ^ 2 / 4 := by rw [f.circle, f.align]; ring
  have hne : f.c ^ 2 - f.s ^ 2 ≠ 0 := by
    intro he
    rw [he] at h
    linarith [f.small]
  exact sq_pos_of_ne_zero (mul_ne_zero f.nz hne)

theorem derivative_det :
    -b f * t f - a f * r f = -2 * (f.k * (f.c ^ 2 - f.s ^ 2)) := by
  unfold a b r t
  ring

private theorem row_estimate (u v w z x y : ℝ)
    (h : u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2 ≤ 4) :
    (u*z - v*w) ^ 2 * (x ^ 2 + y ^ 2) ≤
       4 * ((u*x + v*y) ^ 2 + (w*x + z*y) ^ 2) := by
  have hp : 0 ≤ (u*x + v*y) ^ 2 + (w*x + z*y) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    (u*z - v*w) ^ 2 * (x ^ 2 + y ^ 2) ≤
        (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) * ((u*x + v*y) ^ 2 + (w*x + z*y) ^ 2) := by
      apply sub_nonneg.mp
      rw [show (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) * ((u*x + v*y) ^ 2 + (w*x + z*y) ^ 2)
            - (u*z - v*w) ^ 2 * (x ^ 2 + y ^ 2) =
          (u*(u*x + v*y) + w*(w*x + z*y)) ^ 2 +
          (v*(u*x + v*y) + z*(w*x + z*y)) ^ 2 by ring]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h hp

/-- A quantitative form of the independence of the two angular derivatives. -/
theorem derivative_bound (x y : ℝ) :
    gap f * (x ^ 2 + y ^ 2) ≤ dp f x y ^ 2 + dq f x y ^ 2 := by
  have h : (-b f) ^ 2 + a f ^ 2 + r f ^ 2 + t f ^ 2 ≤ 4 := by
    rw [neg_sq]
    linarith only [left_unit f, right_norm f, (weight_bounds f).2]
  have e := row_estimate (-b f) (a f) (r f) (t f) x y h
  rw [derivative_det f] at e
  change (-2 * (f.k * (f.c ^ 2 - f.s ^ 2))) ^ 2 * (x ^ 2 + y ^ 2) ≤
    4 * (dp f x y ^ 2 + dq f x y ^ 2) at e
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 4)
  calc
    4 * (gap f * (x ^ 2 + y ^ 2)) =
        (-2 * (f.k * (f.c ^ 2 - f.s ^ 2))) ^ 2 * (x ^ 2 + y ^ 2) := by
        unfold gap
        ring
    _ ≤ _ := e

theorem left_energy (x y : ℝ) :
    p f x y ^ 2 + dp f x y ^ 2 = x ^ 2 + y ^ 2 := by
  unfold p dp
  calc
    (a f * x + b f * y) ^ 2 + (-b f * x + a f * y) ^ 2 =
        (a f ^ 2 + b f ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [left_unit f, one_mul]

theorem right_energy (x y : ℝ) :
    dq f x y ^ 2 + dq f y (-x) ^ 2 = weight f * (x ^ 2 + y ^ 2) := by
  unfold dq
  rw [← right_norm f]
  ring

/-- The angle addition formula in reference coordinates. -/
def turn (base slope ε : ℝ) : ℝ :=
  base * Real.cos (ε * slope) + slope * Real.sin (ε * slope)

theorem turn_eq (x y u ε : ℝ) :
    turn (x * Real.cos u + y * Real.sin u) (-x * Real.sin u + y * Real.cos u) ε =
    x * Real.cos (u + ε * (-x * Real.sin u + y * Real.cos u)) +
    y * Real.sin (u + ε * (-x * Real.sin u + y * Real.cos u)) := by
  unfold turn
  rw [Real.cos_add, Real.sin_add]
  ring

private theorem sin_lower_nonneg {z : ℝ} (hz : 0 ≤ z) (h2 : z ^ 2 ≤ 1) :
    z ^ 2 / 2 ≤ z * Real.sin z := by
  have h1 : z ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
  have hp : z ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hhalf : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  have hl := (mul_le_mul_of_nonneg_right hhalf hz).trans (Real.mul_le_sin hz hp)
  calc
    z ^ 2 / 2 = z * (1 / 2 * z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hz

private theorem sin_lower {z : ℝ} (h2 : z ^ 2 ≤ 1) :
    z ^ 2 / 2 ≤ z * Real.sin z := by
  rcases le_total 0 z with hz | hz
  · exact sin_lower_nonneg hz h2
  · have h := sin_lower_nonneg (neg_nonneg.mpr hz) (by simpa only [neg_sq] using h2)
    simpa only [neg_sq, Real.sin_neg, neg_mul_neg] using h

/-- A pointwise estimate replacing the uniform Taylor error. -/
theorem turn_gain {base slope ε : ℝ} (hb : base ≤ 1) (hs : slope ^ 2 ≤ 4)
    (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    base + ε / 4 * slope ^ 2 ≤ turn base slope ε := by
  have he2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hz : (ε * slope) ^ 2 ≤ 1 := by
    rw [mul_pow]
    calc
      ε ^ 2 * slope ^ 2 ≤ 1 / 4 * 4 := mul_le_mul he2 hs (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hsin : ε / 2 * slope ^ 2 ≤ slope * Real.sin (ε * slope) := by
    refine le_of_mul_le_mul_left ?_ he
    calc
      ε * (ε / 2 * slope ^ 2) = (ε * slope) ^ 2 / 2 := by ring
      _ ≤ (ε * slope) * Real.sin (ε * slope) := sin_lower hz
      _ = ε * (slope * Real.sin (ε * slope)) := by ring
  have hcos : 1 - (ε * slope) ^ 2 / 2 ≤ Real.cos (ε * slope) :=
    Real.one_sub_sq_div_two_le_cos
  have hp := mul_nonneg (sub_nonneg.mpr hb)
    (sub_nonneg.mpr (Real.cos_le_one (ε * slope)))
  have hsmall := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr he')) (sq_nonneg slope)
  unfold turn
  linear_combination hsin + hcos + hp + ((1 : ℝ) / 2) * hsmall

def leftValue (x y ε : ℝ) : ℝ := turn (p f x y) (dp f x y) ε
def rightValue (x y ε : ℝ) : ℝ := turn (q f x y) (dq f x y) ε

/-- Matching the right derivative with the coefficients of the right jet. -/
theorem right_derivative (x y : ℝ) :
    dq f x y = -(-x + f.k * y) * f.s + (-y + f.k * x) * f.c := by
  unfold dq r t
  ring

/-- This choice does not require a quotient at R = 0. -/
def transfer (x y ε : ℝ) : ℝ :=
  p f x y + ε / 16 * (weight f * dp f x y ^ 2 - dq f x y ^ 2)

/-- The sum under the four quarter turns of the longitude phase vanishes.
An invariant mean therefore annihilates this transfer, including at R = 0. -/
theorem transfer_four_turns (x y ε : ℝ) :
    transfer f x y ε + transfer f y (-x) ε +
      transfer f (-x) (-y) ε + transfer f (-y) x ε = 0 := by
  have h : dp f x y ^ 2 + dp f y (-x) ^ 2 = x ^ 2 + y ^ 2 := by
    have hid : dp f y (-x) = -p f x y := by unfold dp p; ring
    rw [hid, neg_sq, add_comm]
    exact left_energy f x y
  calc
    transfer f x y ε + transfer f y (-x) ε +
        transfer f (-x) (-y) ε + transfer f (-y) x ε = 2 * (ε / 16) *
        (weight f * (dp f x y ^ 2 + dp f y (-x) ^ 2) -
          (dq f x y ^ 2 + dq f y (-x) ^ 2)) := by
            unfold transfer p dp dq
            ring
    _ = 0 := by rw [h, right_energy f, sub_self, mul_zero]

/-- The scale constant multiplying the squared amplitude R² in (4). -/
def margin (ε : ℝ) : ℝ := ε / 16 * gap f

theorem margin_pos {ε : ℝ} (he : 0 < ε) : 0 < margin f ε :=
  mul_pos (div_pos he (by norm_num)) (gap_pos f)

/-- Two uniform moment bounds in the reference labels, before gluing errors. -/
theorem both_moments {x y ε : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    margin f ε * (x ^ 2 + y ^ 2) ≤ leftValue f x y ε - transfer f x y ε ∧
    margin f ε * (x ^ 2 + y ^ 2) ≤ rightValue f x y ε + transfer f x y ε := by
  have hp2 : p f x y ^ 2 ≤ 1 :=
    by linarith only [left_energy f x y, sq_nonneg (dp f x y), hxy]
  have hp : p f x y ≤ 1 := by nlinarith [sq_nonneg (p f x y - 1)]
  have hq : q f x y ≤ 1 := by
    rw [cancellation f]
    nlinarith [sq_nonneg (p f x y + 1)]
  have hd : dp f x y ^ 2 ≤ 4 :=
    by linarith only [left_energy f x y, sq_nonneg (p f x y), hxy]
  obtain ⟨hw1, hw3⟩ := weight_bounds f
  have hd' : dq f x y ^ 2 ≤ 4 := by
    have hh := mul_le_mul_of_nonneg_left hxy (show 0 ≤ weight f by linarith)
    linarith only [hh, right_energy f x y, sq_nonneg (dq f y (-x)), hw3]
  have h₁ := turn_gain hp hd he he'
  have h₂ := turn_gain hq hd' he he'
  have hm : margin f ε * (x ^ 2 + y ^ 2) ≤
      ε / 16 * (dp f x y ^ 2 + dq f x y ^ 2) := by
    unfold margin
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (derivative_bound f x y) (by positivity)
  have h₃ := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hw3)) (sq_nonneg (dp f x y))
  have h₄ := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hw1)) (sq_nonneg (dp f x y))
  have h₅ := mul_nonneg he.le (sq_nonneg (dq f x y))
  constructor
  · apply hm.trans
    unfold leftValue transfer
    linear_combination h₁ + ((1 : ℝ) / 16) * h₃
  · apply hm.trans
    unfold rightValue transfer
    rw [cancellation f] at h₂ ⊢
    linear_combination h₂ + ((1 : ℝ) / 16) * h₄ + ((1 : ℝ) / 8) * h₅

/-- Equation (5) once the gluing has a common transfer error bound. -/
theorem glued_moments {x y ε Δ rightG err : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hΔ : |Δ - transfer f x y ε| ≤ err)
    (hG : |rightG - rightValue f x y ε| ≤ err) :
    margin f ε / 2 * (x ^ 2 + y ^ 2) - err ≤ (leftValue f x y ε - Δ) / 2 ∧
    margin f ε / 2 * (x ^ 2 + y ^ 2) - err ≤ (rightG + Δ) / 2 := by
  obtain ⟨h₁, h₂⟩ := both_moments f hxy he he'
  obtain ⟨h₃, h₄⟩ := abs_le.mp hΔ
  have h₅ := (abs_le.mp hG).1
  have h₆ := le_trans (abs_nonneg _) hΔ
  constructor
  · linear_combination ((1 : ℝ) / 2) * h₁ + ((1 : ℝ) / 2) * h₄ + ((1 : ℝ) / 2) * h₆
  · linear_combination ((1 : ℝ) / 2) * h₂ + ((1 : ℝ) / 2) * h₃ + ((1 : ℝ) / 2) * h₅

/-- The original longitude-mean transfer in the manuscript. At zero
amplitude the share can be chosen by smooth extension. -/
def meanTransfer (P₁ P₂ d : ℝ) : ℝ := P₁ - d * (P₁ + P₂)

theorem mean_zero {u v : ℝ} (h : u + v ≠ 0) :
    meanTransfer u v (u / (u + v)) = 0 := by
  unfold meanTransfer
  rw [div_mul_cancel₀ _ h, sub_self]

/-- Equation (4) with the original share d. The hypothesis on d is
meaningful at zero amplitude too. The sum estimate comes from the two
angle turns, since the auxiliary polynomial transfer cancels in the sum. -/
theorem original_glued {x y ε Δ rightG err gain d : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hl : gain ≤ d * margin f ε) (hr : gain ≤ (1-d) * margin f ε)
    (hΔ : |Δ - meanTransfer (leftValue f x y ε) (rightValue f x y ε) d| ≤ err)
    (hG : |rightG - rightValue f x y ε| ≤ err) :
    gain * (x ^ 2 + y ^ 2) - err ≤ (leftValue f x y ε - Δ) / 2 ∧
    gain * (x ^ 2 + y ^ 2) - err ≤ (rightG + Δ) / 2 := by
  obtain ⟨h₁,h₂⟩ := both_moments f hxy he he'
  have hsum : 2 * margin f ε * (x ^ 2 + y ^ 2) ≤
      leftValue f x y ε + rightValue f x y ε := by linarith only [h₁,h₂]
  have hn : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he₀ := le_trans (abs_nonneg _) hΔ
  obtain ⟨hlow,hupp⟩ := abs_le.mp hΔ
  unfold meanTransfer at hlow hupp
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hsum hd,
      mul_le_mul_of_nonneg_right hl hn, hupp, he₀]
  · linarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hd'),
      mul_le_mul_of_nonneg_right hr hn, hlow, (abs_le.mp hG).1]

end Twisted.Band
end

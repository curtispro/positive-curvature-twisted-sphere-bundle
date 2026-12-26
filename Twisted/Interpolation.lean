import Mathlib

set_option autoImplicit false

/-!
# Section 8. Exact interpolation of the polar jets

The rows are the meridian frequencies 7, 5, 3, 1, -1, -3, -5, -7,
followed by the two equatorial coefficients at m = 1 and m = -1.
The first eight rows include the factor √2 used in the manuscript.
This file verifies the two prescribed products directly, without a rank
assumption. Identifying the entries below with the spin representation
and the actual polar data remains a separate geometric step.
-/

namespace Twisted.Interpolation

/-- One term in the two linear combinations. The pairs (a3,d3), (a1,d1)
are the respective numerators and positive denominators. -/
structure Term where
  n : ℕ
  r : ℤ
  a3 : ℤ
  d3 : ℕ
  a1 : ℤ
  d1 : ℕ

def terms : List Term := [
  ⟨3, -3,   39,   560,   0,     1⟩,
  ⟨3,  3,   39,   560,   0,     1⟩,
  ⟨5, -5, -123, 19040, 111,  7616⟩,
  ⟨5, -3, -923, 19040,   0,  7616⟩,
  ⟨5,  3,  923, 19040, 299,  7616⟩,
  ⟨5,  5,  123, 19040,   0,  7616⟩,
  ⟨7, -5,  129, 13888, 387, 34720⟩,
  ⟨7, -3,  165, 13888,   0, 34720⟩,
  ⟨7,  3,  165, 13888, 495, 34720⟩,
  ⟨7,  5,  129, 13888,   0, 34720⟩ ]

def signPow (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- Coefficient of z^(n-j) w^j in (z+w)^a (z-w)^(n-a). -/
def binomCoeff (n a j : ℕ) : ℤ :=
  (List.range (j + 1)).foldr (fun i acc =>
    signPow (j - i) * Int.ofNat (Nat.choose a i * Nat.choose (n - a) (j - i)) + acc) 0

/-- Input exponent (n+r)/2. The table uses odd n and odd r with |r| ≤ n. -/
def exponent (t : Term) : ℕ := (Int.ofNat t.n + t.r).toNat / 2

/-- Both truncated differences are used so that squaring uses the
absolute value even when 2j > n. -/
def weightSq (n j : ℕ) : ℕ := ((n - 2*j) + (2*j - n)) ^ 2

def pScale : ℕ := 11025
def meridianScale : ℕ := 8
def vectorScale : ℕ := 1180480

def exactQuotient (m d : ℕ) : Bool := (d != 0) && ((m / d) * d == m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Checks every division used to clear the denominators. -/
theorem denominatorAudit :
    terms.all (fun t =>
      (2 * exponent t == (Int.ofNat t.n + t.r).toNat) &&
      decide (exponent t ≤ t.n) &&
      exactQuotient vectorScale t.d3 &&
      exactQuotient vectorScale t.d1 &&
      exactQuotient meridianScale (2 ^ ((t.n - 1) / 2)) &&
      (List.range (t.n + 1)).all (fun j =>
        exactQuotient pScale (weightSq t.n j))) = true := by
  decide +kernel

/-- p_j multiplied by 11025, extended by zero on the right. -/
def pScaled (t : Term) (j : ℕ) : ℤ :=
  if j ≤ t.n then
    Int.ofNat (pScale / weightSq t.n j) * binomCoeff t.n (exponent t) j
  else 0

/-- z_j multiplied by 11025. The missing p_{-1} term is zero. -/
def zScaled (t : Term) (j : ℕ) : ℤ :=
  let previous := if j = 0 then 0 else pScaled t (j - 1)
  Int.ofNat (weightSq t.n j) *
    (signPow ((t.n - 1) / 2) * pScaled t (t.n - j)
      - Int.ofNat (j + 1) * pScaled t (j + 1)
      - Int.ofNat (t.n + 1 - j) * previous)

/-- One column entry multiplied by 8·11025.
For the meridian multiplier the new weight is n-2j, so the first
binomial exponent is n-j. Rows outside the frequency range are zero. -/
def entry (ell : ℕ) (row : Fin 10) (t : Term) : ℤ :=
  let offset := (7 - t.n) / 2
  if row.val < 8 then
    if offset ≤ row.val ∧ row.val ≤ offset + t.n then
      let j := row.val - offset
      signPow j * binomCoeff t.n (t.n - j) ((t.n - ell) / 2) * zScaled t j *
        Int.ofNat (meridianScale / 2 ^ ((t.n - 1) / 2))
    else 0
  else if row.val = 8 then
    Int.ofNat meridianScale * zScaled t ((t.n - ell) / 2)
  else
    let j := (t.n + ell) / 2
    Int.ofNat meridianScale * signPow j * zScaled t j

def coeff3 (t : Term) : ℤ := t.a3 * Int.ofNat (vectorScale / t.d3)
def coeff1 (t : Term) : ℤ := t.a1 * Int.ofNat (vectorScale / t.d1)

def scaledRow (ell : ℕ) (coeff : Term → ℤ) (row : Fin 10) : ℤ :=
  terms.foldr (fun t acc => entry ell row t * coeff t + acc) 0

def commonScale : ℤ := Int.ofNat (pScale * meridianScale * vectorScale)

def normalized (ell : ℕ) (coeff : Term → ℤ) (row : Fin 10) : ℚ :=
  (scaledRow ell coeff row : ℚ) / (commonScale : ℚ)

def target3 (i : Fin 10) : ℤ := if i.val = 3 then 1 else 0
def target1 (i : Fin 10) : ℤ := if i.val < 8 then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem threeScaled (i : Fin 10) :
    scaledRow 3 coeff3 i = commonScale * target3 i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem oneScaled (i : Fin 10) :
    scaledRow 1 coeff1 i = commonScale * target1 i := by
  fin_cases i <;> decide +kernel

theorem commonScale_value : commonScale = 104118336000 := by decide +kernel

private theorem unscale (v : ℤ) :
    ((commonScale * v : ℤ) : ℚ) / (commonScale : ℚ) = (v : ℚ) := by
  have hn : (commonScale : ℚ) ≠ 0 := by
    rw [commonScale_value]
    norm_num
  apply (div_eq_iff hn).mpr
  rw [Int.cast_mul, mul_comm]

theorem three (i : Fin 10) :
    normalized 3 coeff3 i = (target3 i : ℚ) := by
  unfold normalized
  rw [threeScaled i]
  exact unscale (target3 i)

theorem one (i : Fin 10) :
    normalized 1 coeff1 i = (target1 i : ℚ) := by
  unfold normalized
  rw [oneScaled i]
  exact unscale (target1 i)

/-- The finite coefficient part of equation (L), in the manuscript's row order. -/
theorem both :
    (∀ i : Fin 10, normalized 3 coeff3 i = (target3 i : ℚ)) ∧
    (∀ i : Fin 10, normalized 1 coeff1 i = (target1 i : ℚ)) :=
  ⟨three, one⟩

end Twisted.Interpolation

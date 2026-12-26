import Mathlib

/-!
# Radial tilt algebra, Sections 5 and 6

All calculations use real numbers. The two variables of each block include the
signs in Section 5 of the draft. The curvature expansion giving these blocks,
the radial integral identity and the passage to the collars are separate
geometric and analytic obligations.
-/

set_option autoImplicit false

/- For polynomial equalities, let Lean check a reflected normalization
   certificate. The ordinary ring tactic handles remaining coefficient types. -/
macro "poly_close" : tactic => `(tactic|
  first | (clear * -; grobner -abstractProof (ringSteps := 200000)) | ring)

noncomputable section

namespace Twisted.Radial

/-- The symmetric matrix has entries `R, c, c, A`. Its linear term is
twice the dot product with `(u, v)`. For the two blocks in Section 5
take `c = C₃ - Cᵢ` and `(u, v) = (E₁, G₂)` or `(E₂, -G₁)`. -/
structure Block where
  R : ℝ
  c : ℝ
  A : ℝ
  u : ℝ
  v : ℝ
  Rpos : 0 < R
  detPos : 0 < R * A - c ^ 2

namespace Block

def det (M : Block) : ℝ := M.R * M.A - M.c ^ 2

theorem det_pos (M : Block) : 0 < M.det := M.detPos

def value (M : Block) (x y : ℝ) : ℝ :=
  M.R * x ^ 2 + 2 * M.c * x * y + M.A * y ^ 2 +
    2 * (M.u * x + M.v * y)

/-- The inverse quadratic form on the vector of slopes. -/
def loss (M : Block) : ℝ :=
  (M.A * M.u ^ 2 - 2 * M.c * M.u * M.v + M.R * M.v ^ 2) / M.det

def argY (M : Block) : ℝ := (M.c * M.u - M.R * M.v) / M.det
def argX (M : Block) : ℝ := -(M.c * M.argY + M.u) / M.R

/-- A sum of squares identity without any spectral assumptions beyond
the two strict principal minor inequalities in `Block`. -/
theorem squares (M : Block) (x y : ℝ) :
    M.R * M.det * (M.value x y + M.loss) =
      M.det * (M.R * x + M.c * y + M.u) ^ 2 +
        (M.det * y + M.R * M.v - M.c * M.u) ^ 2 := by
  have cancel : M.det * M.loss =
      M.A * M.u ^ 2 - 2 * M.c * M.u * M.v + M.R * M.v ^ 2 := by
    rw [mul_comm M.det M.loss]
    unfold loss
    exact div_mul_cancel₀ _ M.det_pos.ne'
  rw [mul_add, mul_assoc M.R M.det M.loss, cancel]
  unfold value det
  poly_close

theorem lower (M : Block) (x y : ℝ) :
    -M.loss ≤ M.value x y := by
  have h : 0 ≤ M.R * M.det * (M.value x y + M.loss) := by
    rw [M.squares x y]
    exact add_nonneg (mul_nonneg M.det_pos.le (sq_nonneg _)) (sq_nonneg _)
  by_contra! hbad
  have hneg : M.value x y + M.loss < 0 := by linarith
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (mul_pos M.Rpos M.det_pos) hneg)

theorem attained (M : Block) :
    M.value M.argX M.argY = -M.loss := by
  have hx : M.R * M.argX + M.c * M.argY + M.u = 0 := by
    rw [mul_comm M.R M.argX]
    unfold argX
    rw [div_mul_cancel₀ _ M.Rpos.ne']
    poly_close
  have hy : M.det * M.argY + M.R * M.v - M.c * M.u = 0 := by
    rw [mul_comm M.det M.argY]
    unfold argY
    rw [div_mul_cancel₀ _ M.det_pos.ne']
    poly_close
  have h : M.R * M.det * (M.value M.argX M.argY + M.loss) = 0 := by
    rw [M.squares, hx, hy]
    poly_close
  have hz := (mul_eq_zero.mp h).resolve_left (mul_pos M.Rpos M.det_pos).ne'
  linarith

theorem loss_nonneg (M : Block) : 0 ≤ M.loss := by
  have h := M.lower 0 0
  have hzero : M.value 0 0 = 0 := by unfold value; poly_close
  linarith

end Block

/-- The quadratic coefficient as a function of all four tilt components. -/
def tilt (B₁ B₂ : ℝ) (M₁ M₂ : Block) (ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  B₁ ^ 2 + B₂ ^ 2 + M₁.value (-η₁) ξ₂ + M₂.value (-η₂) (-ξ₁)

/-- The proposed minimized coefficient Q_w in Section 5. -/
def minimized (B₁ B₂ : ℝ) (M₁ M₂ : Block) : ℝ :=
  B₁ ^ 2 + B₂ ^ 2 - M₁.loss - M₂.loss

/-- A lower bound together with an actual minimizing plane variation. -/
theorem tilt_minimum (B₁ B₂ : ℝ) (M₁ M₂ : Block) :
    (∀ ξ₁ ξ₂ η₁ η₂ : ℝ,
      minimized B₁ B₂ M₁ M₂ ≤ tilt B₁ B₂ M₁ M₂ ξ₁ ξ₂ η₁ η₂) ∧
    (∃ ξ₁ ξ₂ η₁ η₂ : ℝ,
      tilt B₁ B₂ M₁ M₂ ξ₁ ξ₂ η₁ η₂ = minimized B₁ B₂ M₁ M₂) := by
  constructor
  · intro ξ₁ ξ₂ η₁ η₂
    unfold minimized tilt
    linarith only [M₁.lower (-η₁) ξ₂, M₂.lower (-η₂) (-ξ₁)]
  · refine ⟨-M₂.argY, M₁.argY, -M₁.argX, -M₂.argX, ?_⟩
    unfold tilt minimized
    simp only [neg_neg, M₁.attained, M₂.attained]
    poly_close

/-- The radial profile W in the rational coordinate x of Section 6. -/
def profile (x : ℝ) : ℝ :=
  let y := 1 - x
  (-(36 / 5 : ℝ)) * x ^ 2 * y ^ 3 - 2 * y * x ^ 3 * (1 + 4 * y) -
    x ^ 3 * y ^ 3 * (23 * y ^ 3 + 150 * x * y ^ 2 + 30 * x ^ 2 * y + 13 * x ^ 3)

theorem profile_endpoints : profile 0 = 0 ∧ profile 1 = 0 := by
  norm_num [profile]

/-- Lower bound on a ratio of polynomials evaluated in a common
nonnegative basis. Apply this separately in each Bernstein subinterval.
The caller supplies the coefficient inequalities and positivity of the
evaluated denominator. -/
theorem bernstein_lower {n : ℕ} (num den basis : Fin n → ℝ) (l : ℝ)
    (hcoef : ∀ i, l * den i ≤ num i)
    (hbase : ∀ i, 0 ≤ basis i)
    (hden : 0 < ∑ i, den i * basis i) :
    l ≤ (∑ i, num i * basis i) / (∑ i, den i * basis i) := by
  apply (le_div_iff₀ hden).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcoef i) (hbase i)

/-- Each c_j is the integral over one subinterval, with the Jacobian
already included. The bounds on c_j and the numerical sum of the
Bernstein lower bounds are hypotheses of this lemma. -/
theorem radial_gain_lower (lo c : Fin 128 → ℝ) (J : ℝ)
    (hcert : (111 : ℝ) / 100 < 72 / 5 + (∑ j, lo j) / 128)
    (hsub : ∀ j, lo j / 128 ≤ c j)
    (hid : J = -4 * (-(18 : ℝ) / 5) + ∑ j, c j) :
    (111 : ℝ) / 100 < J := by
  have hsum : (∑ j, lo j) / 128 ≤ ∑ j, c j := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simpa only [div_eq_mul_inv] using hsub j
  linarith only [hcert, hsum, hid]

/-- The 128 floor values of 10⁴ times the minimum Bernstein ratio in
each subinterval. These were generated externally by the degree-44
calculation in radial_cert.py. Lean checks the size and the sum.
The validity of each cell bound is an explicit hypothesis below. -/
def roundedBounds : List ℤ := [
  209200, 242629, 251602, 249883, 247244, 243397, 237247, 227952,
  215212, 199270, 180770, 160567, 139555, 118543, 98171, 78883,
  60926, 44381, 29200, 15246, 2337, -9727, -21138, -32065,
  -42641, -52967, -63109, -73101, -82953, -92659, -102199, -111548,
  -120677, -129564, -138187, -146535, -154603, -162394, -169919, -177197,
  -184251, -191110, -197805, -204368, -210831, -217224, -223574, -229901,
  -236223, -242548, -248879, -255208, -261522, -267799, -274006, -280106,
  -286053, -291794, -297273, -302429, -307199, -311516, -315318, -318542,
  -321130, -323031, -324197, -324592, -324592, -324188, -322967, -320922,
  -318058, -314391, -309948, -304765, -298890, -292379, -285293, -277702,
  -269679, -261300, -252643, -243787, -234807, -225781, -216779, -207871,
  -199120, -190587, -182326, -174388, -166818, -159657, -152943, -146707,
  -140979, -135787, -131152, -127097, -123640, -120796, -118581, -117005,
  -116074, -116148, -117134, -118722, -120871, -123517, -126572, -129918,
  -133395, -136799, -139878, -142322, -143770, -144002, -143817, -142032,
  -138000, -131387, -122049, -110195, -96632, -83126, -72910, -87234 ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem rounded_length : roundedBounds.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem rounded_sum : roundedBounds.sum = -17010226 := by decide +kernel

/-- A cell integral has width factor 1/128 and the entries are scaled
by 10000, so the lower bound is a multiple of 1/1280000. -/
def CellBound (l : ℤ) (v : ℝ) : Prop := (l : ℝ) / 1280000 ≤ v

theorem sum_cell_bounds {ls : List ℤ} {cs : List ℝ}
    (h : List.Forall₂ CellBound ls cs) :
    (ls.sum : ℝ) / 1280000 ≤ cs.sum := by
  induction h with
  | nil => simp
  | cons h₀ _ ih =>
    simp only [List.sum_cons, Int.cast_add, add_div]
    exact add_le_add h₀ ih

/-- A version of the radial gain estimate that uses the concrete list.
Here there is no separate assumption about the sum of lower bounds. -/
theorem rounded_gain_lower (cells : List ℝ) (J : ℝ)
    (hsub : List.Forall₂ CellBound roundedBounds cells)
    (hid : J = -4 * (-(18 : ℝ) / 5) + cells.sum) :
    (111 : ℝ) / 100 < J := by
  have h := sum_cell_bounds hsub
  rw [rounded_sum] at h
  norm_num at h
  linarith only [h, hid]

/-- At a unit-amplitude reference circle, matching the endpoint constants
removes the two boundary discrepancies. The error budget 11/200 equals
half of (111/100 - 1). The two moment identities are the geometric inputs. -/
theorem moment_pair_lower (J D D₀ Dπ eMin ePlus mMin mPlus : ℝ)
    (hJ : (111 : ℝ) / 100 < J)
    (hmatch : D₀ = Dπ)
    (heMin : |eMin| < (11 : ℝ) / 200)
    (hePlus : |ePlus| < (11 : ℝ) / 200)
    (hmMin : mMin = J / 2 + (Dπ - D₀) / (4 * D) + eMin)
    (hmPlus : mPlus = J / 2 + (D₀ - Dπ) / (4 * D) + ePlus) :
    (1 : ℝ) / 2 < mMin ∧ (1 : ℝ) / 2 < mPlus := by
  simp only [hmatch, sub_self, zero_div, add_zero] at hmMin hmPlus
  constructor
  · linarith only [hJ, (abs_lt.mp heMin).1, hmMin]
  · linarith only [hJ, (abs_lt.mp hePlus).1, hmPlus]

end Twisted.Radial

end

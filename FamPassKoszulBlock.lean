import FamPassKoszulRadial

/-! Inverting the horizontal two by two block before differentiating.
All entries refer to unnormalized horizontal vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology
open scoped ContDiff

def inverse (F b c d : ℝ) : Matrix I4 I4 ℝ :=
  let D := b*d-c^2
  !![1,0,0,0; 0,F⁻¹,0,0; 0,0,d/D,-c/D; 0,0,-c/D,b/D]

variable {E : Fields} {B : Brackets} {p : X} {F b c d : X → ℝ}
    (hF : F p ≠ 0) (hD : b p*d p-c p^2 ≠ 0)
local notation "M" => (block F b c d)

include hF hD in
theorem inv_block :
    matrix M p * inverse (F p) (b p) (c p) (d p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,block,inverse,Matrix.mul_apply,I4,Fin.sum_univ_succ,hF] <;>
    field_simp <;> ring

include hF hD in
theorem det_block : (matrix M p).det ≠ 0 := by
  have he := congrArg Matrix.det (inv_block hF hD)
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

def quotient (b c d u v h k : ℝ) :=
  (d*u*h - c*(u*k+v*h) + b*v*k)/(4*(b*d-c^2))

include hF hD in
theorem pair_block (E : Fields) (hn : Normal B p) (i j : I4)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    pair E B M 0 j i 0 p = quotient (b p) (c p) (d p)
      (dir E 0 (M i 2) p) (dir E 0 (M i 3) p) (dir E 0 (M j 2) p) (dir E 0 (M j 3) p) := by
  have ht (i : I4) : dir E 0 (M i 0) p = 0 := by simp [col_zero,dir]
  have ha (i : I4) (hi : i = 2 ∨ i = 3) : dir E 0 (M i 1) p = 0 := by
    rcases hi with rfl|rfl <;> simp [dir,block]
  rw [pair,Matrix.inv_eq_right_inv (inv_block hF hD)]
  simp only [sym_mid E hn,zero_sym E hn]
  simp [I4,Fin.sum_univ_succ,inverse,ht,ha i hi,ha j hj,quotient]
  field_simp
  ring

include hF hD in
theorem full_block (E : Fields) (hn : ∀ᶠ y in 𝓝 p, Normal B y) (i j : I4)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    fullFormula E B M 0 i 0 j p =
      -dir E 0 (dir E 0 (M i j)) p / 2 +
      quotient (b p) (c p) (d p) (dir E 0 (M i 2) p) (dir E 0 (M i 3) p)
        (dir E 0 (M j 2) p) (dir E 0 (M j 3) p) := by
  rw [formula_zero E F b c d hn,pair_block hF hD E hn.self_of_nhds i j hi hj]

end Twisted.Atlas.Moving.Radial
end


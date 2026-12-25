import Twisted
import StepWeights

/-!
# The degree-wise operator in Section 8

A vector v lists the coefficients of z^(n-j) w^j in order of increasing j.
The first n+1 entries are the homogeneous polynomial. When looking up a
neighbor outside that range, the infinitesimal generator uses zero.
The group element i and the infinitesimal action along i are distinct.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Spectral8
open Interpolation
open Complex (I)

abbrev Vector := ℕ → ℂ

def weight (n j : ℕ) : ℂ := (n : ℂ) - 2 * j

def K (n : ℕ) (v : Vector) : Vector :=
  fun j => I * weight n j * v j

def invK (n : ℕ) (v : Vector) : Vector :=
  fun j => v j / (I * weight n j)

def Qi (n : ℕ) (v : Vector) : Vector :=
  fun j => I ^ n * v (n-j)

def Iop (n : ℕ) (v : Vector) : Vector :=
  fun j => I * ((j+1 : ℕ) * (if j < n then v (j+1) else 0) +
    (n+1-j : ℕ) * (if j = 0 then 0 else v (j-1)))

def Y (n : ℕ) (v : Vector) : Vector :=
  let u := invK n (invK n v)
  fun j => K n (K n (Qi n u - Iop n u)) j / 8

theorem weight_sq (n j : ℕ) : weight n j ^ 2 = (weightSq n j : ℂ) := by
  unfold weightSq weight
  rcases le_total (2*j) n with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]
    push_cast
    rfl
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    push_cast
    ring

theorem K_sq (n : ℕ) (v : Vector) (j : ℕ) :
    K n (K n v) j = -(weightSq n j : ℂ) * v j := by
  unfold K
  rw [← weight_sq]
  linear_combination weight n j ^ 2 * v j * Complex.I_sq

theorem invK_sq (n : ℕ) (v : Vector) (j : ℕ) :
    invK n (invK n v) j = -(v j / (weightSq n j : ℂ)) := by
  unfold invK
  rw [div_div, ← sq, mul_pow, Complex.I_sq, weight_sq, neg_one_mul,div_neg_eq_neg_div]

theorem audit {t : Term} (ht : t ∈ terms) :
    exactQuotient vectorScale t.d3 = true ∧
    exactQuotient vectorScale t.d1 = true ∧
    exactQuotient meridianScale (2 ^ ((t.n - 1) / 2)) = true ∧
    ∀ j ≤ t.n, exactQuotient pScale (weightSq t.n j) = true := by
  have h := List.all_eq_true.mp denominatorAudit t ht
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1.1.2,h.1.1.2,h.1.2,fun j hj => h.2 j (Nat.lt_succ_iff.mpr hj)⟩

theorem unscale {m d : ℕ} (h : exactQuotient m d = true) :
    ((m / d : ℕ) : ℂ) = (m : ℂ) / d := by
  simp only [exactQuotient,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.1
  exact (eq_div_iff hd).mpr (by exact_mod_cast h.2)

theorem power_I {t : Term} (ht : t ∈ terms) :
    I ^ t.n = I * (signPow ((t.n - 1)/2) : ℂ) := by
  have h : t.n = 3 ∨ t.n = 5 ∨ t.n = 7 := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h with h|h|h <;> rw [h] <;> norm_num [signPow,pow_succ,Complex.I_mul_I]

def input (t : Term) : Vector :=
  fun k => (binomCoeff t.n (exponent t) k : ℂ)

theorem weight_ne {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    weight t.n j ≠ 0 := by
  have h := (audit ht).2.2.2 j hj
  simp only [exactQuotient,Bool.and_eq_true,bne_iff_ne] at h
  have hn : (weightSq t.n j : ℂ) ≠ 0 := by exact_mod_cast h.1
  intro hz
  rw [← weight_sq,hz] at hn
  simp at hn

theorem K_invK {t : Term} (ht : t ∈ terms) (v : Vector) {j : ℕ} (hj : j ≤ t.n) :
    K t.n (invK t.n v) j = v j := by
  exact mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (weight_ne ht hj))

theorem invK_invK_input {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    invK t.n (invK t.n (input t)) j = -((pScaled t j : ℂ) / pScale) := by
  rw [invK_sq,pScaled,if_pos hj,Int.cast_mul,Int.ofNat_eq_coe,Int.cast_natCast,
    unscale ((audit ht).2.2.2 j hj),input]
  have h : (pScale : ℂ) ≠ 0 := by norm_num [pScale]
  simp only [div_eq_mul_inv]
  field_simp

theorem Y_input {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    Y t.n (fun k => (binomCoeff t.n (exponent t) k : ℂ)) j =
      (I / 8) * ((zScaled t j : ℂ) / pScale) := by
  let v := invK t.n (invK t.n (input t))
  have h₁ : (if j < t.n then v (j+1) else 0) = -((pScaled t (j+1) : ℂ) / pScale) := by
    split
    next h => exact invK_invK_input ht h
    next h => simp [pScaled,show ¬ j+1 ≤ t.n by omega]
  have h₂ : (if j = 0 then 0 else v (j-1)) =
      -(((if j = 0 then 0 else pScaled t (j-1) : ℤ) : ℂ) / pScale) := by
    split
    next => simp
    next => exact invK_invK_input ht (by omega)
  have h₃ : v (t.n-j) = -((pScaled t (t.n-j) : ℂ) / pScale) :=
    invK_invK_input ht (by omega)
  change K t.n (K t.n (Qi t.n v - Iop t.n v)) j / 8 = _
  rw [K_sq,Pi.sub_apply,Qi,Iop,h₁,h₂,h₃,power_I ht]
  simp only [zScaled,Int.cast_mul,Int.cast_sub,Int.ofNat_eq_coe,Int.cast_natCast]
  ring

/-- The coefficient in the Y image of one weighted summand of F. -/
def weightedY (ℓ : ℕ) (t : Term) (j : ℕ) : ℂ :=
  (8/I) * End8.scale ℓ * End8.coefficient ℓ t * Y t.n (End8.input t) j

theorem weightedY_eq (ℓ : ℕ) {t : Term} (ht : t ∈ terms) {j : ℕ} (hj : j ≤ t.n) :
    weightedY ℓ t j = End8.scale ℓ * End8.coefficient ℓ t *
      ((zScaled t j : ℂ) / pScale) := by
  have hy : Y t.n (End8.input t) j = (I / 8) * ((zScaled t j : ℂ) / pScale) :=
    Y_input ht hj
  rw [weightedY,hy]
  field_simp

/-- The first eight rows use the extra √2 meridian normalization. -/
def column (ℓ : ℕ) (row : Fin 10) (t : Term) : ℂ :=
  let off := (7-t.n) / 2
  if row.val < 8 then
    if off ≤ row.val ∧ row.val ≤ off + t.n then
      let j := row.val - off
      (signPow j : ℂ) * (binomCoeff t.n (t.n-j) ((t.n-ℓ)/2) : ℂ) *
        weightedY ℓ t j / (2 ^ ((t.n-1)/2))
    else 0
  else if row.val = 8 then weightedY ℓ t ((t.n - ℓ)/2)
  else
    let j := (t.n+ℓ)/2
    (signPow j : ℂ) * weightedY ℓ t j

theorem column_eq {ℓ : ℕ} (row : Fin 10) {t : Term} (ht : t ∈ terms) (hℓ : ℓ ≤ t.n) :
    column ℓ row t = End8.scale ℓ * ((entry ℓ row t : ℂ) *
      ((if ℓ = 3 then coeff3 t else coeff1 t : ℤ) : ℂ) / (commonScale : ℂ)) := by
  have hp : (pScale : ℂ) ≠ 0 := by norm_num [pScale]
  have hm : (meridianScale : ℂ) ≠ 0 := by norm_num [meridianScale]
  have hv : (vectorScale : ℂ) ≠ 0 := by norm_num [vectorScale]
  have he := unscale (audit ht).2.2.1
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  simp only [column,entry,commonScale,Int.ofNat_eq_coe,Nat.cast_mul]
  split
  · split
    · next hh =>
        rw [weightedY_eq _ ht (by omega), End8.coefficient]
        simp only [Int.cast_mul,Int.cast_natCast,he]
        field_simp
    · simp
  · split
    · rw [weightedY_eq _ ht (by omega), End8.coefficient]
      simp only [Int.cast_mul,Int.cast_natCast]
      field_simp
    · rw [weightedY_eq _ ht (by omega), End8.coefficient]
      simp only [Int.cast_mul,Int.cast_natCast]
      field_simp

end Twisted.Spectral8
end

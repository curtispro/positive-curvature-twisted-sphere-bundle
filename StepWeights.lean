import Twisted

/-!
# The low-frequency round input in Section 8

In the degree n representation the coefficient of z^(n-j) w^j is
the coefficient of X^j after setting z = 1, w = X. This gives an
ordinary polynomial model for both columns of the quaternion matrix.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.End8
open Interpolation Polynomial
open Complex (I)
open scoped ContDiff

def generatorI (x : Atlas.X) : Atlas.X := ![-x 1,x 0,x 3,-x 2]

def rotateI (u : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos u • x + Real.sin u • generatorI x

theorem rotateI_sq (u : ℝ) (x : Atlas.X) :
    (∑ i, rotateI u x i ^ 2) = ∑ i, x i ^ 2 := by
  have h1 : (rotateI u x 0)^2 + (rotateI u x 1)^2 = x 0^2 + x 1^2 := by
    simpa [rotateI,generatorI,sub_eq_add_neg] using Hopf.rotate_pair u (x 0) (x 1)
  have h2 : (rotateI u x 3)^2 + (rotateI u x 2)^2 = x 3^2 + x 2^2 := by
    simpa [rotateI,generatorI,sub_eq_add_neg] using Hopf.rotate_pair u (x 3) (x 2)
  simp only [Fin.sum_univ_succ]
  change (rotateI u x 0)^2 + ((rotateI u x 1)^2 + ((rotateI u x 2)^2 +
      ((rotateI u x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [h1,h2]

def spinI (u : ℝ) (q : Label) : Label := ⟨rotateI u q.val,(rotateI_sq u q.val).trans q.property⟩

def Z (x : Atlas.X) : Polynomial ℂ :=
  C ((x 0 : ℂ) + I*x 3) + C ((x 2 : ℂ) + I*x 1) * X

def W (x : Atlas.X) : Polynomial ℂ :=
  C (-(x 2 : ℂ) + I*x 1) + C ((x 0 : ℂ) - I*x 3) * X

def rep (ℓ n : ℕ) (v : ℕ → ℂ) (x : Atlas.X) : ℂ :=
  (∑ j ∈ Finset.range (n+1), C (v j) * Z x ^ (n-j) * W x ^ j).coeff ((n-ℓ)/2)

def input (t : Term) (j : ℕ) : ℂ := (binomCoeff t.n (exponent t) j : ℂ)

def f (ℓ : ℕ) (t : Term) (x : Atlas.X) := rep ℓ t.n (input t) x

def scale (ℓ : ℕ) : ℂ := if ℓ = 3 then (Real.sqrt 2 : ℂ) else 1

def coefficient (ℓ : ℕ) (t : Term) : ℂ :=
  ((if ℓ = 3 then coeff3 t else coeff1 t : ℤ) : ℂ) / (vectorScale : ℂ)

def weighted (ℓ : ℕ) (t : Term) (x : Atlas.X) : ℂ :=
  (8 / I) * scale ℓ * coefficient ℓ t * f ℓ t x

def ambient (ℓ : ℕ) (x : Atlas.X) : ℂ :=
  (terms.map (fun t => weighted ℓ t x)).sum

def F (ℓ : ℕ) (q : Label) : ℂ := ambient ℓ q.val

def minus (q : Label) : ℝ := (F 3 q + F 1 q).re

def plus (q : Label) : ℝ :=
  (minus (Hopf.spin (Real.pi/2) q) - minus q) / Real.sqrt 2

theorem plus_eq (q : Label) :
    plus q = (minus (Hopf.spin (Real.pi/2) q) - minus q) / Real.sqrt 2 := rfl


private theorem sign_cast (j : ℕ) : (signPow j : ℂ) = (-1 : ℂ)^j := by
  simp [signPow,neg_one_pow_eq_ite,Nat.even_iff]

theorem coeff_one_sub_X (j k : ℕ) :
    ((1-X)^j : Polynomial ℂ).coeff k = (-1:ℂ)^k * (j.choose k : ℂ) := by
  have e : (1-X : Polynomial ℂ) = C (-1 : ℂ) * (X + C (-1)) := by simp; ring
  rw [e,mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,← pow_add]
  by_cases hk : k ≤ j
  · rw [show j + (j-k) = k + 2*(j-k) by omega, pow_add,pow_mul]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private theorem folded (L : List ℕ) (f : ℕ → ℤ) :
    L.foldr (fun i acc => f i + acc) 0 = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, List.map_cons,List.sum_cons,ih]

theorem binom_coeff (n j r : ℕ) (hj : j ≤ n) :
    ((1+X)^(n-j) * (1-X)^j : Polynomial ℂ).coeff r = (binomCoeff n (n-j) r : ℂ) := by
  let f : ℕ → ℤ := fun i => signPow (r-i) * Int.ofNat
    (Nat.choose (n-j) i * Nat.choose (n-(n-j)) (r-i))
  have hb : binomCoeff n (n-j) r = ∑ i ∈ Finset.range (r+1), f i := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range, ← folded]
    rfl
  rw [hb, Int.cast_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff_one_add_X_pow,coeff_one_sub_X,f,Int.cast_mul,sign_cast,
    Nat.sub_sub_self hj,Int.ofNat_eq_coe,Int.cast_natCast,Nat.cast_mul]
  ring


theorem spinI_zero (q : Label) : spinI 0 q = q := by
  apply Subtype.ext
  simp [spinI,rotateI]

@[simp] theorem gen0 (x : Atlas.X) : generatorI x 0 = -x 1 := rfl
@[simp] theorem gen1 (x : Atlas.X) : generatorI x 1 = x 0 := rfl
@[simp] theorem gen2 (x : Atlas.X) : generatorI x 2 = x 3 := rfl
@[simp] theorem gen3 (x : Atlas.X) : generatorI x 3 = -x 2 := rfl

theorem spinI_add (u v : ℝ) (q : Label) : spinI (u+v) q = spinI u (spinI v q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spinI,rotateI,Real.sin_add,Real.cos_add] <;> ring

theorem spinI_half (q : Label) : spinI Real.pi q = Hopf.spin Real.pi q := by
  apply Subtype.ext
  simp [spinI,rotateI,Hopf.spin_half]

theorem quarter_spinI (u : ℝ) (q : Label) :
    Hopf.spin (Real.pi/2) (spinI u q) = spinI (-u) (Hopf.spin (Real.pi/2) q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spinI,rotateI,Hopf.spin,Hopf.rotate] <;> ring

theorem rotateI_smooth : ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => rotateI z.1 z.2) := by
  have h : ContDiff ℝ ∞ generatorI := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [generatorI] <;> fun_prop
  exact (contDiff_fst.cos.smul contDiff_snd).add (contDiff_fst.sin.smul (h.comp contDiff_snd))

theorem spinI_continuous : Continuous (fun z : ℝ × Label => spinI z.1 z.2) :=
  (rotateI_smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun p : ℝ × Label => (p.1,p.2.val))).subtype_mk _

private def SmoothPoly (P : Atlas.X → Polynomial ℂ) : Prop :=
  ∀ j, ContDiff ℝ ∞ (fun x => (P x).coeff j)

private theorem SmoothPoly.mul {P Q : Atlas.X → Polynomial ℂ}
    (hP : SmoothPoly P) (hQ : SmoothPoly Q) : SmoothPoly (fun x => P x * Q x) := by
  intro j
  simp only [coeff_mul]
  exact ContDiff.sum (f := fun (y : ℕ × ℕ) x => (P x).coeff y.1 * (Q x).coeff y.2)
    (fun y _ => (hP y.1).mul (hQ y.2))

private theorem SmoothPoly.pow {P : Atlas.X → Polynomial ℂ}
    (hP : SmoothPoly P) (n : ℕ) : SmoothPoly (fun x => P x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ => contDiff_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hP

private theorem linear_smooth {a b : Atlas.X → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    SmoothPoly (fun x => C (a x) + C (b x) * X) := by
  intro j
  simp only [coeff_add,coeff_C,coeff_C_mul_X]
  split_ifs <;> first | exact ha.add contDiff_const | exact contDiff_const.add hb |
    exact contDiff_const | exact ha.add hb

private theorem coord_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x : Atlas.X => (x i : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)

private theorem Z_smooth : SmoothPoly Z :=
  linear_smooth ((coord_smooth 0).add (contDiff_const.mul (coord_smooth 3)))
    ((coord_smooth 2).add (contDiff_const.mul (coord_smooth 1)))

private theorem W_smooth : SmoothPoly W :=
  linear_smooth ((coord_smooth 2).neg.add (contDiff_const.mul (coord_smooth 1)))
    ((coord_smooth 0).sub (contDiff_const.mul (coord_smooth 3)))

theorem rep_smooth (ℓ n : ℕ) (v : ℕ → ℂ) : ContDiff ℝ ∞ (rep ℓ n v) := by
  unfold rep
  simp only [finset_sum_coeff]
  apply ContDiff.sum
  intro j _
  have hC : SmoothPoly (fun _ => C (v j)) := fun _ => contDiff_const
  exact ((hC.mul (Z_smooth.pow (n-j))).mul (W_smooth.pow j)) ((n-ℓ)/2)

theorem ambient_smooth (ℓ : ℕ) : ContDiff ℝ ∞ (ambient ℓ) := by
  have h (L : List Term) : ContDiff ℝ ∞ (fun x => (L.map (fun t => weighted ℓ t x)).sum) := by
    induction L with
    | nil => exact contDiff_const
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (contDiff_const.mul (rep_smooth ℓ t.n (input t))).add ih
  exact h terms

theorem F_continuous (ℓ : ℕ) : Continuous (F ℓ) :=
  (ambient_smooth ℓ).continuous.comp continuous_subtype_val

theorem minus_smooth : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = minus q :=
  ⟨_,Complex.reCLM.contDiff.comp ((ambient_smooth 3).add (ambient_smooth 1)),fun _ => rfl⟩

private theorem phase_smooth {m : Label → ℝ}
    (h : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = m q) :
    ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label,
      f q.val = (m (Hopf.spin (Real.pi/2) q) - m q) / Real.sqrt 2 := by
  obtain ⟨f,hf,he⟩ := h
  have hs : ContDiff ℝ ∞ (Hopf.rotate (Real.pi/2)) := by
    apply contDiff_infty.mpr
    intro n
    exact (Hopf.rotate_smooth n).comp (f := fun x : Atlas.X => (Real.pi/2,x))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨fun x => (f (Hopf.rotate (Real.pi/2) x) - f x) / Real.sqrt 2,
    ((hf.comp hs).sub hf).div_const _,?_⟩
  intro q
  rw [← he,← he]
  rfl

theorem plus_smooth : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = plus q :=
  phase_smooth (m := minus) minus_smooth

theorem minus_continuous : Continuous minus := by
  obtain ⟨f,h,he⟩ := minus_smooth
  exact (h.continuous.comp continuous_subtype_val).congr he

theorem plus_continuous : Continuous plus := by
  obtain ⟨f,h,he⟩ := plus_smooth
  exact (h.continuous.comp continuous_subtype_val).congr he

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem input_product {t : Term} (ht : t ∈ terms) (P Q : Polynomial ℂ) :
    (∑ j ∈ Finset.range (t.n+1), C (input t j) * P ^ (t.n-j) * Q ^ j) =
    (P+Q)^(exponent t) * (P-Q)^(t.n - exponent t) := by
  have h : (t.n,exponent t) ∈ [(3,0),(3,3),(5,0),(5,1),(5,4),(5,5),(7,1),(7,2),(7,5),(7,6)] := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  simp only [List.mem_cons,List.not_mem_nil,or_false, Prod.mk.injEq] at h
  unfold input
  rcases h with ⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩|⟨hn,ha⟩
  all_goals
    rw [ha,hn]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,map_intCast]
    norm_num [binomCoeff,
      signPow,Nat.choose,List.range_succ,List.foldr_append]
    ring

theorem Z_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) = C (Real.cos u : ℂ) * Z x + C ((Real.sin u : ℂ)*I) * W x := by
  have hi : (C I : Polynomial ℂ)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [Z,W,rotateI]
  ring_nf
  simp only [hi]
  ring

theorem W_rotateI (u : ℝ) (x : Atlas.X) :
    W (rotateI u x) = C (Real.cos u : ℂ) * W x + C ((Real.sin u : ℂ)*I) * Z x := by
  have hi : (C I : Polynomial ℂ)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [Z,W,rotateI]
  ring_nf
  simp only [hi]
  ring

theorem Z_add_W_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) + W (rotateI u x) = C (Complex.exp (u*I)) * (Z x + W x) := by
  rw [Z_rotateI,W_rotateI,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,map_add]
  ring

theorem Z_sub_W_rotateI (u : ℝ) (x : Atlas.X) :
    Z (rotateI u x) - W (rotateI u x) = C (Complex.exp ((-u : ℝ)*I)) * (Z x - W x) := by
  rw [Z_rotateI,W_rotateI,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_mul,map_add,map_neg]
  ring

theorem exponent_weight {t : Term} (ht : t ∈ terms) :
    (exponent t : ℤ) - ((t.n - exponent t : ℕ) : ℤ) = t.r := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem char_eq {t : Term} (ht : t ∈ terms) (u : ℝ) :
    Complex.exp (u*I) ^ exponent t * Complex.exp ((-u : ℝ)*I) ^ (t.n - exponent t) =
    Complex.exp (↑((t.r:ℝ)*u)*I) := by
  have he : (exponent t : ℂ) - ((t.n - exponent t : ℕ) : ℂ) = (t.r : ℂ) := by
    exact_mod_cast exponent_weight ht
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_intCast,← he]
  congr 1
  ring

theorem f_spinI (ℓ : ℕ) {t : Term} (ht : t ∈ terms) (u : ℝ) (q : Label) :
    f ℓ t (spinI u q).val = Complex.exp (↑((t.r:ℝ)*u)*I) * f ℓ t q.val := by
  unfold f rep
  rw [input_product ht,input_product ht]
  simp only [spinI,Z_add_W_rotateI,Z_sub_W_rotateI,mul_pow]
  rw [mul_mul_mul_comm,← map_pow,← map_pow,← map_mul,char_eq ht,coeff_C_mul]

theorem weighted_spinI (ℓ : ℕ) {t : Term} (ht : t ∈ terms) (u : ℝ) (q : Label) :
    weighted ℓ t (spinI u q).val =
      Complex.exp (↑((t.r:ℝ)*u)*I) * weighted ℓ t q.val := by
  rw [weighted,weighted,f_spinI ℓ ht]
  ring

end Twisted.End8
end

import StepKernel

noncomputable section
/-! Euler evaluation of the homogeneous matrix coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Level8
open End8 Polynomial Interpolation Spectral8

def phase (u : ℝ) : ℂ := Complex.exp (u*Complex.I)

theorem phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_mul (n : ℕ) (v : ℝ) : phase (n*v) = phase v ^ n := by
  simp [phase,mul_assoc,Complex.exp_nat_mul]

theorem phase_formula (u : ℝ) :
    phase u = Real.cos u + Complex.I * Real.sin u := by
  rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]

theorem twist (p : Polynomial ℂ) (a : ℂ) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    next h => subst n; poly_close
    next => ring

def z₀ (o : Orbit) : Polynomial ℂ := C (c o:ℂ) + C (s o:ℂ)*X
def w₀ (o : Orbit) : Polynomial ℂ := C (-(s o:ℂ)) + C (c o:ℂ)*X

theorem Euler.Z_eq {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x) :
    Z q.val = C (phase (φ+x)) * (z₀ o).comp (C (phase (-2*φ)) * X) := by
  have h₁ : phase (φ+x) * phase (-2*φ) = phase (-(φ-x)) := by
    rw [← phase_add]; congr 1; poly_close
  rw [Z,z₀,add_comp,mul_comp,C_comp,C_comp,X_comp]
  rw [mul_add,← mul_assoc,← mul_assoc]
  simp only [← map_mul]
  rw [show phase (φ+x) * (s o:ℂ) * phase (-2*φ) = phase (-(φ-x)) * s o by
    rw [← h₁]; poly_close]
  simp only [phase_formula,Real.cos_neg,Real.sin_neg,h.re,h.im,h.j,h.i]
  push_cast
  congr 2 <;> try congr 1
  all_goals ring

theorem Euler.W_eq {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x) :
    W q.val = C (phase (φ-x)) * (w₀ o).comp (C (phase (-2*φ)) * X) := by
  have h₁ : phase (φ-x) * phase (-2*φ) = phase (-(φ+x)) := by
    rw [← phase_add]; congr 1; poly_close
  rw [W,w₀,add_comp,mul_comp,C_comp,C_comp,X_comp]
  rw [mul_add,← mul_assoc,← mul_assoc]
  simp only [← map_mul]
  rw [show phase (φ-x) * (c o:ℂ) * phase (-2*φ) = phase (-(φ+x)) * c o by
    rw [← h₁]; poly_close]
  simp only [phase_formula,Real.cos_neg,Real.sin_neg,h.re,h.im,h.j,h.i]
  push_cast
  congr 2 <;> try congr 1
  all_goals ring

def projection (o : Orbit) (ℓ n j : ℕ) :=
  (z₀ o ^ (n-j) * w₀ o ^ j).coeff ((n-ℓ)/2)

theorem Euler.representation {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x)
    {ℓ n : ℕ} (hℓ : ℓ ≤ n) (he : (n-ℓ)%2 = 0) (v : ℕ → ℂ) :
    rep ℓ n v q.val = ∑ j ∈ Finset.range (n+1),
      phase (ℓ*φ + ((n:ℝ)-2*j)*x) * (projection o ℓ n j * v j) := by
  unfold rep
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [h.Z_eq,h.W_eq,mul_pow,mul_pow,← map_pow,← map_pow,← pow_comp,← pow_comp]
  rw [show ∀ a b c d e : Polynomial ℂ, a * (b*c) * (d*e) = (a*b*d) * (c*e)
        from fun a b c d e => by poly_close,
      ← map_mul, ← map_mul, ← mul_comp, coeff_C_mul, twist]
  have hm : (ℓ:ℝ)+2*(((n-ℓ)/2:ℕ):ℝ) = n := by
    exact_mod_cast (show ℓ+2*((n-ℓ)/2) = n by omega)
  have hu : phase (φ+x) ^ (n-j) * phase (φ-x) ^ j * phase (-2*φ) ^ ((n-ℓ)/2)
      = phase (ℓ*φ+((n:ℝ)-2*j)*x) := by
    rw [← phase_mul, ← phase_mul, ← phase_mul, ← phase_add, ← phase_add, Nat.cast_sub hj']
    congr 1
    linear_combination -φ * hm
  unfold projection
  rw [← hu]
  poly_close

theorem projection_north (ℓ n j : ℕ) :
    projection .north ℓ n j = if j = (n-ℓ)/2 then 1 else 0 := by
  simp [projection,z₀,w₀,c,s,coeff_X_pow,eq_comm]

theorem projection_south {ℓ n j : ℕ} (hℓ : ℓ ≤ n) (he : (n-ℓ)%2 = 0) (hj : j ≤ n) :
    projection .south ℓ n j = if j = (n+ℓ)/2 then (signPow j:ℂ) else 0 := by
  have hh : (n-ℓ)/2 = n-j ↔ j = (n+ℓ)/2 := by omega
  have ha : (signPow j:ℂ) = (-1:ℂ)^j := by simp [signPow, neg_one_pow_eq_ite, Nat.even_iff]
  simp only [projection,z₀,w₀,c,s,Complex.ofReal_zero,Complex.ofReal_one,
    map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,← map_pow,mul_comm _ (C _),
    coeff_C_mul,coeff_X_pow,hh,ha]
  split <;> simp_all

theorem projection_meridian {ℓ n j : ℕ} (ho : n%2 = 1) (hj : j ≤ n) :
    projection .meridian ℓ n j = (signPow j:ℂ) * (binomCoeff n (n-j) ((n-ℓ)/2):ℂ) /
      (2 ^ ((n-1)/2)) / Real.sqrt 2 := by
  let a := (Real.sqrt 2:ℂ)/2
  have hz : z₀ .meridian = C a * (1 + X) := by simp [z₀,c,s,a,mul_add]
  have hw : w₀ .meridian = C (-a) * (1 - X) := by simp [w₀,c,s,a,mul_sub]
  have ha : (signPow j:ℂ) = (-1:ℂ)^j := by simp [signPow, neg_one_pow_eq_ite, Nat.even_iff]
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu : a^n = (1/(2^((n-1)/2)) / (Real.sqrt 2:ℂ)) := by
    have hsq : a^2 = 1/2 := by dsimp [a]; rw [div_pow,hs]; norm_num
    have hsq' : a = 1 / (Real.sqrt 2:ℂ) := by
      apply (eq_div_iff (by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity))).2
      change ((Real.sqrt 2 : ℂ)/2)*_ = _
      linear_combination hs/2
    conv_lhs => rw [show n = 2*((n-1)/2)+1 by omega, pow_succ,pow_mul,hsq,one_div,inv_pow,hsq']
    poly_close

  rw [projection,hz,hw,mul_pow,mul_pow,mul_mul_mul_comm,← map_pow,← map_pow,
    ← map_mul,coeff_C_mul,binom_coeff n j _ hj,neg_eq_neg_one_mul a,mul_pow,
    ← mul_assoc, mul_right_comm _ ((-1:ℂ)^j), ← pow_add,Nat.sub_add_cancel hj,hu,ha]
  poly_close

def synth (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (w : Fin 10 → ℂ) :=
  match o with
  | .meridian => (∑ j : Fin 8, phase (ℓ*φ + freq j*x) * w ⟨j.val,by omega⟩) / Real.sqrt 2
  | .north => phase (ℓ*φ + ℓ*x) * w 8
  | .south => phase (ℓ*φ - ℓ*x) * w 9

theorem degrees {t : Term} (ht : t ∈ terms) :
    3 ≤ t.n ∧ t.n ≤ 7 ∧ t.n%2 = 1 := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Euler.column_synth {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x)
    {ℓ : ℕ} (hl : ℓ = 3 ∨ ℓ = 1) {t : Term} (ht : t ∈ terms) :
    rep ℓ t.n (weightedY ℓ t) q.val = synth o φ x ℓ (fun i => column ℓ i t) := by
  obtain ⟨hn,hn',ho⟩ := degrees ht
  have hℓ : ℓ ≤ t.n := by omega
  have he : (t.n-ℓ)%2 = 0 := by omega
  rw [h.representation hℓ he]
  cases o

  case north =>
    rw [Finset.sum_eq_single_of_mem ((t.n-ℓ)/2) (Finset.mem_range.mpr (by omega))]
    · have hu : (t.n:ℝ) - 2*(((t.n-ℓ)/2:ℕ):ℝ) = ℓ := by
        rw [sub_eq_iff_eq_add]
        exact_mod_cast (show t.n = ℓ+2*((t.n-ℓ)/2) by omega)
      rw [hu,projection_north,if_pos rfl,one_mul]
      rfl
    · exact fun j _ hj => by rw [projection_north,if_neg hj,zero_mul,mul_zero]
  case south =>
    rw [Finset.sum_eq_single_of_mem ((t.n+ℓ)/2) (Finset.mem_range.mpr (by omega))]
    · have hm : (t.n:ℝ)+ℓ = 2*(((t.n+ℓ)/2:ℕ):ℝ) := by
        exact_mod_cast (show t.n+ℓ = 2*((t.n+ℓ)/2) by omega)
      rw [← hm,projection_south hℓ he (by omega),if_pos rfl,
        show ℓ*φ + ((t.n:ℝ)-(t.n+ℓ))*x = ℓ*φ-ℓ*x by poly_close]
      rfl
    · intro j hj hne
      rw [projection_south hℓ he (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        if_neg hne,zero_mul,mul_zero]
  case meridian =>
    let off := (7-t.n)/2
    have hoff : t.n + 2*off = 7 := by dsimp [off]; omega
    let J := Finset.univ.filter (fun j : Fin 8 => off ≤ j.val ∧ j.val ≤ off + t.n)
    let f := fun j : Fin 8 => phase (ℓ*φ + freq j*x) * column ℓ ⟨j.val,by omega⟩ t
    have hj : ∑ i ∈ J, f i = ∑ i, f i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      have hnq : ¬(off ≤ i.val ∧ i.val ≤ off+t.n) :=
        fun h' => hni (Finset.mem_filter.mpr ⟨hi,h'⟩)
      dsimp [off] at hnq
      simp only [f,column,if_pos i.isLt,if_neg hnq,mul_zero]

    change _ = (∑ i, f i) / (Real.sqrt 2:ℂ)
    rw [← hj, Finset.sum_div]
    let g : ∀ j ∈ Finset.range (t.n+1), Fin 8 :=
      fun j hj => ⟨j+off,by have := Finset.mem_range.mp hj; omega⟩
    apply Finset.sum_bij g
    · intro j hmem
      have := Finset.mem_range.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g]; omega⟩
    · intro j _ k _ heq
      have := congrArg Fin.val heq
      simp only [g] at this
      omega
    · intro j hj'
      obtain ⟨_,hij⟩ := Finset.mem_filter.mp hj'
      exact ⟨j.val-off, Finset.mem_range.mpr (by omega), Fin.ext (Nat.sub_add_cancel hij.1)⟩
    · intro j hj'
      have hjn : j ≤ t.n := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
      have hfreq : freq (g j hj') = (t.n:ℝ)-2*j := by
        have he' : (t.n:ℝ)+2*off = 7 := by exact_mod_cast hoff
        simp only [freq,g,Nat.cast_add]
        linarith
      rw [projection_meridian ho hjn]
      dsimp only [f]
      rw [hfreq]
      dsimp only [column,g]
      rw [if_pos (show j+off < 8 by omega),if_pos (show off ≤ j+off ∧ j+off ≤ off+t.n by omega),
        Nat.add_sub_cancel]
      poly_close

end Twisted.Level8

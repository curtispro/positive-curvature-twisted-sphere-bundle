import StepEuler
import StepPhase
import StepPole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

/-!
# The differential operator on the actual symmetric power matrix coefficients

Differentiate each polynomial coefficient as a complex-valued function of
one real variable. This keeps the vector space finite in every calculation
without imposing a topology on the whole polynomial ring.
-/
namespace Twisted.Spectral8
open End8 Polynomial Interpolation
open Complex (I)

abbrev P := Polynomial ℂ

private def Jet (f : ℝ → P) (df : P) : Prop :=
  ∀ j, HasDerivAt (fun s => (f s).coeff j) (df.coeff j) 0

private theorem Jet.const (a : P) : Jet (fun _ => a) 0 := by
  intro j
  simpa only [coeff_zero] using hasDerivAt_const (0 : ℝ) (a.coeff j)

private theorem Jet.mul {f g : ℝ → P} {df dg : P} (hf : Jet f df) (hg : Jet g dg) :
    Jet (fun s => f s * g s) (df * g 0 + f 0 * dg) := by
  intro j
  simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  exact (hf a.1).fun_mul (hg a.2)

private theorem Jet.pow {f : ℝ → P} {df : P} (hf : Jet f df) (n : ℕ) :
    Jet (fun s => f s ^ n) ((n : P) * f 0 ^ (n-1) * df) := by
  induction n with
  | zero => simpa using Jet.const 1
  | succ n ih =>
    simp only [pow_succ (f _),Nat.succ_sub_one,Nat.cast_succ]
    have hd := ih.mul hf
    have he : (n : P) * f 0 ^ (n-1) * df * f 0 + f 0 ^ n * df =
        (n+1 : P) * f 0 ^ n * df := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one,pow_succ]
        poly_close
    rw [← he]
    exact hd

private theorem jet_trig (f g : P) :
    Jet (fun s => C (Real.cos s : ℂ) * f + C (Real.sin s : ℂ) * g) g := by
  intro j
  simp only [coeff_add,coeff_C_mul]
  simpa using (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (f.coeff j)).fun_add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (g.coeff j)))

@[simp] private theorem ig0 (x : Atlas.X) : generatorI x 0 = -x 1 := rfl
@[simp] private theorem ig1 (x : Atlas.X) : generatorI x 1 = x 0 := rfl
@[simp] private theorem ig2 (x : Atlas.X) : generatorI x 2 = x 3 := rfl
@[simp] private theorem ig3 (x : Atlas.X) : generatorI x 3 = -x 2 := rfl

private theorem i_zero (q : Label) : spinI 0 q = q := by
  apply Subtype.ext
  simp [spinI,rotateI]

theorem Z_spinI (q : Label) (s : ℝ) :
    Z (spinI s q).val = C (Real.cos s : ℂ) * Z q.val +
      C (Real.sin s : ℂ) * (C I * W q.val) := by
  simp [Z,W,spinI,rotateI,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  poly_close

theorem W_spinI (q : Label) (s : ℝ) :
    W (spinI s q).val = C (Real.cos s : ℂ) * W q.val +
      C (Real.sin s : ℂ) * (C I * Z q.val) := by
  simp [Z,W,spinI,rotateI,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  poly_close

theorem Z_spin (q : Label) (s : ℝ) :
    Z (Hopf.spin s q).val = C (Real.cos s : ℂ) * Z q.val +
      C (Real.sin s : ℂ) * (C I * Z q.val) := by
  simp [Z,Hopf.spin,Hopf.rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  poly_close

theorem W_spin (q : Label) (s : ℝ) :
    W (Hopf.spin s q).val = C (Real.cos s : ℂ) * W q.val +
      C (Real.sin s : ℂ) * (-(C I) * W q.val) := by
  simp [W,Hopf.spin,Hopf.rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  poly_close

private def mon (n j : ℕ) (z w : P) : P := z^(n-j) * w^j

private theorem scale_pow (m : ℕ) (z d : P) :
    m * z ^ (m-1) * (d*z) = m * d * z^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

private theorem mon_K {z w : ℝ → P} (hz : Jet z (C I * z 0)) (hw : Jet w (-C I * w 0))
    (n j : ℕ) (hj : j ≤ n) :
    Jet (fun s => mon n j (z s) (w s)) (C (I * weight n j) * mon n j (z 0) (w 0)) := by
  have hd := (hz.pow (n-j)).mul (hw.pow j)
  rw [scale_pow,scale_pow] at hd
  unfold mon weight
  have he : C (I * ((n:ℂ) - 2*j)) * (z 0 ^ (n-j) * w 0 ^ j) =
      (n-j : ℕ) * C I * z 0 ^ (n-j) * w 0 ^ j +
        z 0 ^ (n-j) * (j * -C I * w 0 ^ j) := by
    simp only [map_mul,map_sub,map_ofNat,map_natCast,Nat.cast_sub hj]
    poly_close
  rw [he]
  exact hd

private theorem mon_I {z w : ℝ → P} (hz : Jet z (C I * w 0)) (hw : Jet w (C I * z 0))
    (n j : ℕ) (hj : j ≤ n) :
    Jet (fun s => mon n j (z s) (w s))
      ((n-j : ℕ) * C I * mon n (j+1) (z 0) (w 0) +
        j * C I * mon n (j-1) (z 0) (w 0)) := by
  have hd := (hz.pow (n-j)).mul (hw.pow j)
  have he : (n-j : ℕ) * C I * mon n (j+1) (z 0) (w 0) =
      (n-j : ℕ) * z 0 ^ (n-j-1) * (C I * w 0) * w 0 ^ j := by
    rw [mon, Nat.sub_add_eq,pow_succ]
    poly_close
  have he' : j * C I * mon n (j-1) (z 0) (w 0) =
      z 0 ^ (n-j) * (j * w 0 ^ (j-1) * (C I * z 0)) := by
    by_cases h : j = 0
    · simp [h]
    rw [mon,show n-(j-1) = n-j+1 by omega,pow_succ]
    poly_close
  rw [he,he']
  exact hd

private def hom (n : ℕ) (v : Vector) (z w : P) : P :=
  ∑ j ∈ Finset.range (n+1), C (v j) * mon n j z w

private theorem rep_hom (ℓ n : ℕ) (v : Vector) (x : Atlas.X) :
    rep ℓ n v x = (hom n v (Z x) (W x)).coeff ((n-ℓ)/2) := by simp only [rep,hom,mon,mul_assoc]

private theorem jet_hom {z w : ℝ → P} {n : ℕ} {d : ℕ → P} (v : Vector)
    (h : ∀ j ≤ n, Jet (fun s => mon n j (z s) (w s)) (d j)) :
    Jet (fun s => hom n v (z s) (w s))
      (∑ j ∈ Finset.range (n+1), C (v j) * d j) := by
  intro k
  simp only [hom,finset_sum_coeff,coeff_C_mul]
  apply HasDerivAt.fun_sum
  intro j hj
  exact (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k).const_mul (v j)

private theorem sum_shift_R (n : ℕ) (v : Vector) (z w : P) :
    (∑ j ∈ Finset.range (n+1), C (v j) *
      ((n-j : ℕ) * C I * mon n (j+1) z w)) =
    ∑ j ∈ Finset.range (n+1), C (I * ((n+1-j : ℕ) *
      (if j = 0 then 0 else v (j-1)))) * mon n j z w := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j =>
    C (I * ((n+1-j : ℕ) * (if j = 0 then 0 else v (j-1)))) * mon n j z w)]
  simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,add_zero,if_true,map_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.add_sub_add_right,
    map_mul,map_natCast]
  poly_close

private theorem sum_shift_L (n : ℕ) (v : Vector) (z w : P) :
    (∑ j ∈ Finset.range (n+1), C (v j) *
      (j * C I * mon n (j-1) z w)) =
    ∑ j ∈ Finset.range (n+1), C (I * ((j+1 : ℕ) *
      (if j < n then v (j+1) else 0))) * mon n j z w := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ (fun j =>
    C (I * ((j+1 : ℕ) * (if j < n then v (j+1) else 0))) * mon n j z w)]
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,lt_self_iff_false,if_false,map_zero]
  apply Finset.sum_congr rfl
  intro j h
  simp only [if_pos (Finset.mem_range.mp h),Nat.succ_sub_one,map_mul,map_natCast]
  poly_close

theorem rep_K (ℓ n : ℕ) (v : Vector) (q : Label) :
    HasDerivAt (fun s => rep ℓ n v (Hopf.spin s q).val)
      (rep ℓ n (K n v) q.val) 0 := by
  have hz : Jet (fun s => Z (Hopf.spin s q).val) (C I * Z (Hopf.spin 0 q).val) := by
    simp_rw [Hopf.spin_zero,Z_spin]
    exact jet_trig _ _
  have hw : Jet (fun s => W (Hopf.spin s q).val) (-C I * W (Hopf.spin 0 q).val) := by
    simp_rw [Hopf.spin_zero,W_spin]
    exact jet_trig _ _
  have hd := jet_hom v (fun j (hj : j ≤ n) => mon_K hz hw n j hj) ((n-ℓ)/2)
  simp only [Hopf.spin_zero] at hd
  simp only [rep_hom]
  apply hd.congr_deriv
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [K,map_mul]
  poly_close

theorem rep_I (ℓ n : ℕ) (v : Vector) (q : Label) :
    HasDerivAt (fun s => rep ℓ n v (spinI s q).val)
      (rep ℓ n (Iop n v) q.val) 0 := by
  have hz : Jet (fun s => Z (spinI s q).val) (C I * W (spinI 0 q).val) := by
    simp_rw [i_zero,Z_spinI]
    exact jet_trig _ _
  have hw : Jet (fun s => W (spinI s q).val) (C I * Z (spinI 0 q).val) := by
    simp_rw [i_zero,W_spinI]
    exact jet_trig _ _
  have hd := jet_hom v (fun j (hj : j ≤ n) => mon_I (z := fun s => Z (spinI s q).val) (w := fun s => W (spinI s q).val) hz hw n j hj) ((n-ℓ)/2)
  simp only [i_zero] at hd
  simp only [rep_hom]
  apply hd.congr_deriv
  congr 1
  simp only [mul_add,Finset.sum_add_distrib]
  rw [sum_shift_R,sum_shift_L,add_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Iop,mul_add I,map_add,add_mul]

theorem rep_Qi (ℓ n : ℕ) (v : Vector) (q : Label) :
    rep ℓ n v (spinI (Real.pi/2) q).val = rep ℓ n (Qi n v) q.val := by
  simp only [rep_hom,hom,Z_spinI,W_spinI,Real.cos_pi_div_two,Real.sin_pi_div_two,
    Complex.ofReal_zero,Complex.ofReal_one,map_zero,map_one,zero_mul,zero_add,one_mul]
  congr 1
  rw [← Finset.sum_range_reflect _ (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [mon,Qi,Nat.succ_sub_one,Nat.sub_sub_self h,mul_pow,map_mul,map_pow]
  rw [show (C I)^n = (C I)^j * (C I)^(n-j) by rw [← pow_add,Nat.add_sub_of_le h]]
  poly_close

theorem rep_sub (ℓ n : ℕ) (v w : Vector) (x : Atlas.X) :
    rep ℓ n (v-w) x = rep ℓ n v x - rep ℓ n w x := by
  simp only [rep_hom,hom,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,coeff_sub]

theorem rep_scalar (ℓ n : ℕ) (v : Vector) (a : ℂ) (x : Atlas.X) :
    rep ℓ n (fun j => a * v j) x = a * rep ℓ n v x := by
  simp only [rep_hom,hom,map_mul,mul_assoc,← Finset.mul_sum,coeff_C_mul]

/-- The actual right actions on functions on the spin sphere. -/
def KField (f : Label → ℂ) (q : Label) : ℂ :=
  deriv (fun s => f (Hopf.spin s q)) 0

def IField (f : Label → ℂ) (q : Label) : ℂ :=
  deriv (fun s => f (spinI s q)) 0

def QField (f : Label → ℂ) (q : Label) : ℂ :=
  f (spinI (Real.pi/2) q)

/-- This part of the operator takes the twice-integrated field as input. -/
def YField (u : Label → ℂ) (q : Label) : ℂ :=
  KField (KField (QField u - IField u)) q / 8

def amplitude (ℓ : ℕ) (t : Term) : ℂ :=
  (8/I) * End8.scale ℓ * End8.coefficient ℓ t

def field (ℓ : ℕ) (v : Term → Vector) (q : Label) : ℂ :=
  (terms.map fun t => amplitude ℓ t * rep ℓ t.n (v t) q.val).sum

private theorem list_deriv (ts : List Term) (f : Term → ℝ → ℂ) (d : Term → ℂ)
    (h : ∀ t, HasDerivAt (f t) (d t) 0) :
    HasDerivAt (fun s => (ts.map fun t => f t s).sum) (ts.map d).sum 0 := by
  induction ts with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h t).fun_add ih

theorem field_hasDerivK (ℓ : ℕ) (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => field ℓ v (Hopf.spin s q))
      (field ℓ (fun t => K t.n (v t)) q) 0 :=
  list_deriv terms (fun t s => amplitude ℓ t * rep ℓ t.n (v t) (Hopf.spin s q).val)
    (fun t => amplitude ℓ t * rep ℓ t.n (K t.n (v t)) q.val)
    (fun t => (rep_K ℓ t.n (v t) q).const_mul _)

theorem field_hasDerivI (ℓ : ℕ) (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => field ℓ v (spinI s q))
      (field ℓ (fun t => Iop t.n (v t)) q) 0 :=
  list_deriv terms (fun t s => amplitude ℓ t * rep ℓ t.n (v t) (spinI s q).val)
    (fun t => amplitude ℓ t * rep ℓ t.n (Iop t.n (v t)) q.val)
    (fun t => (rep_I ℓ t.n (v t) q).const_mul _)

theorem field_K (ℓ : ℕ) (v : Term → Vector) :
    KField (field ℓ v) = field ℓ (fun t => K t.n (v t)) :=
  funext fun q => (field_hasDerivK ℓ v q).deriv

theorem field_I (ℓ : ℕ) (v : Term → Vector) :
    IField (field ℓ v) = field ℓ (fun t => Iop t.n (v t)) :=
  funext fun q => (field_hasDerivI ℓ v q).deriv

theorem field_Q (ℓ : ℕ) (v : Term → Vector) :
    QField (field ℓ v) = field ℓ (fun t => Qi t.n (v t)) := by
  funext q
  simp only [QField,field,rep_Qi]

private theorem list_sub (l : List Term) (f g : Term → ℂ) :
    (l.map fun t => f t - g t).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem field_sub (ℓ : ℕ) (v w : Term → Vector) :
    field ℓ v - field ℓ w = field ℓ (fun t => v t - w t) := by
  funext q
  simp only [field,Pi.sub_apply,rep_sub,mul_sub,list_sub]

theorem field_congr (ℓ : ℕ) {v w : Term → Vector}
    (h : ∀ t ∈ terms, ∀ j ≤ t.n, v t j = w t j) : field ℓ v = field ℓ w := by
  funext q
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have he : rep ℓ t.n (v t) q.val = rep ℓ t.n (w t) q.val := by
    unfold rep
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [h t ht j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [he]

def primitive (ℓ : ℕ) : Label → ℂ :=
  field ℓ (fun t => invK t.n (invK t.n (End8.input t)))

theorem Y_F (ℓ : ℕ) (q : Label) :
    YField (primitive ℓ) q =
      (terms.map fun t => rep ℓ t.n (weightedY ℓ t) q.val).sum := by
  rw [YField,primitive,field_Q,field_I,field_sub,field_K,field_K,field,div_eq_mul_inv,
    ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  let v := invK t.n (invK t.n (End8.input t))
  let u := K t.n (K t.n (Qi t.n v - Iop t.n v))
  have he : weightedY ℓ t = fun j => (amplitude ℓ t / 8) * u j := by
    funext j
    change amplitude ℓ t * (u j / 8) = _
    poly_close
  rw [he,rep_scalar]
  change amplitude ℓ t * rep ℓ t.n u q.val * (8:ℂ)⁻¹ = _
  poly_close

theorem rep_half {t : Term} (ht : t ∈ terms) (ℓ : ℕ) (v : Vector) (q : Label) :
    rep ℓ t.n v (Hopf.spin Real.pi q).val = -rep ℓ t.n v q.val := by
  have h : t.n = 3 ∨ t.n = 5 ∨ t.n = 7 := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ho : (-1 : P)^t.n = -1 := by
    rcases h with h | h | h <;> rw [h] <;> norm_num
  simp only [rep_hom,hom,Z_spin,W_spin,Real.cos_pi,Real.sin_pi,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_zero,map_neg,map_one,map_zero,zero_mul,add_zero]
  rw [← coeff_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hs : (-1 : P)^(t.n-j) * (-1 : P)^j = -1 := by
    rw [← pow_add,Nat.sub_add_cancel hle,ho]
  simp only [mon,mul_pow]
  linear_combination (C (v j) * Z q.val ^ (t.n-j) * W q.val ^ j) * hs

theorem field_half (ℓ : ℕ) (v : Term → Vector) (q : Label) :
    field ℓ v (Hopf.spin Real.pi q) = -field ℓ v q := by
  unfold field
  rw [← neg_one_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [rep_half ht]
  ring

theorem field_continuous (ℓ : ℕ) (v : Term → Vector) : Continuous (field ℓ v) := by
  have h (l : List Term) :
      Continuous (fun q : Label => (l.map fun t =>
        amplitude ℓ t * rep ℓ t.n (v t) q.val).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (continuous_const.mul ((rep_smooth ℓ t.n (v t)).continuous.comp
        continuous_subtype_val)).add ih
  exact h terms

/-!
# The half-period integral and the real endpoint operator

The two spectral inverses are identified with integration along the
actual round flow, using the antipodal sign at the end of a half-period.
Both right derivatives and right translation by i then act on the same
real primitive used in the first variation.
-/
open Interpolation
open Hopf (spin spin_add spin_zero)

def realField (v : Term → Vector) (q : Label) : ℝ :=
  (field 3 v q + field 1 v q).re

theorem realField_input : realField End8.input = End8.minus := rfl

theorem realField_continuous (v : Term → Vector) : Continuous (realField v) :=
  Complex.continuous_re.comp ((field_continuous 3 v).add (field_continuous 1 v))

theorem realField_odd (v : Term → Vector) : Kernel9.Odd (realField v) := by
  intro q
  simp only [realField,field_half,Complex.add_re,Complex.neg_re]
  ring

theorem realField_hasDerivK (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => realField v (spin s q))
      (realField (fun t => K t.n (v t)) q) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((field_hasDerivK 3 v q).fun_add (field_hasDerivK 1 v q))

theorem realField_hasDerivI (v : Term → Vector) (q : Label) :
    HasDerivAt (fun s => realField v (End8.spinI s q))
      (realField (fun t => Iop t.n (v t)) q) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((field_hasDerivI 3 v q).fun_add (field_hasDerivI 1 v q))

theorem realField_along_K (v : Term → Vector) :
    along spin (realField v) = realField (fun t => K t.n (v t)) :=
  funext fun q => (realField_hasDerivK v q).deriv

theorem realField_along_I (v : Term → Vector) :
    along End8.spinI (realField v) = realField (fun t => Iop t.n (v t)) :=
  funext fun q => (realField_hasDerivI v q).deriv

theorem realField_Q (v : Term → Vector) :
    (fun p => realField v (End8.spinI (Real.pi/2) p)) = realField (fun t => Qi t.n (v t)) := by
  funext p
  change (QField (field 3 v) p + QField (field 1 v) p).re = _
  rw [field_Q,field_Q]
  rfl

theorem realField_sub (v w : Term → Vector) :
    realField v - realField w = realField (fun t => v t - w t) := by
  funext q
  simp only [Pi.sub_apply,realField,← field_sub,Complex.add_re,Complex.sub_re]
  ring

theorem realField_hasDerivAt (v : Term → Vector) (q : Label) (s : ℝ) :
    HasDerivAt (fun x => realField v (spin x q))
      (realField (fun t => K t.n (v t)) (spin s q)) s := by
  have h := realField_hasDerivK v (spin s q)
  rw [← sub_self s] at h
  simpa only [← spin_add,sub_add_cancel] using h.comp_sub_const s s

theorem integrate_K (v : Term → Vector) :
    Kernel9.primitive (realField (fun t => K t.n (v t))) = realField v := by
  funext q
  let f := realField (fun t => K t.n (v t))
  have hc : Continuous (fun s => f (spin s q)) :=
    Hopf.cylinder.continuous_orbit_value (realField_continuous _) q
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun s => realField v (spin s q)) (f' := fun s => f (spin s q))
    (fun s _ => realField_hasDerivAt v q s) (hc.intervalIntegrable _ _)
  change Kernel9.primitive f q = _
  rw [Kernel9.primitive,he]
  simp only [spin_zero,realField_odd v q]
  ring

theorem realField_invK (v : Term → Vector) :
    Kernel9.primitive (realField v) = realField (fun t => invK t.n (v t)) := by
  have he : realField (fun t => K t.n (invK t.n (v t))) = realField v := by
    have h (ℓ : ℕ) : field ℓ (fun t => K t.n (invK t.n (v t))) = field ℓ v :=
      field_congr ℓ (fun t ht _ hj => K_invK ht _ hj)
    funext q
    rw [realField,realField,h,h]
  exact (congrArg Kernel9.primitive he.symm).trans (integrate_K _)

def realY (F : Label → ℝ) (q : Label) : ℝ :=
  let u := Kernel9.U F
  along spin (along spin ((fun p => u (End8.spinI (Real.pi/2) p)) -
    along End8.spinI u)) q / 8

theorem realY_minus (q : Label) :
    realY End8.minus q = (YField (primitive 3) q + YField (primitive 1) q).re := by
  dsimp only [realY,Kernel9.U]
  rw [← realField_input,realField_invK,realField_invK,realField_Q,realField_along_I,
    realField_sub,realField_along_K,realField_along_K]
  simp only [YField,primitive,field_I,field_Q,field_sub,field_K,realField,
    Complex.add_re,Complex.div_ofNat_re]
  ring

theorem realY_expansion (q : Label) :
    realY End8.minus q =
      ((terms.map fun t => End8.rep 3 t.n (weightedY 3 t) q.val).sum +
      (terms.map fun t => End8.rep 1 t.n (weightedY 1 t) q.val).sum).re := by
  rw [realY_minus,Y_F,Y_F]

end Twisted.Spectral8

/-!
# Summing the spectral output on the three distinguished levels

Linearity of the Fourier synthesis lets us sum the integer columns before
taking real parts. The common denominator in the interpolation table is
removed exactly, including the additional square root on the meridians.
-/

namespace Twisted.Level8
open Spectral8 Interpolation

private theorem synth_add (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (a b : Fin 10 → ℂ) :
    synth o φ x ℓ (fun i => a i + b i) = synth o φ x ℓ a + synth o φ x ℓ b := by
  cases o <;> simp only [synth,mul_add,Finset.sum_add_distrib,add_div]

private theorem synth_list (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (l : List Term) :
    (l.map fun t => synth o φ x ℓ (fun i => column ℓ i t)).sum =
      synth o φ x ℓ (fun i => (l.map fun t => column ℓ i t).sum) := by
  induction l with
  | nil => cases o <;> simp [synth]
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (synth_add o φ x ℓ (fun i => column ℓ i t)
      (fun i => (l.map fun t => column ℓ i t).sum)).symm

private def coeff (ℓ : ℕ) (t : Term) : ℤ := if ℓ = 3 then coeff3 t else coeff1 t

private theorem sum_scaled (ℓ : ℕ) (i : Fin 10) (l : List Term) :
    (l.map fun t => End8.scale ℓ * ((entry ℓ i t : ℂ) *
        (coeff ℓ t : ℂ) / (commonScale : ℂ))).sum =
      End8.scale ℓ * (((l.foldr (fun t a => entry ℓ i t * coeff ℓ t + a) (0:ℤ) : ℤ) : ℂ) /
        (commonScale : ℂ)) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,List.foldr_cons,ih,Int.cast_add,Int.cast_mul,
      add_div,mul_add]

private theorem sum_column {ℓ : ℕ} (hl : ℓ = 3 ∨ ℓ = 1) (i : Fin 10) :
    (terms.map fun t => column ℓ i t).sum =
      End8.scale ℓ * (normalized ℓ (coeff ℓ) i : ℂ) := by
  have h : terms.map (fun t => column ℓ i t) =
      terms.map (fun t => End8.scale ℓ * ((entry ℓ i t : ℂ) *
        (coeff ℓ t : ℂ) / (commonScale : ℂ))) := by
    apply List.map_congr_left
    intro t ht
    have hn := (degrees ht).1
    exact column_eq i ht (by omega)
  rw [h,sum_scaled,normalized,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  rfl

private theorem synth_real (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (w : Fin 10 → ℚ) (b : ℝ) :
    (synth o φ x ℓ (fun i => (b:ℂ) * (w i : ℂ))).re = b * series o φ x ℓ w := by
  have hp (u : ℝ) (a : ℚ) :
      (phase u * ((b:ℂ) * (a:ℂ))).re = b * ((a:ℝ) * Real.cos u) := by
    rw [phase_formula,← Complex.ofReal_ratCast]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  cases o
  · simp only [synth,series,Complex.div_ofReal_re,Complex.re_sum,hp,
      ← Finset.mul_sum,mul_div_assoc]
  · exact hp _ _
  · exact hp _ _

private theorem sum_real {o : Orbit} {q : Label} {φ x : ℝ} (he : Euler o q φ x)
    {ℓ : ℕ} (hl : ℓ = 3 ∨ ℓ = 1) :
    ((terms.map fun t => End8.rep ℓ t.n (weightedY ℓ t) q.val).sum).re =
      (if ℓ = 3 then Real.sqrt 2 else 1) * series o φ x ℓ (normalized ℓ (coeff ℓ)) := by
  have h : terms.map (fun t => End8.rep ℓ t.n (weightedY ℓ t) q.val) =
      terms.map (fun t => synth o φ x ℓ (fun i => column ℓ i t)) :=
    List.map_congr_left (fun _ ht => he.column_synth hl ht)
  rw [h,synth_list]
  have hs : End8.scale ℓ = ((if ℓ = 3 then Real.sqrt 2 else 1 : ℝ) : ℂ) := by
    by_cases hℓ : ℓ = 3 <;> simp [End8.scale,hℓ]
  simp_rw [sum_column hl,hs]
  exact synth_real _ _ _ _ _ _

/-- The spectral operator on the actual real endpoint polynomial has
the Fourier expansion prescribed by the two interpolation tables. -/
theorem y_minus {o : Orbit} {q : Label} {φ x : ℝ} (he : Euler o q φ x) :
    Spectral8.realY End8.minus q = Y₂ o φ x := by
  rw [realY_expansion,Complex.add_re,sum_real he (Or.inl rfl),sum_real he (Or.inr rfl)]
  simp only [Y₂,if_true,show (1:ℕ) ≠ 3 by decide,if_false,one_mul]
  rfl

end Twisted.Level8

/-! Explicit round reference variation, in the common moving frame T,K,I,J.
The right input is transported by the quaternion exp(kπ/4).
Only the two K-transverse coefficients are interpolated. -/

namespace Twisted.First9
open Kernel9 End8 Spectral8 PolarCalculation Filter Topology

def P (q : Label) := Hopf.spin (Real.pi/4) q
def Fp (q : Label) := plus (P q)
def Hp' (q : Label) := Hp (P q)
def y₁ (q : Label) := realY plus (P q)
def y₂ : Label → ℝ := realY minus

theorem fp_continuous : Continuous Fp := by
  have hP : Continuous P := Hopf.spin_continuous.comp (f := fun q : Label => (Real.pi/4,q)) (continuous_const.prodMk continuous_id)
  exact plus_continuous.comp hP

theorem fp_odd : Kernel9.Odd Fp := by
  intro q
  unfold Fp P
  rw [← Hopf.spin_add,add_comm,Hopf.spin_add]
  exact plus_odd _ _ (Hopf.spin_half _)

theorem fm_odd : Kernel9.Odd minus := odd_iff_antipodal.mpr minus_odd

def cutoff (δ t : ℝ) := Real.smoothTransition (t/δ-1) *
  Real.smoothTransition ((Real.pi-t)/δ-1)

def li := Gauge9.LKI minus Fp y₁ y₂
def lj := Gauge9.LKJ minus Fp y₁ y₂
def ti := Gauge9.TI minus Fp y₁ y₂
def tj := Gauge9.TJ minus Fp y₁ y₂

def ki (δ : ℝ) : FieldOnCylinder := fun t q =>
  (1-cutoff δ t) * (-(bPlus t * Hp' q)) + cutoff δ t * (li t q + w₁ (y₁ q) t)

def kj (δ : ℝ) : FieldOnCylinder := fun t q =>
  (1-cutoff δ t) * (bMinus t * Hm q) + cutoff δ t * (lj t q + w₂ (y₂ q) t)

def ii : FieldOnCylinder := fun t q => -(bPlus t * Fp q)
def jj : FieldOnCylinder := fun t q => -(bMinus t * minus q)

def coeffs (δ : ℝ) : Coeffs := Coeffs.ofMixed minus Fp ti tj (ki δ) (kj δ) ii jj

variable {δ t : ℝ}

theorem cut_left (hδ : 0 < δ) (ht : t ≤ δ) : cutoff δ t = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr ht)),
    zero_mul]

theorem cut_right (hδ : 0 < δ) (ht : Real.pi-t ≤ δ) : cutoff δ t = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr ht)),
    mul_zero]

theorem cut_middle (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) :
    cutoff δ t = 1 := by
  have h1 : 2 ≤ t/δ := (le_div_iff₀ hδ).mpr hl
  have h2 : 2 ≤ (Real.pi-t)/δ := (le_div_iff₀ hδ).mpr hr
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t/δ-1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (Real.pi-t)/δ-1),one_mul]

/-- The complete left pole jet in the common frame. -/
theorem left_jet (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t) (hl : t ≤ δ) (q : Label) :
    (coeffs δ).tt t q = 0 ∧ (coeffs δ).tk t q = 0 ∧ (coeffs δ).ti t q = 0 ∧
    (coeffs δ).tj t q = 0 ∧ (coeffs δ).kk t q = t * minus q ∧
    (coeffs δ).ki t q = 0 ∧ (coeffs δ).kj t q = t * Hm q ∧ (coeffs δ).ii t q = 0 ∧
    (coeffs δ).ij t q = 0 ∧ (coeffs δ).jj t q = -(t * minus q) := by
  have hh := hl.trans_lt hd
  obtain ⟨hx,_,ht'⟩ := left_collar minus Fp hh q
  obtain ⟨hi,hj⟩ := Gauge9.left_collar minus Fp y₁ y₂ ht hh q
  obtain ⟨hb,hp,_⟩ := left_profiles hh
  simp only [coeffs,Coeffs.ofMixed,ti,tj,ki,kj,ii,jj,ht',kTX,hx,hi,hj,cut_left hδ hl,
    hb,hp,zero_mul,sub_zero,one_mul,add_zero,neg_zero,and_self]

/-- The right jet uses the inward frame (-T,J,I,-K). -/
theorem right_jet (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t)
    (hr : Real.pi-t ≤ δ) (q : Label) :
    (coeffs δ).tt t q = 0 ∧ (coeffs δ).tk t q = 0 ∧ (coeffs δ).ti t q = 0 ∧
    (coeffs δ).tj t q = 0 ∧ (coeffs δ).kk t q = (Real.pi-t) * Fp q ∧
    (coeffs δ).ki t q = -((Real.pi-t) * Hp' q) ∧ (coeffs δ).kj t q = 0 ∧
    (coeffs δ).ii t q = -((Real.pi-t) * Fp q) ∧
    (coeffs δ).ij t q = 0 ∧ (coeffs δ).jj t q = 0 := by
  have hh : Real.pi-1/4 < t := by linarith
  obtain ⟨hx,_,ht'⟩ := right_collar minus Fp hh q
  obtain ⟨hi,hj⟩ := Gauge9.right_collar minus Fp y₁ y₂ ht hh q
  obtain ⟨hb,hp,_⟩ := right_profiles hh
  simp only [coeffs,Coeffs.ofMixed,ti,tj,ki,kj,ii,jj,ht',kTX,hx,hi,hj,cut_right hδ hr,
    hb,hp,zero_mul,sub_zero,one_mul,add_zero,neg_zero,and_self]

/-- The two fields after subtracting the gauge. -/
def u (δ : ℝ) (q : Label) (s t : ℝ) :=
  (coeffs δ).ki t (Hopf.spin s q) - li t (Hopf.spin s q)
def v (δ : ℝ) (q : Label) (s t : ℝ) :=
  (coeffs δ).kj t (Hopf.spin s q) - lj t (Hopf.spin s q)

theorem u_eq (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) (q : Label) (s : ℝ) :
    u δ q s t = w₁ (y₁ (Hopf.spin s q)) t := by
  simp [u,coeffs,Coeffs.ofMixed,ki,cut_middle hδ hl hr]

theorem v_eq (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) (q : Label) (s : ℝ) :
    v δ q s t = w₂ (y₂ (Hopf.spin s q)) t := by
  simp [v,coeffs,Coeffs.ofMixed,kj,cut_middle hδ hl hr]

end Twisted.First9

/-!
# Both normalized moments of the circular model

The two tilt variables are evaluated on the Fourier series of Section 8.
The spin derivative and the integral in the angular variable are taken
before either radial moment is formed. The last term is the explicit
boundary correction of Section 5. No curvature or gauge identity is assumed.
-/

namespace Twisted.ModelMoments
open MeasureTheory Level8 Phase PolarCalculation Radial.Scaled

def flow₁ (o : Orbit) (φ x s : ℝ) := Y₁ o φ (x+s)
def flow₂ (o : Orbit) (φ x s : ℝ) := Y₂ o φ (x+s)

theorem phase (o : Orbit) (φ x : ℝ) : flow₁ o φ x = Y1 (flow₂ o φ x) := by
  funext s
  simp only [flow₁,Y₁,Y1,shift,Sadj,T,flow₂,add_assoc]

theorem derivatives (o : Orbit) (φ x s : ℝ) :
    HasDerivAt (flow₁ o φ x) (flow₂ o φ x s) s ∧
    HasDerivAt (flow₂ o φ x) (-flow₁ o φ x s) s :=
  harmonic_derivatives (phase o φ x) (Y₂_flow o φ x) s

def density (o : Orbit) (φ x s t : ℝ) :=
  spinQ (w₁ ∘ flow₁ o φ x) (w₂ ∘ flow₂ o φ x) s t

theorem density_eq (o : Orbit) (φ x s : ℝ) {t : ℝ} (ht : regular t) :
    density o φ x s t = Qw t (flow₁ o φ x s) (flow₂ o φ x s) :=
  spinQ_eq ht (derivatives o φ x s).1 (derivatives o φ x s).2

theorem density_formula (o : Orbit) (φ x s : ℝ) {t : ℝ} (ht : regular t) :
    density o φ x s t = radialH t * Real.sin (s+θ o φ x)^2 +
      radialH (Real.pi-t) * Real.cos (s+θ o φ x)^2 := by
  rw [density_eq o φ x s ht, pointwise t ht,flow₁,flow₂,Y₁_flow,Y₂_flow]

def average (o : Orbit) (φ x t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, density o φ x s t) / (2*Real.pi)

theorem average_eq (o : Orbit) (φ x : ℝ) {t : ℝ} (ht : regular t) :
    average o φ x t = Polar.mean radialH t := by
  have hs : IntervalIntegrable (fun s => radialH t * Real.sin (s+θ o φ x)^2)
      volume 0 (2*Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hc : IntervalIntegrable (fun s => radialH (Real.pi-t) * Real.cos (s+θ o φ x)^2)
      volume 0 (2*Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [average,funext (fun s => density_formula o φ x s ht),intervalIntegral.integral_add hs hc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    Polar.sin_mass,Polar.cos_mass,Polar.mean]
  field_simp [Real.pi_ne_zero]

theorem ae_regular : ∀ᵐ t ∂volume.restrict (Set.uIoc (0:ℝ) Real.pi), regular t := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with t h ht
  rw [Set.uIoc_of_le Real.pi_pos.le] at ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 h⟩

theorem average_mass (o : Orbit) (φ x : ℝ) (i : Side) :
    radialMass i (average o φ x) = radialMass i (Polar.mean radialH) := by
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_regular] with t ht
  rw [average_eq o φ x ht]

def rightBoundary (u v w : ℝ → ℝ) :=
  boundary (shift (Real.pi/4) (S u)) (shift (Real.pi/4) (Sadj v))
    (shift (Real.pi/4) (Sadj w))

/-- The two signed corrections, including the difference of the endpoint values. -/
def edge (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) : Side → ℝ
  | .minus => -4 * pairing (c0 (flow₁ o φ x)) (flow₂ o φ x) / (2*Real.pi) +
      (rightBoundary u v w - boundary u v w) / (4*Real.pi)
  | .plus => -4 * pairing (dPi (flow₂ o φ x)) (flow₁ o φ x) / (2*Real.pi) +
      (boundary u v w - rightBoundary u v w) / (4*Real.pi)

def value (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) (i : Side) :=
  radialMass i (average o φ x) + edge o φ x u v w i

variable {u v w : ℝ → ℝ}

theorem edge_eq (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : edge o φ x u v w i = 36/5 := by
  obtain ⟨hl,hr⟩ := slope_products (phase o φ x) (Y₂_flow o φ x)
  rw [slope_left] at hl hr
  cases i <;> simp only [edge,rightBoundary,boundary_phase hu hv hw,sub_self,zero_div,add_zero]
  · linear_combination (-1/4) * hl
  · linear_combination (1/4) * hr

theorem exact_value (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : value o φ x u v w i = Radial.referenceJ / 2 := by
  rw [value,edge_eq o φ x hu hv hw i,average_mass,add_comm,Polar.exact_reference]

theorem gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (i : Side) : 111/200 < value o φ x u v w i := by
  rw [exact_value o φ x hu hv hw i]
  linarith only [Radial.certified_reference_gain]

/-- Arbitrary integrable perturbations of the spin mean on the two collars. -/
def perturbed (o : Orbit) (φ x : ℝ) (u v w e : ℝ → ℝ) (i : Side) :=
  radialMass i (fun t => average o φ x t + e t) + edge o φ x u v w i

structure Collar (e : ℝ → ℝ) (a C : ℝ) : Prop where
  integrable : IntervalIntegrable e volume 0 Real.pi
  width : 0 < a
  separate : a ≤ Real.pi-a
  vanish : ∀ t ∈ Set.Icc a (Real.pi-a), e t = 0
  bound : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |e t| ≤ C

variable {e : ℝ → ℝ} {a C : ℝ}

theorem perturbation_cost (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ)
    (he : Collar e a C) (i : Side) :
    |perturbed o φ x u v w e i - value o φ x u v w i| ≤ 2*a*C := by
  have hm : radialMass i (fun t => average o φ x t + e t) =
      radialMass i (fun t => Polar.mean radialH t + e t) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_regular] with t ht
    rw [average_eq o φ x ht]
  rw [perturbed,value,add_sub_add_right_eq_sub,hm,average_mass]
  refine Polar.collar_error radialH_int ((Polar.mean_int radialH_int).add he.integrable)
    he.width he.separate ?_ ?_ i
  · intro t ht
    rw [he.vanish t ht,add_zero]
  · intro t ht
    rw [add_sub_cancel_left]
    exact he.bound t ht

theorem perturbed_gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (he : Collar e a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < perturbed o φ x u v w e i := by
  have hl := (abs_le.mp (perturbation_cost o φ x u v w he i)).1
  linarith only [hl,hcost,gain o φ x hu hv hw i]

/-- The error now depends on both radial time and spin. No harmonic
decomposition of the error is necessary. -/
def spinMean (E : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, E t s) / (2*Real.pi)

structure SpinCollar (E : ℝ → ℝ → ℝ) (a C : ℝ) : Prop where
  angular : ∀ t, regular t → IntervalIntegrable (E t) volume 0 (2*Real.pi)
  radial : IntervalIntegrable (spinMean E) volume 0 Real.pi
  width : 0 < a
  separate : a ≤ Real.pi-a
  vanish : ∀ t ∈ Set.Icc a (Real.pi-a), ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), E t s = 0
  bound : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |E t s| ≤ C

variable {E : ℝ → ℝ → ℝ}

theorem SpinCollar.mean_collar (he : SpinCollar E a C) : Collar (spinMean E) a C := by
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨he.radial,he.width,he.separate,?_,?_⟩
  · intro t ht
    have h₀ : (∫ s in (0:ℝ)..2*Real.pi, E t s) = ∫ _s in (0:ℝ)..2*Real.pi, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hp.le]
      exact he.vanish t ht
    simp only [spinMean,h₀,intervalIntegral.integral_zero,zero_div]
  · intro t ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=2*Real.pi) (f:=E t) (C:=C) (by
        intro s hs
        rw [Set.uIoc_of_le hp.le] at hs
        rw [Real.norm_eq_abs]
        exact he.bound t ht s ⟨hs.1.le,hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero,abs_of_pos hp] at h
    rw [spinMean, abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr h

def corrected (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (i : Side) :=
  radialMass i (spinMean (fun t s => density o φ x s t + E t s)) + edge o φ x u v w i

theorem corrected_eq (o : Orbit) (φ x : ℝ) (u v w : ℝ → ℝ)
    (he : SpinCollar E a C) (i : Side) :
    corrected o φ x u v w E i = perturbed o φ x u v w (spinMean E) i := by
  unfold corrected perturbed
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_regular] with t ht
  have hi : IntervalIntegrable (fun s => density o φ x s t) volume 0 (2*Real.pi) := by
    rw [funext (fun s => density_formula o φ x s ht)]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [spinMean,intervalIntegral.integral_add hi (he.angular t ht), add_div]
  rfl

theorem corrected_gain (o : Orbit) (φ x : ℝ) (hu : SpinOdd u) (hv : SpinOdd v)
    (hw : SpinOdd w) (he : SpinCollar E a C) (hcost : 2*a*C < 11/200) (i : Side) :
    1/2 < corrected o φ x u v w E i := by
  rw [corrected_eq o φ x u v w he i]
  exact perturbed_gain o φ x hu hv hw he.mean_collar hcost i

end Twisted.ModelMoments

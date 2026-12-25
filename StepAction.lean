import StepSpectral

/-!
# The differential operator on the actual symmetric power matrix coefficients

Differentiate each polynomial coefficient as a complex-valued function of
one real variable. This keeps the vector space finite in every calculation
without imposing a topology on the whole polynomial ring.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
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
        ring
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
  ring

theorem W_spinI (q : Label) (s : ℝ) :
    W (spinI s q).val = C (Real.cos s : ℂ) * W q.val +
      C (Real.sin s : ℂ) * (C I * Z q.val) := by
  simp [Z,W,spinI,rotateI,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  ring

theorem Z_spin (q : Label) (s : ℝ) :
    Z (Hopf.spin s q).val = C (Real.cos s : ℂ) * Z q.val +
      C (Real.sin s : ℂ) * (C I * Z q.val) := by
  simp [Z,Hopf.spin,Hopf.rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  ring

theorem W_spin (q : Label) (s : ℝ) :
    W (Hopf.spin s q).val = C (Real.cos s : ℂ) * W q.val +
      C (Real.sin s : ℂ) * (-(C I) * W q.val) := by
  simp [W,Hopf.spin,Hopf.rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [← map_pow,Complex.I_sq]
  ring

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
    ring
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
    ring
  have he' : j * C I * mon n (j-1) (z 0) (w 0) =
      z 0 ^ (n-j) * (j * w 0 ^ (j-1) * (C I * z 0)) := by
    by_cases h : j = 0
    · simp [h]
    rw [mon,show n-(j-1) = n-j+1 by omega,pow_succ]
    ring
  rw [he,he']
  exact hd

private def hom (n : ℕ) (v : Vector) (z w : P) : P :=
  ∑ j ∈ Finset.range (n+1), C (v j) * mon n j z w

private theorem rep_hom (ℓ n : ℕ) (v : Vector) (x : Atlas.X) :
    rep ℓ n v x = (hom n v (Z x) (W x)).coeff ((n-ℓ)/2) := by
  simp only [rep,hom,mon,mul_assoc]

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
  ring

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
  ring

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
  ring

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
  ring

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

theorem primitive_KK (ℓ : ℕ) : KField (KField (primitive ℓ)) = End8.F ℓ := by
  rw [primitive,field_K,field_K]
  change _ = field ℓ End8.input
  apply field_congr
  intro t ht j hj
  change I * weight t.n j * K t.n (invK t.n (invK t.n (End8.input t))) j = _
  rw [K_invK ht _ hj]
  exact K_invK ht _ hj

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
    ring
  rw [he,rep_scalar]
  change amplitude ℓ t * rep ℓ t.n u q.val * (8:ℂ)⁻¹ = _
  ring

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

theorem primitive_half (ℓ : ℕ) (q : Label) :
    primitive ℓ (Hopf.spin Real.pi q) = -primitive ℓ q :=
  field_half ℓ _ q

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

end Twisted.Spectral8
end

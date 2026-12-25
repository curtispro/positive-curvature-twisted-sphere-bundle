import FamReturnPrimitive

/-! Left spin weights of the explicit interpolant, on all of S³. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Return7
open Level8 End8 Polynomial Interpolation
open Complex (I)
open scoped ContDiff

def leftGen (x : Atlas.X) : Atlas.X := ![-x 3,-x 2,x 1,x 0]

def left (u : ℝ) (x : Atlas.X) := Real.cos u • x + Real.sin u • leftGen x

theorem left_sq (u : ℝ) (x : Atlas.X) :
    (∑ i, left u x i ^ 2) = ∑ i, x i ^ 2 := by
  have h1 : (left u x 0)^2 + (left u x 3)^2 = x 0^2 + x 3^2 := by
    simpa [left,leftGen,sub_eq_add_neg] using Hopf.rotate_pair u (x 0) (x 3)
  have h2 : (left u x 1)^2 + (left u x 2)^2 = x 1^2 + x 2^2 := by
    simpa [left,leftGen,sub_eq_add_neg] using Hopf.rotate_pair u (x 1) (x 2)
  simp only [Fin.sum_univ_succ]
  change (left u x 0)^2 + ((left u x 1)^2 + ((left u x 2)^2 +
      ((left u x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [h1,h2]

def L (u : ℝ) (q : Label) : Label := ⟨left u q.val,(left_sq u q.val).trans q.property⟩

@[simp] theorem lgen0 (x : Atlas.X) : leftGen x 0 = -x 3 := rfl
@[simp] theorem lgen1 (x : Atlas.X) : leftGen x 1 = -x 2 := rfl
@[simp] theorem lgen2 (x : Atlas.X) : leftGen x 2 = x 1 := rfl
@[simp] theorem lgen3 (x : Atlas.X) : leftGen x 3 = x 0 := rfl

theorem left_smooth (n : ℕ) : ContDiff ℝ n (fun z : ℝ × Atlas.X => left z.1 z.2) := by
  have h : ContDiff ℝ n leftGen := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (contDiff_fst.cos.smul contDiff_snd).add (contDiff_fst.sin.smul (h.comp contDiff_snd))

theorem L_add (u v : ℝ) (q : Label) : L (u+v) q = L u (L v q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [L,left,Real.sin_add,Real.cos_add] <;> ring

theorem L_zero (q : Label) : L 0 q = q := by
  apply Subtype.ext
  simp [L,left]

theorem L_pi (q : Label) : L Real.pi q = Hopf.spin Real.pi q := by
  apply Subtype.ext
  simp [L,left,Hopf.spin,Hopf.rotate]

theorem L_spin (u v : ℝ) (q : Label) : L u (Hopf.spin v q) = Hopf.spin v (L u q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [L,left,Hopf.spin,Hopf.rotate] <;> ring

theorem L_spinI (u v : ℝ) (q : Label) : L u (spinI v q) = spinI v (L u q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [L,left,spinI,rotateI] <;> ring

private theorem twist_linear (a b : ℂ) (u : ℝ) :
    C (phase u) * (C a + C b * X).comp (C (phase (-2*u)) * X) =
    C (phase u * a) + C (phase (-u) * b) * X := by
  have h₁ : phase u * phase (-2*u) = phase (-u) := by
    rw [← phase_add]; congr 1; ring
  rw [add_comp,mul_comp,C_comp,C_comp,X_comp,mul_add,← mul_assoc,← mul_assoc]
  simp only [← map_mul,← h₁]
  ring_nf

private theorem prodI (a b c d : ℝ) :
    ((a:ℂ)+I*b)*(c+I*d) = (a*c-b*d:ℝ) + I*(a*d+b*c:ℝ) := by
  push_cast
  linear_combination b*d*Complex.I_sq

theorem Z_left (u : ℝ) (x : Atlas.X) :
    Z (left u x) = C (phase u) * (Z x).comp (C (phase (-2*u)) * X) := by
  unfold Z
  rw [twist_linear,phase_formula,phase_formula,prodI,prodI]
  simp [left]
  ring_nf

theorem W_left (u : ℝ) (x : Atlas.X) :
    W (left u x) = C (phase u) * (W x).comp (C (phase (-2*u)) * X) := by
  unfold W
  rw [twist_linear,phase_formula,phase_formula,← Complex.ofReal_neg (x 2),
    show (x 0:ℂ) - I*x 3 = x 0 + I*((-x 3 : ℝ) : ℂ) by push_cast; ring,prodI,prodI]
  simp [left]
  ring_nf

theorem rep_left (u : ℝ) (x : Atlas.X) {ℓ n : ℕ}
    (hℓ : ℓ ≤ n) (he : (n-ℓ)%2 = 0) (v : ℕ → ℂ) :
    rep ℓ n v (left u x) = phase (ℓ*u) * rep ℓ n v x := by
  unfold rep
  rw [finset_sum_coeff,finset_sum_coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Z_left,W_left,mul_pow,mul_pow,← map_pow,← map_pow,← pow_comp,← pow_comp]
  rw [show ∀ a b c d e : Polynomial ℂ, a * (b*c) * (d*e) = (a*b*d) * (c*e)
        from fun a b c d e => by ring,
      ← map_mul, ← map_mul, ← mul_comp, coeff_C_mul, twist, mul_assoc (C (v j)), coeff_C_mul]
  have hm : (ℓ:ℝ)+2*(((n-ℓ)/2:ℕ):ℝ) = n := by
    exact_mod_cast (show ℓ+2*((n-ℓ)/2) = n by omega)
  have hu : phase u ^ (n-j) * phase u ^ j * phase (-2*u) ^ ((n-ℓ)/2)
      = phase (ℓ*u) := by
    rw [← phase_mul, ← phase_mul, ← phase_mul, ← phase_add, ← phase_add, Nat.cast_sub hj']
    congr 1
    linear_combination -u * hm
  rw [← hu]
  ring

def Weight (ℓ : ℕ) (G : Label → ℂ) : Prop := ∀ u q, G (L u q) = phase (ℓ*u) * G q

theorem F_weight {ℓ : ℕ} (h : ℓ = 3 ∨ ℓ = 1) : Weight ℓ (F ℓ) := by
  intro u q
  have hlist (ts : List Term) (hs : ∀ t ∈ ts, t ∈ terms) :
      (ts.map (fun t => weighted ℓ t (left u q.val))).sum =
      phase (ℓ*u) * (ts.map (fun t => weighted ℓ t q.val)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨hn,hn',ho⟩ := degrees (hs t (by simp))
      simp only [List.map_cons,List.sum_cons,ih (fun x hx => hs x (by simp [hx]))]
      unfold weighted f
      rw [rep_left u q.val (show ℓ ≤ t.n by omega) (by omega)]
      ring
  exact hlist terms (fun _ ht => ht)

end Twisted.Return7

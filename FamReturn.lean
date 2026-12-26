import FamBudgetPole
import StepEuler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-! Section 7. The actual half-angle on the spin lift, including the
    antipodal sign. The uniform divisor estimate is independent of the
    shape of the return defect. -/
namespace Twisted.Return7
open Level8

def multiplier (ℓ : ℕ) (δ : ℝ) : ℂ := -phase (ℓ*δ/2)

theorem phase_pi : phase Real.pi = -1 := by simp [phase_formula]

theorem phase_odd (ℓ : ℕ) (ho : Odd ℓ) (δ : ℝ) :
    phase (ℓ * (Real.pi + δ/2)) = multiplier ℓ δ := by
  rw [mul_add,phase_add,phase_mul,phase_pi,ho.neg_one_pow,multiplier,mul_div_assoc]
  ring

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]

theorem modulus (ℓ : ℕ) (δ : ℝ) :
    ‖multiplier ℓ δ - 1‖ = 2 * |Real.cos (ℓ*δ/4)| := by
  set x := (ℓ:ℝ)*δ/4
  have h : ((2 * Real.cos x : ℝ) : ℂ) = phase x + phase (-x) := by
    rw [phase_formula,phase_formula,Real.cos_neg,Real.sin_neg]
    push_cast
    poly_close
  have hm : multiplier ℓ δ - 1 = -(((2 * Real.cos x : ℝ) : ℂ) * phase x) := by
    rw [h,add_mul,← phase_add,← phase_add,neg_add_cancel,multiplier,
      show x+x=(ℓ:ℝ)*δ/2 by unfold x; poly_close]
    simp [phase]
    poly_close
  rw [hm,norm_neg,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem low_divisor {ℓ : ℕ} (hℓ : ℓ ≤ 3) {d δ : ℝ}
    (hd : 5 ≤ d) (hδ : |δ| ≤ 2*Real.pi/d) :
    1 < ‖multiplier ℓ δ - 1‖ := by
  have hp := Real.pi_pos
  have h : |(ℓ:ℝ)*δ/4| < Real.pi/3 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h' := (le_div_iff₀ (by linarith : 0<d)).mp hδ
    have h'' : (ℓ:ℝ) ≤ 3 := by exact_mod_cast hℓ
    nlinarith [abs_nonneg δ]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (abs_nonneg _) (by linarith : Real.pi/3 ≤ Real.pi) h
  rw [Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [modulus,abs_of_pos (by linarith)]
  linarith

theorem low_ne {ℓ : ℕ} (hℓ : ℓ ≤ 3) {d δ : ℝ}
    (hd : 5 ≤ d) (hδ : |δ| ≤ 2*Real.pi/d) :
    multiplier ℓ δ - 1 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (low_divisor hℓ hd hδ))

theorem high_ne {ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ}
    (hδ : |δ| < 2*Real.pi/ℓ) : multiplier ℓ δ - 1 ≠ 0 := by
  have h : |(ℓ:ℝ)*δ/4| < Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ)<ℓ)).mp hδ]
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp h)
  apply norm_pos_iff.mp
  rw [modulus]
  positivity

theorem high_resonance {ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ}
    (hδ : |δ| = 2*Real.pi/ℓ) : multiplier ℓ δ = 1 := by
  have h : |(ℓ:ℝ)*δ/4| = Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ),abs_of_pos (by norm_num : (0:ℝ)<4),hδ]
    have : (ℓ:ℝ) ≠ 0 := by positivity
    field_simp
    poly_close
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [modulus,← Real.cos_abs,h,Real.cos_pi_div_two,abs_zero,mul_zero]

/-! Section 7, the translated interval formula for an orbit-dependent return.
    Continuity along orbits suffices, including on invariant strata. -/
open MeasureTheory Filter Topology

variable {φ : SpinFlow} {τ : Label → ℝ} {ρ F : Label → ℂ}

structure Law (φ : SpinFlow) (τ : Label → ℝ) (ρ : Label → ℂ) : Prop where
  start : ∀ q, φ 0 q = q
  flow : ∀ s t q, φ (s+t) q = φ s (φ t q)
  period : ∀ t q, τ (φ t q) = τ q
  mult : ∀ t q, ρ (φ t q) = ρ q
  nonres : ∀ q, ρ q - 1 ≠ 0

def Mode (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) : Prop :=
  ∀ q, F (φ (τ q) q) = ρ q * F q

def primitive (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) (q : Label) : ℂ :=
  (∫ t in (0:ℝ)..τ q, F (φ t q)) / (ρ q - 1)

def U (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) : Label → ℂ :=
  primitive φ τ ρ (primitive φ τ ρ F)

theorem Mode.primitive_mode (h : Mode φ τ ρ F) (l : Law φ τ ρ) :
    Mode φ τ ρ (primitive φ τ ρ F) := by
  intro q
  have he (t : ℝ) : F (φ t (φ (τ q) q)) = ρ q * F (φ t q) := by
    rw [← l.flow, add_comm, l.flow]
    simpa only [l.period,l.mult] using h (φ t q)
  simp only [primitive,l.period,l.mult,he,intervalIntegral.integral_const_mul,mul_div_assoc]

def moving (f : ℝ → ℂ) (b s : ℝ) : ℂ :=
  ∫ x in (0 + s)..(b + s), f x

theorem moving_deriv {f : ℝ → ℂ} (hf : Continuous f) (b s : ℝ) :
    HasDerivAt (moving f b) (f (b + s) - f (0 + s)) s := by
  have hend (u : ℝ) :
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..(u + t), f x) (f (u + s)) s :=
    (hf.integral_hasStrictDerivAt 0 (u + s)).hasDerivAt.comp_const_add u s
  have hfun : moving f b =
      fun t => (∫ x in (0 : ℝ)..(b + t), f x) - ∫ x in (0 : ℝ)..(0 + t), f x := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable (μ := volume) 0 (b + t))
      (hf.intervalIntegrable (μ := volume) 0 (0 + t))).symm
  rw [hfun]
  exact (hend b).fun_sub (hend 0)

theorem Mode.derivative (h : Mode φ τ ρ F) (l : Law φ τ ρ) (q : Label)
    (hc : Continuous (fun t => F (φ t q))) (s : ℝ) :
    HasDerivAt (fun t => primitive φ τ ρ F (φ t q)) (F (φ s q)) s := by
  have he : (fun t => primitive φ τ ρ F (φ t q)) =
      fun t => moving (fun u => F (φ u q)) (τ q) t / (ρ q - 1) := by
    funext t
    simp only [primitive,l.period,l.mult,← l.flow,moving]
    rw [intervalIntegral.integral_comp_add_right (fun u => F (φ u q)) t]
  rw [he]
  have hd := (moving_deriv hc (τ q) s).mul_const ((ρ q - 1)⁻¹)
  have hf : F (φ (τ q + s) q) = ρ q * F (φ s q) := by
    rw [l.flow]
    simpa only [l.period,l.mult] using h (φ s q)
  simp only [hf,zero_add,← div_eq_mul_inv] at hd
  rwa [show (ρ q * F (φ s q) - F (φ s q)) / (ρ q - 1) = F (φ s q)
    by apply (div_eq_iff (l.nonres q)).mpr; poly_close] at hd

theorem Mode.second (h : Mode φ τ ρ F) (l : Law φ τ ρ) (q : Label)
    (hc : Continuous (fun t => F (φ t q))) (s : ℝ) :
    HasDerivAt (fun t => U φ τ ρ F (φ t q)) (primitive φ τ ρ F (φ s q)) s :=
  (h.primitive_mode l).derivative l q (continuous_iff_continuousAt.mpr
    fun t => (h.derivative l q hc t).continuousAt) s

structure Solution (φ : SpinFlow) (f : Label → ℝ) where
  u : Label → ℝ
  v : Label → ℝ
  du : ∀ q s, HasDerivAt (fun t => u (φ t q)) (v (φ s q)) s
  dv : ∀ q s, HasDerivAt (fun t => v (φ t q)) (f (φ s q)) s

def Mode.solve (h : Mode φ τ ρ F) (l : Law φ τ ρ)
    (hc : ∀ q, Continuous (fun t => F (φ t q))) :
    Solution φ (fun q => (F q).re) where
  u q := (U φ τ ρ F q).re
  v q := (primitive φ τ ρ F q).re
  du q s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.second l q (hc q) s)
  dv q s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.derivative l q (hc q) s)

end Twisted.Return7

namespace Twisted.Return7
open MeasureTheory Filter Topology Kernel9
variable {φ : SpinFlow} {f g : Label → ℝ}

/-- Combine inverses after inversion. Neither coefficient has to retain
    longitude weight. -/
def Solution.combine (A : Solution φ f) (B : Solution φ g)
    (a b : Label → ℝ) (ha : ∀ t q, a (φ t q) = a q) (hb : ∀ t q, b (φ t q) = b q) :
    Solution φ (fun q => a q * f q + b q * g q) where
  u q := a q * A.u q + b q * B.u q
  v q := a q * A.v q + b q * B.v q
  du q s := by
    simp only [ha,hb]
    exact ((A.du q s).const_mul (a q)).fun_add ((B.du q s).const_mul (b q))
  dv q s := by
    simp only [ha,hb]
    exact ((A.dv q s).const_mul (a q)).fun_add ((B.dv q s).const_mul (b q))

def Solution.pull (A : Solution φ f) (P : Label → Label)
    (hP : ∀ t q, P (φ t q) = φ t (P q)) : Solution φ (fun q => f (P q)) where
  u q := A.u (P q)
  v q := A.v (P q)
  du q s := by simp only [hP]; exact A.du (P q) s
  dv q s := by simp only [hP]; exact A.dv (P q) s

theorem Solution.along_twice (A : Solution φ f) (h : ∀ q, φ 0 q = q) :
    along φ (along φ A.u) = f := by
  have hA : along φ A.u = A.v := by
    funext q
    simpa only [h] using (A.du q 0).deriv
  rw [hA]
  funext q
  simpa only [h] using (A.dv q 0).deriv

def correction (A : Solution φ f) (B : Solution φ g) (t : ℝ) (q : Label) : ℝ :=
  -secondD bMinus t * A.u q - secondD bPlus t * B.u q

theorem correction_eq (A : Solution φ f) (B : Solution φ g)
    (h : ∀ q, φ 0 q = q) (t : ℝ) (q : Label) :
    along φ (along φ (correction A B t)) q =
      -secondD bMinus t * f q - secondD bPlus t * g q := by
  have he := congrFun ((A.combine B (fun _ => -secondD bMinus t)
    (fun _ => -secondD bPlus t) (fun _ _ => rfl) (fun _ _ => rfl)).along_twice h) q
  unfold correction
  simpa only [Solution.combine,neg_mul,← sub_eq_add_neg] using he

structure Entries (b : Cylinder) (k : Atlas.Tensor)
    (A : Solution b.φ f) (B : Solution b.φ g) : Prop where
  xx : ∀ t q, regular t → b.pull k b.X b.X t q = kXX f g t q
  tx : ∀ t q, regular t → b.pull k b.T b.X t q = 0
  tt : ∀ t q, regular t → b.pull k b.T b.T t q = correction A B t q

theorem Entries.kernel {b : Cylinder} {k : Atlas.Tensor}
    {A : Solution b.φ f} {B : Solution b.φ g} (h : Entries b k A B)
    (t : ℝ) (q : Label) (ht : regular t) : b.lin k t q = 0 := by
  have hx : (fun r => b.pull k b.X b.X r q) =ᶠ[𝓝 t] (fun r => kXX f g r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact h.xx r q hr
  have hmixed : (fun r => along b.φ (b.pull k b.T b.X r) q)
      =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have he : b.pull k b.T b.X r = fun _ => 0 :=
      funext (fun p => h.tx r p hr)
    rw [he]
    exact deriv_const _ _
  have he : b.pull k b.T b.T t = correction A B t :=
    funext (fun p => h.tt t p ht)
  unfold Cylinder.lin
  rw [hmixed.deriv_eq,deriv_const,hx.deriv.deriv_eq,he]
  change 0 - secondD (fun r => kXX f g r q) t / 2 -
    along b.φ (along b.φ (correction A B t)) q / 2 = 0
  rw [kXX_second,correction_eq A B b.start]
  poly_close

end Twisted.Return7

/-! Left spin weights of the explicit interpolant, on all of S³. -/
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
  fin_cases i <;> simp [L,left,Real.sin_add,Real.cos_add] <;> poly_close

theorem L_zero (q : Label) : L 0 q = q := by
  apply Subtype.ext
  simp [L,left]

theorem L_pi (q : Label) : L Real.pi q = Hopf.spin Real.pi q := by
  apply Subtype.ext
  simp [L,left,Hopf.spin,Hopf.rotate]

theorem L_spin (u v : ℝ) (q : Label) : L u (Hopf.spin v q) = Hopf.spin v (L u q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [L,left,Hopf.spin,Hopf.rotate] <;> poly_close

theorem L_spinI (u v : ℝ) (q : Label) : L u (spinI v q) = spinI v (L u q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [L,left,spinI,rotateI] <;> poly_close

private theorem twist_linear (a b : ℂ) (u : ℝ) :
    C (phase u) * (C a + C b * X).comp (C (phase (-2*u)) * X) =
    C (phase u * a) + C (phase (-u) * b) * X := by
  have h₁ : phase u * phase (-2*u) = phase (-u) := by
    rw [← phase_add]; congr 1; poly_close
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
    show (x 0:ℂ) - I*x 3 = x 0 + I*((-x 3 : ℝ) : ℂ) by push_cast; poly_close,prodI,prodI]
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
        from fun a b c d e => by poly_close,
      ← map_mul, ← map_mul, ← mul_comp, coeff_C_mul, twist, mul_assoc (C (v j)), coeff_C_mul]
  have hm : (ℓ:ℝ)+2*(((n-ℓ)/2:ℕ):ℝ) = n := by
    exact_mod_cast (show ℓ+2*((n-ℓ)/2) = n by omega)
  have hu : phase u ^ (n-j) * phase u ^ j * phase (-2*u) ^ ((n-ℓ)/2)
      = phase (ℓ*u) := by
    rw [← phase_mul, ← phase_mul, ← phase_mul, ← phase_add, ← phase_add, Nat.cast_sub hj']
    congr 1
    linear_combination -u * hm
  rw [← hu]
  poly_close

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
      poly_close
  exact hlist terms (fun _ ht => ht)

end Twisted.Return7

/-! Smooth cap cutoff and the ambient spin coordinate identities. -/
namespace Twisted.Glide
open Return7 Filter Topology
def z (x : Atlas.X) : ℝ := 2*(x 1*x 3 - x 0*x 2)
def y (x : Atlas.X) : ℝ := 2*(x 2*x 3 + x 0*x 1)
def m (x : Atlas.X) : ℝ := x 0^2 - x 1^2 - x 2^2 + x 3^2
def W (x : Atlas.X) : ℝ := y x ^ 2 + m x ^ 2

theorem unit (q : Label) : z q.val ^ 2 + W q.val = 1 := by
  have h := q.property
  simp only [Fin.sum_univ_succ] at h
  change q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))) = 1 at h
  calc
    _ = (q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))))^2 := by
      unfold W z y m
      poly_close
    _ = 1 := by rw [h,one_pow]

theorem smooth_m (n : ℕ) : ContDiff ℝ n m := by unfold m; fun_prop
theorem smooth_W (n : ℕ) : ContDiff ℝ n W := by unfold W y m; fun_prop

@[simp] theorem y_left (u : ℝ) (x : Atlas.X) : y (left u x) = y x := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*y x := by simp [y,left,leftGen,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

@[simp] theorem m_left (u : ℝ) (x : Atlas.X) : m (left u x) = m x := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*m x := by simp [m,left,leftGen,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

@[simp] theorem W_left (u : ℝ) (x : Atlas.X) : W (left u x) = W x := by simp [W]

@[simp] theorem m_spin (u : ℝ) (x : Atlas.X) : m (Hopf.rotate u x) = m x := by
  unfold m
  linarith only [Hopf.rotate_inner u x,Hopf.rotate_outer u x]

theorem y_spin (u : ℝ) (x : Atlas.X) :
    y (Hopf.rotate u x) = y x * Real.cos (2*u) - z x * Real.sin (2*u) := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  simp [y,z,Hopf.rotate]
  poly_close

theorem z_spin (u : ℝ) (x : Atlas.X) :
    z (Hopf.rotate u x) = z x * Real.cos (2*u) + y x * Real.sin (2*u) := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  simp [y,z,Hopf.rotate]
  poly_close

theorem dz (x : Atlas.X) (u : ℝ) : HasDerivAt (fun r => z (Hopf.rotate r x))
    (2*y (Hopf.rotate u x)) u := by
  simp_rw [z_spin,y_spin]
  have hd := (hasDerivAt_id' u).const_mul 2
  convert ((hd.cos.const_mul (z x)).add (hd.sin.const_mul (y x))) using 1
  poly_close

theorem dy (x : Atlas.X) (u : ℝ) : HasDerivAt (fun r => y (Hopf.rotate r x))
    (-2*z (Hopf.rotate u x)) u := by
  simp_rw [y_spin,z_spin]
  have hd := (hasDerivAt_id' u).const_mul 2
  convert ((hd.cos.const_mul (y x)).sub (hd.sin.const_mul (z x))) using 1
  poly_close
def cap (a w : ℝ) : ℝ := Real.smoothTransition (2*w/a-1)
def quotient (a w : ℝ) : ℝ := cap a w / w
variable {a : ℝ}
theorem cap_zero (ha : 0 < a) {w : ℝ} (hw : w ≤ a/2) : cap a w = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith)))
theorem cap_one (ha : 0 < a) {w : ℝ} (hw : a ≤ w) : cap a w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h : 2 ≤ 2*w/a := (le_div_iff₀ ha).mpr (by linarith)
    linarith)
theorem cap_lt (ha : 0 < a) {w : ℝ} (hw : w < a) : cap a w < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by
    have h : 2*w/a < 2 := (div_lt_iff₀ ha).mpr (by linarith)
    linarith)
theorem cap_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ n (cap a) := by
  have H : ContDiff ℝ n Real.smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := (n : ℕ∞)))
  exact H.comp (show ContDiff ℝ n (fun w : ℝ => 2*w/a-1) by fun_prop)

theorem quotient_smooth (ha : 0 < a) (n : ℕ) : ContDiff ℝ n (quotient a) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst w
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (half_pos ha)] with t ht
    simp [quotient,cap_zero ha (le_of_lt ht)]
  · exact (cap_smooth a n).contDiffAt.div contDiffAt_id hw
end Twisted.Glide

namespace Twisted.Glide
open Return7 Topology Filter
abbrev Params := ℝ × Atlas.X

def track (r : ℝ × Params) := W (Hopf.rotate r.1 r.2.2)
def clock (a : ℝ) : Clock Params where
  rate r := 1 + r.2.1^2 * cap a (track r)
  smooth n := by
    have h : ContDiff ℝ n track :=
      (smooth_W n).comp (f := fun r : ℝ × Params => Hopf.rotate r.1 r.2.2) ((Hopf.rotate_smooth n).comp (f := fun r : ℝ × Params => (r.1,r.2.2)) (by fun_prop))
    exact contDiff_const.add ((show ContDiff ℝ n (fun r : ℝ × Params => r.2.1 ^ 2) by fun_prop).mul ((cap_smooth a n).comp h))
  lower r := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

def drift (a : ℝ) (r : ℝ × Params) :=
  r.2.1^2 * m r.2.2 * quotient a (track r)

def bend (a : ℝ) := elapsed (drift a)
def tauExt (a p : ℝ) (x : Atlas.X) := (clock a).time Real.pi (p,x)
def deltaExt (a p : ℝ) (x : Atlas.X) := 2 * bend a Real.pi (p,x)
def τ (a p : ℝ) (q : Label) := tauExt a p q.val
def δ (a p : ℝ) (q : Label) := deltaExt a p q.val

def ambient (a t p : ℝ) (x : Atlas.X) : Atlas.X :=
  let u := (clock a).read t (p,x)
  left (bend a u (p,x)) (Hopf.rotate u x)

def glide (a p u : ℝ) (q : Label) := L (bend a u (p,q.val)) (Hopf.spin u q)
def flow (a p : ℝ) : SpinFlow := fun t q => glide a p ((clock a).read t (p,q.val)) q

theorem ambient_val (a t p : ℝ) (q : Label) :
    ambient a t p q.val = (flow a p t q).val := rfl
variable {a : ℝ}
theorem drift_smooth (ha : 0 < a) (n : ℕ) : ContDiff ℝ n (drift a) := by
  have h : ContDiff ℝ n track :=
    (smooth_W n).comp (f := fun r : ℝ × Params => Hopf.rotate r.1 r.2.2) ((Hopf.rotate_smooth n).comp (f := fun r : ℝ × Params => (r.1,r.2.2)) (by fun_prop))
  exact ((show ContDiff ℝ n (fun r : ℝ × Params => r.2.1 ^ 2) by fun_prop).mul ((smooth_m n).comp (f := fun r : ℝ × Params => r.2.2) (by fun_prop))).mul
    ((quotient_smooth ha n).comp h)

theorem tau_smooth (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x : Params => tauExt a x.1 x.2) :=
  (elapsed_smooth (clock a).smooth n).comp (f := fun r : Params => (Real.pi,r)) (by fun_prop)

theorem delta_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun x : Params => deltaExt a x.1 x.2) :=
  contDiff_const.mul ((elapsed_smooth (drift_smooth ha) n).comp (f := fun r : Params => (Real.pi,r)) (by fun_prop))

theorem flow_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Params => ambient a r.1 r.2.1 r.2.2) := by
  have hr := (clock a).read_smooth n
  have h := (left_smooth n).comp
    (((elapsed_smooth (drift_smooth ha) n).comp (hr.prodMk (show ContDiff ℝ n (fun r : ℝ × Params => r.2) by fun_prop))).prodMk
       ((Hopf.rotate_smooth n).comp (hr.prodMk (show ContDiff ℝ n (fun r : ℝ × Params => r.2.2) by fun_prop))))
  exact h
theorem continuous_flow (ha : 0 < a) :
    Continuous (fun r : ℝ × ℝ × Label => flow a r.2.1 r.1 r.2.2) := by
  have hc := (flow_smooth ha 0).continuous.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_subtype_val.comp continuous_snd.snd)) :
        Continuous fun r : ℝ × ℝ × Label => (r.1,r.2.1,r.2.2.val))
  exact hc.subtype_mk _

theorem fixed_continuous (ha : 0 < a) (p : ℝ) :
    Continuous (fun r : ℝ × Label => flow a p r.1 r.2) :=
  (continuous_flow ha).comp (f := fun r : ℝ × Label => (r.1,p,r.2)) (by fun_prop)

theorem fixed_smooth (ha : 0 < a) (p : ℝ) :
    ∃ Φ : ℝ × Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n Φ) ∧
      ∀ t (q : Label), Φ (t,q.val) = (flow a p t q).val :=
  ⟨fun r => ambient a r.1 p r.2, fun n => (flow_smooth ha n).comp (f := fun r : ℝ × Atlas.X => (r.1,p,r.2)) (by fun_prop),fun _ _ => rfl⟩

theorem start (a p : ℝ) (q : Label) : flow a p 0 q = q := by
  simp [flow,glide,bend,elapsed,L_zero,Hopf.spin_zero]

theorem conserved (a p t : ℝ) (q : Label) :
    roundClairaut (flow a p t q) = roundClairaut q := by
  change m (flow a p t q).val = m q.val
  simp [flow,glide,L,Hopf.spin]
theorem round_time (a u : ℝ) (x : Atlas.X) : (clock a).time u (0,x) = u := by
  simp [Clock.time,clock,elapsed]

theorem round_flow (a t : ℝ) (q : Label) : flow a 0 t q = Hopf.spin t q := by
  have h : (clock a).read t (0,q.val) = t := by
    simpa only [round_time] using (clock a).read_time t (0,q.val)
  simp [flow,h,glide,bend,elapsed,drift,L_zero]

theorem limit {I : Type} {l : Filter I} {p : I → ℝ} (ha : 0 < a) (hp : Tendsto p l (𝓝 0))
    (t : ℝ) (q : Label) : Tendsto (fun r : I × Label => flow a (p r.1) t r.2)
      (l ×ˢ 𝓝 q) (𝓝 (Hopf.spin t q)) := by
  rw [← round_flow a]
  exact ((continuous_flow ha).tendsto (t,0,q)).comp (f := fun r : I × Label => (t,p r.1,r.2))
    (tendsto_const_nhds.prodMk_nhds ((hp.comp tendsto_fst).prodMk_nhds tendsto_snd))
end Twisted.Glide

/-! Time and longitude increments are cocycles. After one round half-turn
the deck transformation belongs to the same axial circle. -/
namespace Twisted.Glide
open Return7

theorem elapsed_add {f : ℝ × Params → ℝ} (hf : Continuous f) (x y : Params)
    (s t : ℝ) (h : ∀ u, f (u+t,x) = f (u,y)) :
    elapsed f (s+t) x = elapsed f s y + elapsed f t x := by
  have hc : Continuous (fun u => f (u,x)) := hf.comp (Continuous.prodMk_left x)
  have hi := intervalIntegral.integral_comp_add_right (a:=0) (b:=s) (fun u => f (u,x)) t
  simp only [h,zero_add] at hi
  unfold elapsed
  rw [hi,add_comm (∫ _ in _.._, _),intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (s+t))]

theorem shifted (p r t v : ℝ) (q : Label) :
    track (r+t,p,q.val) = track (r,p,(L v (Hopf.spin t q)).val) := by
  change W (Hopf.spin (r+t) q).val = W (Hopf.spin r (L v (Hopf.spin t q))).val
  rw [Hopf.spin_add,← L_spin]
  exact (W_left _ _).symm

theorem time_add (a p s t v : ℝ) (q : Label) :
    (clock a).time (s+t) (p,q.val) =
      (clock a).time s (p,(L v (Hopf.spin t q)).val) + (clock a).time t (p,q.val) := by
  apply elapsed_add ((clock a).smooth 0).continuous
  intro u
  simp only [clock,shifted p u t v q]
variable {a : ℝ}

theorem bend_add (ha : 0 < a) (p s t v : ℝ) (q : Label) :
    bend a (s+t) (p,q.val) =
      bend a s (p,(L v (Hopf.spin t q)).val) + bend a t (p,q.val) := by
  apply elapsed_add (drift_smooth ha 0).continuous
  intro u
  simp only [drift,shifted p u t v q,L,Hopf.spin,m_left,m_spin]

theorem glide_add (ha : 0 < a) (p s t : ℝ) (q : Label) :
    glide a p (s+t) q = glide a p s (glide a p t q) := by
  unfold glide
  rw [bend_add ha p s t (bend a t (p,q.val)) q,L_add,Hopf.spin_add,L_spin _ s]

theorem at_time (a p u : ℝ) (q : Label) :
    flow a p ((clock a).time u (p,q.val)) q = glide a p u q := by
  simp only [flow,Clock.read_time]

theorem flow_add (ha : 0 < a) (p s t : ℝ) (q : Label) :
    flow a p (s+t) q = flow a p s (flow a p t q) := by
  let v := (clock a).read t (p,q.val)
  let u := (clock a).read s (p,(glide a p v q).val)
  have ht : (clock a).time (u+v) (p,q.val) = s+t := by
    rw [time_add a p u v (bend a v (p,q.val)) q]
    exact congrArg₂ (· + ·) ((clock a).time_read s (p,(glide a p v q).val))
      ((clock a).time_read t (p,q.val))
  rw [← ht,at_time,glide_add ha]
  rfl

theorem turn (a p : ℝ) (q : Label) :
    flow a p (τ a p q) q = L (Real.pi+δ a p q/2) q := by
  unfold τ tauExt δ deltaExt
  rw [at_time,glide,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    add_comm Real.pi,L_add,L_pi]

theorem period (a p t : ℝ) (q : Label) :
    τ a p (flow a p t q) = τ a p q := by
  let u := (clock a).read t (p,q.val)
  have h := time_add a p Real.pi u (bend a u (p,q.val)) q
  rw [add_comm Real.pi,time_add a p u Real.pi (-Real.pi) q,
    ← L_pi,← L_add,neg_add_cancel,L_zero] at h
  exact add_right_cancel (h.symm.trans (add_comm _ _))

theorem invariant (ha : 0 < a) (p t : ℝ) (q : Label) :
    δ a p (flow a p t q) = δ a p q := by
  let u := (clock a).read t (p,q.val)
  have h := bend_add ha p Real.pi u (bend a u (p,q.val)) q
  rw [add_comm Real.pi,bend_add ha p u Real.pi (-Real.pi) q,
    ← L_pi,← L_add,neg_add_cancel,L_zero] at h
  exact congrArg (fun v : ℝ => 2*v) (add_right_cancel (h.symm.trans (add_comm _ _)))

end Twisted.Glide

/-! Produce chart velocities for any smooth angular family and a nonsingular
spin flow. Differentiate the inverse on the two curves through the point. -/
namespace Twisted.Glide
open Hopf AngularCharts Atlas Filter Topology

variable {A : ℝ → Label ≃ Label}
private def guide (A : ℝ → Label ≃ Label) : Cylinder :=
  { Hopf.cylinder with
    chart := fun t q => chart (A t q)
    point := fun t q => point (Real.tan (t/2)) (A t q) }

private theorem charts (A : ℝ → Label ≃ Label) :
    AngularCharts (guide A) A := ⟨fun _ _ _ => .refl _ _⟩

def push (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :=
  fderiv ℝ (fixedMap A (chart (A t q))) (t,q.val)

def pull (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :=
  fderiv ℝ (inverseMap A (chart (A t q))) ((guide A).point t q)

theorem along_path (ha : SmoothForward A) (hi : SmoothInverse A)
    {τ : ℝ → ℝ} {σ : ℝ → Label} {s t : ℝ} {q : Label} {v : ℝ × X}
    (hs : HasDerivAt (fun u => (τ u, (σ u).val)) v s)
    (ht : regular t) (he : τ s = t) (hq : σ s = q) :
    HasDerivAt (fun u => parameter (chart (A t q)) (τ u,(A (τ u) (σ u)).val))
      (push A t q v) s ∧ pull A t q (push A t q v) = v := by
  subst t q
  let c := chart (A (τ s) (σ s))
  let b := guide A
  have ho : overlap (b.chart (τ s) (σ s)) c (b.point (τ s) (σ s)) := overlap_refl _ _
  have hw : w (b.point (τ s) (σ s)) ≠ 0 := (charts A).nonzero (q:=σ s) ht (.refl _ _)
  have hx : (τ s,(σ s).val) ∈ frameDomain b c := ⟨σ s,rfl,ht,ho⟩
  have hD := (((charts A).fixedMap_smooth ha hx).differentiableAt (by simp)).hasFDerivAt
  have hd := hD.comp_hasDerivAt (f := fun u => (τ u,(σ u).val)) s hs
  have hp : HasDerivAt (fun u => parameter c (τ u,(A (τ u) (σ u)).val))
      (push A (τ s) (σ s) v) s := by
    simpa only [Function.comp_def,fixedMap_eq] using hd
  refine ⟨hp,?_⟩
  obtain ⟨he,hn⟩ := (charts A).fixedMap_rep ht ho
  change fixedMap A c _ = chartChange c c (b.point (τ s) (σ s)) at he
  rw [chartChange_refl,id_eq] at he
  have hi' := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt
  have hi'' : HasFDerivAt (inverseMap A c) (pull A (τ s) (σ s))
      (fixedMap A c (τ s,(σ s).val)) := by rw [he]; exact hi'
  have hcomp := hi''.comp_hasDerivAt s hd
  have hv : ContinuousAt (fun u => (A (τ u) (σ u)).val) s := by
    simpa only [Function.comp_def,forwardExt_eq] using
      ((forwardExt_smooth ha ht (σ s)).continuousAt.comp
        (f := fun u => (τ u,(σ u).val)) hs.continuousAt)
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp hv).eventually_ne hn
  apply HasDerivAt.unique _ hs
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.fst.eventually (Ioo_mem_nhds ht.1 ht.2),h₁] with u hu hcu
  simp only [Function.comp_apply,fixedMap_eq]
  exact ((charts A).inverseMap_recover (q:=σ u) (c:=c) (t:=τ u) hu
    (parameter_rep (c:=c) (q:=A (τ u) (σ u)) hu hcu)).symm

theorem minor (u v x : X) (F : X →L[ℝ] ℝ × X)
    (hu : F u = (1,0)) (hv : F v = (0,x)) (hx : x ≠ 0) :
    ∃ i j, u i * v j ≠ u j * v i := by
  by_contra! h
  have hu' : u ≠ 0 := by
    intro he
    simp [he] at hu
    exact zero_ne_one (congrArg Prod.fst hu : (0:ℝ) = 1)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
  have he : (u i) • v = (v i) • u := by
    funext j
    exact (h i j).trans (mul_comm _ _)
  have hh := congrArg F he
  rw [map_smul,map_smul,hu,hv] at hh
  have h₂ : u i • x = 0 := by simpa using congrArg Prod.snd hh
  exact hx ((smul_eq_zero.mp h₂).resolve_left hi)

end Twisted.Glide

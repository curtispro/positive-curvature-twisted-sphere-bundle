import Twisted.FixedReference

set_option autoImplicit false

/-!
# An integer certificate for the actual 128 radial integrals

For the j-th cell write x = (j u + (j+1) v)/128, u+v=1, u,v ≥ 0.
Evaluate the homogeneous numerator and denominator of the Horner recurrence
in this pair of variables. Nonnegative coefficients certify pointwise lower
bounds including both endpoints. The kernel computes the signs on integers.
No quadrature rule and no values of the cell integrals enter the proof.
-/

noncomputable section

namespace Twisted.Radial
namespace CellProof
open MeasureTheory

/-- List (c₀, …, cₙ) represents ∑ cᵢ u^(n-i) v^i. -/
def value : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | z :: zs, u, v => (z : ℝ) * u ^ zs.length + v * value zs u v

/-- Multiplication by a u + b v with an extra term in the first slot. -/
def step (a b : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, z :: zs => (c + a*z) :: step a b (b*z) zs

def combine (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (a*x + b*y) :: combine a b xs ys
  | _, _ => []

/-- The first list represents the common denominator, the second
the polynomial after multiplication by that denominator. -/
def transform (d j : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([1], [0])
  | a :: l =>
    let p := transform d j l
    let w := step d d 0 p.1
    (w, combine a 1 w (step j (j+1) 0 p.2))

def test (d j : ℤ) (l : List ℤ) : Bool :=
  (transform d j l).2.all (fun z => decide (0 ≤ z))

theorem step_length (a b c : ℤ) (l : List ℤ) :
    (step a b c l).length = l.length + 1 := by
  induction l generalizing c with
  | nil => rfl
  | cons z zs ih => simp only [step, List.length_cons, ih]

theorem step_value (a b c : ℤ) (l : List ℤ) (u v : ℝ) :
    value (step a b c l) u v =
      (c : ℝ) * u ^ l.length + ((a : ℝ)*u + (b : ℝ)*v) * value l u v := by
  induction l generalizing c with
  | nil => simp [step, value]
  | cons z zs ih =>
    simp only [step, value, step_length, List.length_cons, ih, pow_succ]
    push_cast
    poly_close

theorem combine_value (a b : ℤ) (p q : List ℤ) (u v : ℝ)
    (he : p.length = q.length) :
    (combine a b p q).length = p.length ∧
    value (combine a b p q) u v = (a : ℝ)*value p u v + (b : ℝ)*value q u v := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [combine, value]
    | cons y ys => simp at he
  | cons x xs ih =>
    cases q with
    | nil => simp at he
    | cons y ys =>
      have h : xs.length = ys.length := Nat.succ.inj he
      obtain ⟨hl, hv⟩ := ih ys h
      constructor
      · simp only [combine, List.length_cons, hl]
      · simp only [combine, value, hl, hv, h]
        push_cast
        poly_close

theorem horner_cons (a : ℤ) (l : List ℤ) (x : ℝ) :
    horner (a :: l) x = (a : ℝ) + x * horner l x := by
  simp only [horner, List.foldr_cons]

theorem combine_horner (a b : ℤ) (p q : List ℤ) (x : ℝ)
    (he : p.length = q.length) :
    horner (combine a b p q) x = (a : ℝ)*horner p x + (b : ℝ)*horner q x := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [combine, horner]
    | cons z zs => simp at he
  | cons y ys ih =>
    cases q with
    | nil => simp at he
    | cons z zs =>
      have h : ys.length = zs.length := Nat.succ.inj he
      simp only [combine, horner_cons, ih zs h]
      push_cast
      poly_close

theorem transform_spec (d j : ℤ) (l : List ℤ) (u v x : ℝ)
    (hd : 0 < (d : ℝ)) (hs : u + v = 1)
    (hx : (j : ℝ)*u + ((j+1 : ℤ) : ℝ)*v = (d : ℝ)*x) :
    (transform d j l).1.length = (transform d j l).2.length ∧
    0 < value (transform d j l).1 u v ∧
    value (transform d j l).2 u v =
      value (transform d j l).1 u v * horner l x := by
  induction l with
  | nil => simp [transform, value, horner]
  | cons a l ih =>
    obtain ⟨hlen, hp, hval⟩ := ih
    let w := step d d 0 (transform d j l).1
    let z := step j (j+1) 0 (transform d j l).2
    have hwz : w.length = z.length := by
      simp only [w, z, step_length, hlen]
    obtain ⟨hc, hv⟩ := combine_value a 1 w z u v hwz
    have hw : value w u v = (d : ℝ)*value (transform d j l).1 u v := by
      unfold w
      rw [step_value, ← mul_add, hs]
      simp
    have hz : value z u v = ((d : ℝ)*x) *
        (value (transform d j l).1 u v * horner l x) := by
      unfold z
      rw [step_value, hx, hval]
      simp
    change w.length = (combine a 1 w z).length ∧ 0 < value w u v ∧
      value (combine a 1 w z) u v = value w u v * horner (a :: l) x
    have hwpos : 0 < value w u v := by
      rw [hw]
      exact mul_pos hd hp
    refine ⟨hc.symm, hwpos, ?_⟩
    rw [hv, hw, hz, horner_cons]
    push_cast
    poly_close

theorem value_nonneg (l : List ℤ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ value l u v := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have ha : 0 ≤ (a : ℝ) := by exact_mod_cast h a (by simp)
    rw [value]
    exact add_nonneg (mul_nonneg ha (pow_nonneg hu _))
      (mul_nonneg hv (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

theorem horner_nonneg (d j : ℤ) (l : List ℤ) (hd : 0 < (d : ℝ))
    (ht : test d j l = true) (x : ℝ)
    (h₀ : (j : ℝ) / d ≤ x) (h₁ : x ≤ ((j : ℝ) + 1) / d) :
    0 ≤ horner l x := by
  let v : ℝ := (d : ℝ)*x - j
  let u : ℝ := 1 - v
  have hv : 0 ≤ v := by
    unfold v
    linarith only [(div_le_iff₀ hd).mp h₀]
  have hu : 0 ≤ u := by
    unfold u v
    linarith only [(le_div_iff₀ hd).mp h₁]
  have hs : u + v = 1 := sub_add_cancel _ _
  have hx : (j : ℝ)*u + ((j+1 : ℤ) : ℝ)*v = (d : ℝ)*x := by
    unfold u v
    push_cast
    poly_close
  obtain ⟨_, hp, he⟩ := transform_spec d j l u v x hd hs hx
  have hn : 0 ≤ value (transform d j l).2 u v := by
    apply value_nonneg _ u v hu hv
    unfold test at ht
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp ht a ha)
  rw [he] at hn
  by_contra! hn'
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hp hn')

def smallerDen : List ℤ := 12799 :: denCoeffs.tail

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem den_test : test 1 0 smallerDen = true := by decide +kernel

theorem den_pos (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 < horner denCoeffs x := by
  have h := horner_nonneg 1 0 smallerDen (by norm_num) den_test x
    (by simpa using h₀) (by simpa using h₁)
  have he : horner denCoeffs x = 1 + horner smallerDen x := by
    change ((12800 : ℤ) : ℝ) + x * horner denCoeffs.tail x =
      1 + (((12799 : ℤ) : ℝ) + x * horner denCoeffs.tail x)
    push_cast
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg one_pos h

theorem zero_tail (n : ℕ) (x : ℝ) : horner (List.replicate n 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, horner_cons, ih, Int.cast_zero, mul_zero, add_zero]

def paddedDen : List ℤ := denCoeffs ++ List.replicate 20 0

theorem horner_padded (x : ℝ) : horner paddedDen x = horner denCoeffs x := by
  have h := zero_tail 20 x
  unfold horner at h
  unfold paddedDen horner
  rw [List.foldr_append, h]

def residual (k : ℤ) : List ℤ := combine 10000 (-k) numCoeffs paddedDen

theorem residual_value (k : ℤ) (x : ℝ) :
    horner (residual k) x =
      10000 * horner numCoeffs x - (k : ℝ) * horner denCoeffs x := by
  have hh : numCoeffs.length = paddedDen.length := by decide +kernel
  unfold residual
  rw [combine_horner 10000 (-k) numCoeffs paddedDen x hh, horner_padded]
  push_cast
  ring

theorem horner_cont (l : List ℤ) : Continuous (horner l) := by
  induction l with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons a l ih =>
    have he : horner (a :: l) = fun x => (a : ℝ) + x * horner l x :=
      funext (horner_cons a l)
    rw [he]
    exact continuous_const.add (continuous_id.mul ih)

theorem cell_bound (j : ℕ) (k : ℤ) (hj : j < 128)
    (ht : test 128 (j : ℤ) (residual k) = true) :
    CellBound k (referenceCell j) := by
  let a : ℝ := (j : ℝ) / 128
  let b : ℝ := ((j : ℝ) + 1) / 128
  have hab : a ≤ b := by unfold a b; linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : b ≤ 1 := by
    have hj' : (j : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hj
    unfold b
    linarith
  have hd : ∀ x ∈ Set.Icc a b, 0 < horner denCoeffs x := by
    intro x hx
    exact den_pos x (ha.trans hx.1) (hx.2.trans hb)
  have hcont : ContinuousOn referenceDensity (Set.Icc a b) :=
    (horner_cont numCoeffs).continuousOn.div₀ (horner_cont denCoeffs).continuousOn
      (fun x hx => (hd x hx).ne')
  have hint : IntervalIntegrable referenceDensity volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hcont
  have hconst : IntervalIntegrable (fun _ : ℝ => (k : ℝ) / 10000) volume a b :=
    continuous_const.intervalIntegrable _ _
  unfold CellBound referenceCell
  calc
    (k : ℝ) / 1280000 = ∫ _ in a..b, (k : ℝ) / 10000 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold a b
      poly_close
    _ ≤ ∫ x in a..b, referenceDensity x := by
      apply intervalIntegral.integral_mono_on hab hconst hint
      intro x hx
      have hn := horner_nonneg 128 (j : ℤ) (residual k) (by norm_num) ht x
        (by simpa only [Int.cast_natCast, Int.cast_ofNat, a] using hx.1)
        (by simpa only [Int.cast_natCast, Int.cast_ofNat, b] using hx.2)
      rw [residual_value] at hn
      unfold referenceDensity
      apply (le_div_iff₀ (hd x hx)).2
      linarith only [hn]

/- One computation per cell. Each sign test concerns only integer
coefficients. No theorem about real-valued functions is decided externally. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cell_tests (j : Fin 128) :
    test 128 (j.val : ℤ)
      (residual (roundedBounds.get ⟨j.val, by rw [rounded_length]; exact j.isLt⟩)) = true := by
  fin_cases j <;> decide +kernel

end CellProof

theorem integralBounds : IntegralBounds := by
  unfold IntegralBounds referenceCells
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_of_length_eq_of_get
  · rw [rounded_length, List.length_range]
  intro i hi hj
  have hn : i < 128 := by simpa only [List.length_range] using hj
  have hr : (List.range 128).get ⟨i, hj⟩ = i := List.getElem_range hj
  rw [hr]
  exact CellProof.cell_bound i _ hn (CellProof.cell_tests ⟨i, hn⟩)

theorem certified_reference_gain : (111 : ℝ) / 100 < referenceJ :=
  reference_gain integralBounds

end Twisted.Radial
end

/-!
# A direct lower bound for the real integral in Section 6

The statement uses one interval integral, with no cell decomposition
or additional numerical assumptions in its hypotheses.
-/

noncomputable section
namespace Twisted.Radial

/-- The cell sum equals the unpartitioned integral of the rational function.
This uses continuity on the full closed interval, including the endpoints. -/
theorem referenceJ_integral :
    referenceJ = 72 / 5 + ∫ x in (0 : ℝ)..1, referenceDensity x := by
  have cont : ContinuousOn referenceDensity (Set.Icc (0 : ℝ) 1) :=
    (CellProof.horner_cont numCoeffs).continuousOn.div₀
      (CellProof.horner_cont denCoeffs).continuousOn
      (fun x hx => (CellProof.den_pos x hx.1 hx.2).ne')
  have split (n : ℕ) (hn : n ≤ 128) :
      ((List.range n).map referenceCell).sum =
        ∫ x in (0 : ℝ)..((n : ℝ) / 128), referenceDensity x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu : ((n : ℝ) + 1) / 128 ≤ 1 := by
        have hc : (n : ℝ) + 1 ≤ 128 := by exact_mod_cast hn
        linarith
      have h₀ : 0 ≤ (n : ℝ) / 128 := by positivity
      have h₁ : (n : ℝ) / 128 ≤ ((n : ℝ) + 1) / 128 := by linarith
      rw [List.range_succ, List.map_append, List.sum_append,
        ih (Nat.le_of_succ_le hn), List.map_singleton, List.sum_singleton,
        referenceCell, Nat.cast_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((cont.mono (Set.Icc_subset_Icc le_rfl (h₁.trans hu))).intervalIntegrable_of_Icc h₀)
        ((cont.mono (Set.Icc_subset_Icc h₀ hu)).intervalIntegrable_of_Icc h₁)
  unfold referenceJ referenceCells
  rw [split 128 le_rfl]
  norm_num

end Twisted.Radial
end

/-!
# The inverse block and the certified rational function in Section 6

The functions a and b are the squared orbit coefficients in the rational
coordinate x. The operation dot denotes differentiation with rate
(x² + (1-x)²)/2. Theorem orbit_identity derives the integer density from
a, b and the radial profile by differentiation and inversion of the
two-dimensional block. The final integral ignores the two singular
endpoints. The identification with chart curvature is separate.
-/

noncomputable section
namespace Twisted.Radial.Scaled

def s (x : ℝ) := x^2 + (1-x)^2
def F (x : ℝ) := 4*(1-x)^2 + x^2
def G (x : ℝ) := 4*x^2 + (1-x)^2
def P (x : ℝ) := s x ^ 2 + 2*x^2*(1-x)^2
def U (x : ℝ) := x^2*F x
def V (x : ℝ) := (1-x)^2*G x
def H (x : ℝ) :=
  let y := 1-x
  4*y^12 + 146*x^2*y^10 + 958*x^4*y^8 + 2258*x^6*y^6 + 2266*x^8*y^4 + 1232*x^10*y^2 + 336*x^12
def R (x : ℝ) :=
  let y := 1-x
  148*y^10 + 366*x^2*y^8 + 352*x^4*y^6 + 180*x^6*y^4 + 52*x^8*y^2 + 6*x^10
/-- Five times the original radial profile. -/
def W (x : ℝ) := 5*profile x
def p (x : ℝ) := (1-x)^3*s x*(x^2+2*(1-x)^2)
def q (x : ℝ) := -x^3*s x*(2*x^2+(1-x)^2)
def r (x : ℝ) := (-72)*x - 27*x^2 - 114*x^3 + 9637*x^4 - 47324*x^5 + 110180*x^6 -
  148200*x^7 + 118410*x^8 - 52380*x^9 + 9900*x^10
def u (x : ℝ) := (-72) + 90*x - 378*x^2 + 39124*x^3 - 314400*x^4 + 1211416*x^5 -
  2832800*x^6 + 4344240*x^7 - 4440780*x^8 + 2936400*x^9 - 1140840*x^10 + 198000*x^11
def e (x : ℝ) := u x*x*F x*P x - 2*p x*r x
def l (x : ℝ) :=
  let y := 1-x
  (-r y)*y*G x*F x*P x + 4*(F x-y^2)*r x*y*G x*P x-4*q x*F x*(W y+2*W x)
def c (x : ℝ) := -p x*(3*U x+P x-V x)*(1-x)*G x+2*q x*(U x-P x)*x*F x
def numerator (x : ℝ) :=
  let y := 1-x
  4*(r x)^2*(P x)^2*x^2*y^8*F x*s x*H x - 4*(e x)^2*(4*y^2+5*x^2)*y^6*(G x)^2*(P x)^2 -
    R x*(l x)^2*x^4*y^2+4*c x*e x*l x*P x
def denominator (x : ℝ) := 200*(F x)^2*P x*(s x)^2*H x

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem denominator_identity (x : ℝ) : denominator x = horner denCoeffs x := by
  simp only [denominator, F, P, s, H, horner, denCoeffs, List.foldr_cons, List.foldr_nil]
  push_cast
  poly_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem numerator_identity (x : ℝ) :
    numerator x = x^4 * (1-x)^8 * horner numCoeffs x := by
  simp only [numerator, R, e, c, l, U, V, W, profile, p, q, r, u, F, G, P, s, H, horner,
    numCoeffs, List.foldr_cons, List.foldr_nil]
  push_cast
  poly_close

set_option maxHeartbeats 0 in
/-- The two polynomial derivative identities. With dx/dt=s/2, these
are ten times the first and twenty times the second radial derivative. -/
theorem r_identity (x : ℝ) : r x = s x * deriv W x := by
  have hw : W = fun x : ℝ =>
      (-36)*x^2 - 57*x^3 - 78*x^4 + 1871*x^5 - 4665*x^6 + 5070*x^7 - 2655*x^8 + 550*x^9 := by
    funext t
    unfold W profile
    poly_close
  rw [hw]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field, deriv_pow_field]
  norm_num [r, s]
  poly_close

set_option maxHeartbeats 0 in
theorem u_identity (x : ℝ) : u x = s x * deriv r x := by
  have he : deriv (HMul.hMul (-72:ℝ)) x = -72 := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-72 : ℝ)).deriv
  unfold r
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field, deriv_pow_field, he]
  norm_num [u, s]
  poly_close

/-- The additional factor x⁴(1-x)⁸ cancels in the interior. -/
def density (x : ℝ) := numerator x / (x^4 * (1-x)^8 * denominator x)

theorem density_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    density x = referenceDensity x := by
  have hp : 0 < x^4 * (1-x)^8 := by
    have : 0 < x := hx.1
    have : 0 < 1-x := sub_pos.mpr hx.2
    positivity
  unfold density referenceDensity
  rw [numerator_identity, denominator_identity, mul_div_mul_left _ _ hp.ne']

open MeasureTheory

/-- The squared coefficients of the orbit metric in the x variable. -/
def a (x : ℝ) := U x / P x
def b (x : ℝ) := V x / P x

/-- Scaled entries of the inverse block. Here c/(x F y G P²) denotes
f₁ f₂ times the off-diagonal, E = f₁ P' and L = f₂ L of Section 6. -/
def A₁ (x : ℝ) := 4*(1-x)^2*(4*(1-x)^2+5*x^2) / (F x * G x)
def R₁ (x : ℝ) := R x * (1-x)^2 / (4*(F x)^2*(P x)^2)
def C (x : ℝ) := c x / (x*F x*(1-x)*G x*(P x)^2)
def Δ (x : ℝ) := s x*(1-x)^4*H x / ((F x)^2*(G x)^3*(P x)^2)
def E (x : ℝ) := e x / (20*x*F x*P x)
def L (x : ℝ) := l x / (10*(1-x)*G x*F x*P x)

def blockDensity (x : ℝ) :=
  let loss := (A₁ x*(E x)^2/a x + R₁ x*(L x)^2/b x -
      2*C x*E x*L x/(a x*b x)) / Δ x
  ((r x/10)^2/a x - loss) * 2/s x

theorem pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < s x ∧ 0 < F x ∧ 0 < G x ∧ 0 < P x ∧ 0 < H x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  dsimp [F,G,P,s,H]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity

set_option maxHeartbeats 0 in
theorem blockDensity_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    blockDensity x = density x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [blockDensity, A₁, R₁, E, L, C, Δ, a, b, U, V, density, numerator, denominator]
  field_simp
  poly_close

set_option maxHeartbeats 0 in
theorem determinant_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Δ x = A₁ x * R₁ x - (C x)^2 / (a x * b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [A₁, R₁, C, Δ, a, b, U, V]
  field_simp
  dsimp [c, p, q, U, V, R, H, P, F, G, s]
  poly_close

theorem determinant_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < A₁ x * R₁ x - (C x)^2 / (a x * b x) := by
  rw [← determinant_identity x hx]
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  unfold Δ
  positivity

def p₁ (x : ℝ) := p x / (x*F x*P x)
def p₂ (x : ℝ) := q x / ((1-x)*G x*P x)

theorem c_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    C x = -(3*a x+1-b x)*p₁ x + 2*(a x-1)*p₂ x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [C, c, p₁, p₂, a, b]
  field_simp

theorem e_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    E x = u x / 20 - p₁ x * (r x / 10) := by
  have h₀ : 0 < x := hx.1
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [E, e, p₁]
  field_simp
  poly_close

theorem l_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    L x = -r (1-x)/10 + (4-4*(1-x)^2/F x)*(r x/10) -
      2*p₂ x*(profile (1-x)+2*profile x) := by
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [L, l, p₂, W]
  field_simp
  poly_close

/-- Time differentiation in the radial coordinate x. -/
def dot (f : ℝ → ℝ) (x : ℝ) := s x / 2 * deriv f x

theorem first_profile (x : ℝ) : dot profile x = r x / 10 := by
  rw [r_identity]
  unfold dot W
  rw [deriv_const_mul_field]
  ring

theorem second_profile (x : ℝ) : dot (dot profile) x = u x / 20 := by
  rw [show dot profile = fun t => r t / 10 from funext first_profile, u_identity]
  unfold dot
  rw [deriv_div_const]
  ring

private theorem one_sub_deriv (x : ℝ) : deriv (HSub.hSub (1:ℝ)) x = -1 :=
  ((hasDerivAt_id' x).const_sub (1:ℝ)).deriv

set_option maxHeartbeats 0 in
theorem p₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    p₁ x = dot a x / (2*a x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold p₁ p dot a U P F s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  poly_close

set_option maxHeartbeats 0 in
theorem p₂_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    p₂ x = dot b x / (2*b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold p₂ q dot b V P G s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  poly_close

set_option maxHeartbeats 0 in
theorem R₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    R₁ x = -dot p₁ x - p₁ x ^ 2 := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold R₁ dot p₁ p P F s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  dsimp [R]
  poly_close

set_option maxHeartbeats 0 in
theorem A₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    A₁ x = (2*a x*(b x+1-a x) - (a x+1-b x)*(a x+b x-1))/(a x*b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [A₁, a, b, U, V]
  field_simp
  dsimp [G,F,P,s]
  poly_close

theorem lambda_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    4*(1-x)^2/F x = (a x+b x-1)/a x := by
  have h₀ : 0 < x := hx.1
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [a, b, U, V]
  field_simp
  dsimp [G,F,P,s]
  poly_close

/-- Section 6 in terms of the squared orbit coefficients, the radial
profile and the differentiation operator in the x coordinate. The
nonzero determinant is proved above. No polynomial coefficients from
the interval certificate enter this definition. -/
def orbitDensity (x : ℝ) :=
  let first := fun z : ℝ => dot a z / (2*a z)
  let second := dot b x / (2*b x)
  let radial := -dot first x - first x ^ 2
  let angular := (2*a x*(b x+1-a x) - (a x+1-b x)*(a x+b x-1))/(a x*b x)
  let off := -(3*a x+1-b x)*first x + 2*(a x-1)*second
  let slope := dot (dot profile) x - first x * dot profile x
  let mixed := -dot profile (1-x) + (4-(a x+b x-1)/a x)*dot profile x -
      2*second*(profile (1-x)+2*profile x)
  let det := angular*radial - off^2/(a x*b x)
  let loss := (angular*slope^2/a x + radial*mixed^2/b x -
      2*off*slope*mixed/(a x*b x)) / det
  ((dot profile x)^2/a x - loss) * 2/s x

open Filter
open scoped Topology

set_option maxHeartbeats 0 in
theorem orbit_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    orbitDensity x = referenceDensity x := by
  have he : p₁ =ᶠ[𝓝 x] (fun z : ℝ => dot a z / (2*a z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using p₁_identity t ht
  have hd : dot p₁ x = dot (fun z : ℝ => dot a z / (2*a z)) x := by
    exact congrArg (fun y => s x/2*y) he.deriv_eq
  rw [← density_identity x hx, ← blockDensity_identity x hx]
  dsimp only [orbitDensity, blockDensity]
  rw [determinant_identity x hx, A₁_identity x hx, R₁_identity x hx,
    c_identity x hx, e_identity x hx, l_identity x hx, lambda_identity x hx,
    hd, p₁_identity x hx, p₂_identity x hx, second_profile, first_profile x,
    first_profile (1-x), neg_div]

end Twisted.Radial.Scaled
end

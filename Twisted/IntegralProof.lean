import Twisted.FixedReference

/-!
# An integer certificate for the actual 128 radial integrals

For the j-th cell write x = (j u + (j+1) v)/128, u+v=1, u,v ≥ 0.
Evaluate the homogeneous numerator and denominator of the Horner recurrence
in this pair of variables. Nonnegative coefficients certify pointwise lower
bounds including both endpoints. The kernel computes the signs on integers.
No quadrature rule and no values of the cell integrals enter the proof.
-/

noncomputable section
set_option autoImplicit false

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
    ring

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
        ring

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
      ring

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
    ring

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
    ring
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
      ring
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

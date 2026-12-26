import Twisted.Band
import Twisted.FixedReference
import Twisted.Gram
import Twisted.Interpolation

noncomputable section
set_option autoImplicit false

/-!
# Closing the two averaged inequalities

The calculations below pass from the quantitative inputs to a single time for
both ends using the finite blocks of Draft III, Section 12.
-/

namespace Twisted
open MeasureTheory

/-- The two reference moments at one meridian or equator orbit, before
the change of background. The radial integrals and the three levels are fixed in FixedReference. -/
structure Reference where
  D₀ : Label → ℝ
  Dπ : Label → ℝ
  error : Side → Label → ℝ
  value : Side → Label → ℝ

def Matched (r : Reference) : Prop :=
  ∀ q, special q → (1 : ℝ) / 2 < r.value .minus q ∧ (1 : ℝ) / 2 < r.value .plus q

/-- An orbit-average formula from the angular construction, for a single label.
Δ denotes the already normalized change of the tangential endpoint values. -/
structure Angular where
  frame : Band.Frame
  x : ℝ
  y : ℝ
  ε : ℝ
  Δ : ℝ
  rightG : ℝ
  unit : x ^ 2 + y ^ 2 ≤ 1
  eps_pos : 0 < ε
  eps_small : ε ≤ 1 / 2

namespace Angular

def size (a : Angular) : ℝ := a.x ^ 2 + a.y ^ 2

def value (a : Angular) : Side → ℝ
  | .minus => (Band.leftValue a.frame a.x a.y a.ε - a.Δ) / 2
  | .plus => (a.rightG + a.Δ) / 2

def PolynomialControl (a : Angular) (gain err : ℝ) : Prop :=
  gain ≤ Band.margin a.frame a.ε / 2 ∧
  |a.Δ - Band.transfer a.frame a.x a.y a.ε| ≤ err ∧
  |a.rightG - Band.rightValue a.frame a.x a.y a.ε| ≤ err

/-- For the manuscript choice take d equal to the share of the first
longitude mean wherever their sum is nonzero. Only the bounds on this
share and the realized shift enter the numerical implication. -/
def MeanControl (a : Angular) (gain err : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ gain ≤ d * Band.margin a.frame a.ε ∧
    gain ≤ (1-d) * Band.margin a.frame a.ε ∧
    |a.Δ - Band.meanTransfer (Band.leftValue a.frame a.x a.y a.ε)
      (Band.rightValue a.frame a.x a.y a.ε) d| ≤ err ∧
    |a.rightG - Band.rightValue a.frame a.x a.y a.ε| ≤ err

def Controlled (a : Angular) (gain err : ℝ) : Prop :=
  a.MeanControl gain err ∨ a.PolynomialControl gain err

theorem estimate (a : Angular) (gain err : ℝ) (h : a.Controlled gain err) (i : Side) :
    gain * a.size - err ≤ a.value i := by
  rcases h with h | h
  · obtain ⟨d, hd, hd', hl, hr, hΔ, hG⟩ := h
    have hm := Band.original_glued a.frame a.unit a.eps_pos a.eps_small hd hd' hl hr hΔ hG
    cases i with
    | minus => exact hm.1
    | plus => exact hm.2
  have hp : 0 ≤ a.size := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := Band.glued_moments a.frame a.unit a.eps_pos a.eps_small h.2.1 h.2.2
  have hc : gain * a.size - err ≤ Band.margin a.frame a.ε / 2 * a.size - err :=
    sub_le_sub (mul_le_mul_of_nonneg_right h.1 hp) (le_refl err)
  cases i with
  | minus => exact hc.trans he.1
  | plus => exact hc.trans he.2

end Angular

structure Budget (d : Data) where
  gap : ℝ
  low : ℝ
  bound : ℝ
  gain : ℝ
  err : ℝ
  gap_pos : 0 < gap
  gain_pos : 0 < gain
  err_nonneg : 0 ≤ err
  scale_pos : 0 < d.scale
  initial : 2 * gap ≤ low
  dominates : bound + 2 * gap ≤ d.scale * gain
  smallError : d.scale * err ≤ gap

/-- Use n consecutive intervals of length 2π, centered jointly at zero. -/
def blockTime (n : ℕ) : ℝ := Real.pi * (n : ℝ)

def blockMean (d : Data) (n : ℕ) (i : Side) (F : FieldOnCylinder) (q : Label) : ℝ :=
  timeMean d.b.φ (blockTime n) (moment i F) q

/-- Analytic obligations in (5)–(7). The end bound for a whole number
of blocks follows mathematically by applying (6) at the start of each
block. Uniform approximation is needed only for the band term.
The gluing error is separate from the averaging error. -/
structure MomentFacts (d : Data) (r : Reference) (b : Budget d)
    (a : Label → Angular) : Prop where
  persistence : Matched r → ∀ n : ℕ, 0 < n → ∀ i q, ¬ d.middle q →
    b.low ≤ blockMean d n i d.Q q
  bounded : ∀ n : ℕ, 0 < n → ∀ i q, -b.bound ≤ blockMean d n i d.Q q
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  uniformBand : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
    |d.scale * blockMean d n i d.band q - d.scale * (a q).value i| ≤ ε
  combine : ∀ n : ℕ, 0 < n → ∀ i q, blockMean d n i d.Q₁ q =
    blockMean d n i d.Q q + d.scale * blockMean d n i d.band q
  cutoffCost : ∀ n : ℕ, 0 < n → ∀ i q,
    blockMean d n i d.Q₁ q - b.gap / 4 ≤ d.avg (blockTime n) i q

/-!
# Passing from one interval to the finite averages in Section 12

Condition (6) is imposed on the initial interval [0, 2π] for each label
at an end level. The flow law translates each piece of the centered interval
to that interval, and conservation keeps the translated labels at end levels.
The estimate concerns the integral over a full number of pieces. It requires
neither a closed orbit nor convergence of the time averages of Q.
-/

theorem blockTime_pos {n : ℕ} (hn : 0 < n) : 0 < blockTime n :=
  mul_pos Real.pi_pos (by exact_mod_cast hn)

theorem Cylinder.continuous_orbit_value (b : Cylinder) {v : Label → ℝ}
    (hv : Continuous v) (q : Label) : Continuous (fun t : ℝ => v (b.φ t q)) := by
  have hp : Continuous (fun t : ℝ => (t, q)) := continuous_id.prodMk continuous_const
  exact hv.comp (b.continuousFlow.comp hp)

/-- The condition on the starting label in (6). -/
def atEnd (d : Data) (q : Label) : Prop :=
  |d.b.clairaut q| ≤ d.δ ∨ 1 - d.δ ≤ |d.b.clairaut q|

theorem atEnd_of_not_middle {d : Data} {q : Label} (hq : ¬ d.middle q) : atEnd d q := by
  rcases le_total |d.b.clairaut q| d.δ with hl | hl
  · exact Or.inl hl
  rcases le_total |d.b.clairaut q| (1 - d.δ) with hr | hr
  · exact False.elim (hq ⟨hl, hr⟩)
  · exact Or.inr hr

/-- The first estimate in (6) for a single observable. -/
def endWindow (d : Data) (v : Label → ℝ) (c : ℝ) : Prop :=
  ∀ q, atEnd d q →
    c ≤ (∫ t in (0 : ℝ)..(2 * Real.pi), v (d.b.φ t q)) / (2 * Real.pi)

theorem centered_of_endWindow {d : Data} {v : Label → ℝ} {c : ℝ}
    (hv : Continuous v) (hw : endWindow d v c)
    {n : ℕ} (hn : 0 < n) {q : Label} (hq : atEnd d q) :
    c ≤ timeMean d.b.φ (blockTime n) v q := by
  let f : ℝ → ℝ := fun t => v (d.b.φ t q)
  let A : ℕ → ℝ := fun k => (k : ℝ) * (2 * Real.pi) - blockTime n
  have h0 : A 0 = -blockTime n := by simp [A]
  have hlast : A n = blockTime n := by dsimp only [A, blockTime]; poly_close
  have hstep (k : ℕ) : A (k + 1) = 2 * Real.pi + A k := by
    dsimp only [A]
    rw [Nat.cast_add, Nat.cast_one]
    poly_close
  have hf : Continuous f := d.b.continuous_orbit_value hv q
  have hi : ∀ k < n, IntervalIntegrable f volume (A k) (A (k + 1)) :=
    fun k _ => hf.intervalIntegrable (μ := volume) _ _
  have hpiece (k : ℕ) : c * (2 * Real.pi) ≤ ∫ t in (A k)..(A (k+1)), f t := by
    have hq' : atEnd d (d.b.φ (A k) q) := by
      simpa only [atEnd, d.b.conserved] using hq
    calc
      c * (2 * Real.pi) ≤
          ∫ t in (0 : ℝ)..(2 * Real.pi), v (d.b.φ t (d.b.φ (A k) q)) :=
        (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)).mp (hw _ hq')
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + A k) := by
        simp only [f, d.b.flow]
      _ = ∫ t in (A k)..(A (k+1)), f t := by
        rw [intervalIntegral.integral_comp_add_right f (A k), zero_add, hstep k]
  unfold timeMean
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (blockTime_pos hn))).mpr
  calc
    c * (2 * blockTime n) = ∑ _k ∈ Finset.range n, c * (2 * Real.pi) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold blockTime
      poly_close
    _ ≤ ∑ k ∈ Finset.range n, ∫ t in (A k)..(A (k+1)), f t :=
      Finset.sum_le_sum (fun k _ => hpiece k)
    _ = ∫ t in (A 0)..(A n), f t :=
      intervalIntegral.sum_integral_adjacent_intervals (a := A) (n := n) hi
    _ = ∫ t in (-blockTime n)..(blockTime n), v (d.b.φ t q) := by
      rw [h0, hlast]

/-- Averaging an everywhere lower bound preserves the same constant. -/
theorem timeMean_lower (b : Cylinder) {v : Label → ℝ} {c T : ℝ}
    (hv : Continuous v) (hl : ∀ q, c ≤ v q) (ht : 0 < T) (q : Label) :
    c ≤ timeMean b.φ T v q := by
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hf := b.continuous_orbit_value hv q
  unfold timeMean
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) ht)).mpr
  calc
    c * (2*T) = ∫ _t in (-T)..T, c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      poly_close
    _ ≤ ∫ t in (-T)..T, v (b.φ t q) :=
      intervalIntegral.integral_mono (by linarith only [ht] : -T ≤ T)
        (hc.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _) (fun t => hl (b.φ t q))

/-- A pointwise cutoff loss stays bounded by the same constant after averaging. -/
theorem timeMean_loss (b : Cylinder) {v w : Label → ℝ} {c T : ℝ}
    (hv : Continuous v) (hw : Continuous w) (hl : ∀ q, v q - c ≤ w q)
    (ht : 0 < T) (q : Label) :
    timeMean b.φ T v q - c ≤ timeMean b.φ T w q := by
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hf := b.continuous_orbit_value hv q
  have hg := b.continuous_orbit_value hw q
  have hp : 0 < 2*T := mul_pos (by norm_num) ht
  have he : (∫ _t in (-T)..T, c) = c * (2*T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    poly_close
  unfold timeMean
  calc
    _ = (∫ t in (-T)..T, v (b.φ t q) - c) / (2*T) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) _ _) (hc.intervalIntegrable (μ := volume) _ _),
          he, sub_div, mul_div_cancel_right₀ _ hp.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono (by linarith only [ht] : -T ≤ T)
        ((hf.sub hc).intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _) (fun t => hl (b.φ t q)))
      hp.le

/-- The radial integral of the sum of the two contributions in Section 12. -/
theorem moment_Q₁_eq {d : Data} {i : Side} {q : Label}
    (hQ : IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi)
    (hB : IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi) :
    moment i d.Q₁ q = moment i d.Q q + d.scale * moment i d.band q := by
  have he : (fun t => weight i t * d.Q₁ t q) =
      (fun t => weight i t * d.Q t q + d.scale * (weight i t * d.band t q)) := by
    funext t
    unfold Data.Q₁
    ring
  unfold moment
  rw [he, intervalIntegral.integral_add hQ (hB.const_mul d.scale),
    intervalIntegral.integral_const_mul d.scale]

/-- Inputs before choosing the common averaging time. The analytic estimate
for the band observable, the end-window bound and the pointwise cost of
discarding the collars still have to be established for the chosen data. -/
structure PointwiseFacts (d : Data) (r : Reference) (b : Budget d)
    (a : Label → Angular) : Prop where
  continuousQ : ∀ i, Continuous (moment i d.Q)
  continuousBand : ∀ i, Continuous (moment i d.band)
  continuousV : ∀ i, Continuous (d.V i)
  integrableQ : ∀ i q, IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi
  integrableBand : ∀ i q, IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi
  window : Matched r → ∀ i, endWindow d (moment i d.Q) b.low
  lower : ∀ i q, -b.bound ≤ moment i d.Q q
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  uniformBand : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
    |d.scale * blockMean d n i d.band q - d.scale * (a q).value i| ≤ ε
  loss : ∀ i q, moment i d.Q₁ q - b.gap / 4 ≤ d.V i q

theorem PointwiseFacts.moment_eq {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : PointwiseFacts d r b a) (i : Side) :
    moment i d.Q₁ = fun q => moment i d.Q q + d.scale * moment i d.band q := by
  funext q
  exact moment_Q₁_eq (h.integrableQ i q) (h.integrableBand i q)

theorem PointwiseFacts.combine {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : PointwiseFacts d r b a) (n : ℕ) (i : Side) (q : Label) :
    blockMean d n i d.Q₁ q = blockMean d n i d.Q q + d.scale * blockMean d n i d.band q := by
  have hf := d.b.continuous_orbit_value (h.continuousQ i) q
  have hg := d.b.continuous_orbit_value (h.continuousBand i) q
  unfold blockMean timeMean
  rw [h.moment_eq i, intervalIntegral.integral_add (hf.intervalIntegrable (μ := volume) _ _)
    ((hg.intervalIntegrable (μ := volume) _ _).const_mul d.scale),
    intervalIntegral.integral_const_mul d.scale]
  ring

/-- Assemble the finite-time estimates without postulating them for all n. -/
theorem MomentFacts.ofPointwise {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : PointwiseFacts d r b a) : MomentFacts d r b a := by
  refine ⟨?_, ?_, h.glue, h.amplitude, h.uniformBand, ?_, ?_⟩
  · intro hm n hn i q hq
    exact centered_of_endWindow (h.continuousQ i) (h.window hm i) hn (atEnd_of_not_middle hq)
  · intro n hn i q
    exact timeMean_lower d.b (h.continuousQ i) (h.lower i) (blockTime_pos hn) q
  · intro n _ i q
    exact h.combine n i q
  · intro n hn i q
    have hc : Continuous (moment i d.Q₁) := by
      rw [h.moment_eq i]
      exact (h.continuousQ i).add (continuous_const.mul (h.continuousBand i))
    exact timeMean_loss d.b hc (h.continuousV i) (h.loss i) (blockTime_pos hn) q

/-! The two moments of the conformal correction and the loss on the collars. -/
structure ConformalData (F : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ F
  diff' : Differentiable ℝ (deriv F)
  continuous₂ : Continuous (deriv (deriv F))
  height : F Real.pi = F 0
  start : deriv F 0 = 0
  finish : deriv F Real.pi = 0

def weightSlope : Side → ℝ
  | .minus => -(1 / Real.pi)
  | .plus => 1 / Real.pi

theorem weight_deriv (i : Side) (t : ℝ) : HasDerivAt (weight i) (weightSlope i) t := by
  cases i with
  | minus =>
    simpa only [weightSlope, zero_sub] using
      (((hasDerivAt_id' t).div_const Real.pi).const_sub (1 : ℝ))
  | plus => exact (hasDerivAt_id' t).div_const Real.pi

theorem conformal_zero {F : ℝ → ℝ} (h : ConformalData F) (i : Side) :
    (∫ t in (0 : ℝ)..Real.pi, weight i t * deriv (deriv F) t) = 0 := by
  let G := fun t => weight i t * deriv F t - weightSlope i * F t
  have hG (t : ℝ) : HasDerivAt G (weight i t * deriv (deriv F) t) t := by
    have he := ((weight_deriv i t).fun_mul (h.diff' t).hasDerivAt).fun_sub
      ((h.diff t).hasDerivAt.const_mul (weightSlope i))
    exact he.congr_deriv (by ring)
  have hf := (radial_weight_continuous i).mul h.continuous₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)]
  simp [G, h.start, h.finish, h.height]

theorem remove_conformal {d : Data} (h : ConformalData d.F)
    (i : Side) (q : Label)
    (hQ : IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi)
    (hB : IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi) :
    IntervalIntegrable (fun t => weight i t * d.Q₂ t q) volume 0 Real.pi ∧
      moment i d.Q₂ q = moment i d.Q₁ q := by
  have hc := ((radial_weight_continuous i).mul h.continuous₂).intervalIntegrable
    (μ := volume) 0 Real.pi
  have h₁ : IntervalIntegrable (fun t => weight i t * d.Q₁ t q) volume 0 Real.pi := by
    have he : (fun t => weight i t * d.Q₁ t q) =
        (fun t => weight i t * d.Q t q + d.scale * (weight i t * d.band t q)) := by
      funext t
      unfold Data.Q₁
      ring
    rw [he]
    exact hQ.add (hB.const_mul d.scale)
  have he : (fun t => weight i t * d.Q₂ t q) =
      (fun t => weight i t * d.Q₁ t q - weight i t * deriv (deriv d.F) t) := by
    funext t
    exact mul_sub _ _ _
  constructor
  · rw [he]
    exact h₁.sub hc
  · unfold moment
    rw [he, intervalIntegral.integral_sub h₁ hc, conformal_zero h i, sub_zero]

/-- Only the total length of the two discarded strips enters the estimate. -/
theorem strip_cost {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hb : a ≤ Real.pi - a)
    (hi : IntervalIntegrable f volume 0 Real.pi)
    (hz : ∀ t ∈ Set.Icc a (Real.pi-a), f t = 0)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |f t| ≤ C) :
    (∫ t in (0 : ℝ)..Real.pi, f t) ≤ 2*a*C := by
  have htail : Real.pi - a ≤ Real.pi := by linarith
  have hbound (l r : ℝ) (hl : 0 ≤ l) (he : l ≤ r) (hr : r ≤ Real.pi) :
      (∫ t in l..r, f t) ≤ C * (r-l) := by
    have hm : ‖∫ t in l..r, f t‖ ≤ C * |r-l| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le he] at ht
      rw [Real.norm_eq_abs]
      exact hc t ⟨hl.trans ht.1.le, ht.2.trans hr⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)] at hm
    exact (le_abs_self _).trans hm
  have hint (l r : ℝ) (hl : 0 ≤ l) (he : l ≤ r) (hr : r ≤ Real.pi) :
      IntervalIntegrable f volume l r := by
    apply hi.mono_set
    rw [Set.uIcc_of_le he, Set.uIcc_of_le Real.pi_pos.le]
    exact Set.Icc_subset_Icc hl hr
  have hmid : (∫ t in a..(Real.pi-a), f t) = 0 := by
    have he : Set.EqOn f (fun _ => (0:ℝ)) (Set.uIcc a (Real.pi-a)) := by
      rw [Set.uIcc_of_le hb]
      exact fun t ht => hz t ht
    exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero
  have h0 := ha.le.trans hb
  have hl := hb.trans htail
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (Real.pi-a) le_rfl h0 htail) (hint (Real.pi-a) Real.pi h0 htail le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ha.le hl)
      (hint a (Real.pi-a) ha.le hb htail), hmid]
  linarith only [hbound 0 a le_rfl ha.le hl,
    hbound (Real.pi-a) Real.pi h0 htail le_rfl]

structure TrimControl (d : Data) (b : Budget d) : Prop where
  conformal : ConformalData d.F
  strips : ∃ a C : ℝ, 0 < a ∧ a ≤ Real.pi - a ∧ 2*a*C ≤ b.gap/4 ∧
    (∀ t ∈ Set.Icc a (Real.pi-a), d.cut t = 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) Real.pi, 0 ≤ d.cut t ∧ d.cut t ≤ 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ q, |d.Q₂ t q| ≤ C)

theorem trim_control {d : Data} {b : Budget d} (h : TrimControl d b)
    (i : Side) (q : Label)
    (hQ : IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi)
    (hB : IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi)
    (hV : Continuous (fun t => d.trimmed t q)) :
    moment i d.Q₁ q - b.gap / 4 ≤ d.V i q := by
  obtain ⟨a, C, ha, hb, hcost, hmid, hcut, hmax⟩ := h.strips
  obtain ⟨hi, he⟩ := remove_conformal h.conformal i q hQ hB
  have hv := ((radial_weight_continuous i).mul hV).intervalIntegrable
    (μ := volume) 0 Real.pi
  let f : ℝ → ℝ := fun t => weight i t * d.Q₂ t q - weight i t * d.trimmed t q
  have hz : ∀ t ∈ Set.Icc a (Real.pi-a), f t = 0 := by
    intro t ht
    simp only [f, Data.trimmed, hmid t ht, one_mul, sub_self]
  have hc : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, |f t| ≤ C := by
    intro t ht
    have h₀ := div_nonneg ht.1 Real.pi_pos.le
    have h₁ := (div_le_one Real.pi_pos).mpr ht.2
    have hw : 0 ≤ weight i t ∧ weight i t ≤ 1 := by
      cases i <;> simp only [weight] <;> constructor <;> linarith only [h₀,h₁]
    have ht' := hcut t ht
    have hw' : weight i t * (1-d.cut t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [ht'.1] : 1-d.cut t ≤ 1) hw.1).trans
        (by simpa only [mul_one] using hw.2)
    have hf : f t = weight i t * (1-d.cut t) * d.Q₂ t q := by
      dsimp only [f, Data.trimmed]
      poly_close
    rw [hf, abs_mul, abs_of_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr ht'.2))]
    exact (mul_le_mul_of_nonneg_right hw' (abs_nonneg _)).trans
      (by simpa only [one_mul] using hmax t ht q)
  have hs := (strip_cost ha hb (hi.sub hv) hz hc).trans hcost
  rw [intervalIntegral.integral_sub hi hv] at hs
  change moment i d.Q₂ q - d.V i q ≤ _ at hs
  linarith only [hs, he]

/-!
# Smooth interior bumps with prescribed moments

A volume-normalized Mathlib bump about xπ has unit mass. Reflection
about xπ therefore integrates each affine weight to its value at xπ.
The support stays a positive distance from both ends.
-/

def radialMass (i : Side) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, weight i t * f t

theorem mass_linear (i : Side) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) :
    radialMass i (fun t => x * f t + y * g t) = x * radialMass i f + y * radialMass i g := by
  have hw := radial_weight_continuous i
  have hx : Continuous (fun t => x * (weight i t * f t)) := continuous_const.mul (hw.mul hf)
  have hy : Continuous (fun t => y * (weight i t * g t)) := continuous_const.mul (hw.mul hg)
  have he : (fun t => weight i t * (x * f t + y * g t)) =
      (fun t => x * (weight i t * f t) + y * (weight i t * g t)) := by
    funext t
    ring
  unfold radialMass
  rw [he, intervalIntegral.integral_add
      (hx.intervalIntegrable (μ := volume) 0 Real.pi)
      (hy.intervalIntegrable (μ := volume) 0 Real.pi),
    intervalIntegral.integral_const_mul x, intervalIntegral.integral_const_mul y]

structure InteriorBump (x : ℝ) where
  f : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  nonneg : ∀ t, 0 ≤ f t
  vanish : ∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi - a < t → f t = 0
  left : radialMass .minus f = 1 - x
  right : radialMass .plus f = x

private theorem bump_interval {c : ℝ} (b : ContDiffBump c) :
    Function.support (b.normed volume) ⊆ Set.Ioc (c - b.rOut) (c + b.rOut) := by
  rw [b.support_normed_eq]
  intro t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem reflected_weight (i : Side) (c t : ℝ) :
    weight i t + weight i (2*c - t) = 2 * weight i c := by
  cases i <;> simp only [weight] <;> ring

/-- A centered unit-mass bump integrates an affine weight exactly. -/
theorem mass_at_center {c : ℝ} (b : ContDiffBump c)
    (hl : 0 < c - b.rOut) (hr : c + b.rOut < Real.pi) (i : Side) :
    radialMass i (b.normed volume) = weight i c := by
  let a := c - b.rOut
  let z := c + b.rOut
  let f := b.normed volume
  let u : ℝ → ℝ := fun t => weight i t * f t
  have hs : Function.support f ⊆ Set.Ioc a z := bump_interval b
  have hu : Function.support u ⊆ Set.Ioc a z := by
    intro t ht
    apply hs
    change f t ≠ 0
    change weight i t * f t ≠ 0 at ht
    intro hz
    exact ht (by rw [hz, mul_zero])
  have hπ : Function.support u ⊆ Set.Ioc 0 Real.pi := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hu ht
    exact ⟨lt_trans hl h₁, le_trans h₂ hr.le⟩
  have hone : (∫ t in a..z, f t) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs]
    exact b.integral_normed (μ := volume)
  have hsymm (t : ℝ) : f (2*c - t) = f t := by
    have h := b.normed_sub (μ := volume) (t - c)
    rw [show c - (t - c) = 2*c - t by poly_close, show c + (t - c) = t by poly_close] at h
    exact h
  have hpair : (fun t => u t + u (2*c - t)) = (fun t => 2 * weight i c * f t) := by
    funext t
    dsimp only [u]
    rw [hsymm t, ← add_mul, reflected_weight]
  have hreflect : (∫ t in a..z, u (2*c - t)) = ∫ t in a..z, u t := by
    have ha : 2*c - z = a := by dsimp only [a,z]; poly_close
    have hz : 2*c - a = z := by dsimp only [a,z]; poly_close
    rw [intervalIntegral.integral_comp_sub_left u (2*c), ha, hz]
  have hc : Continuous u := (radial_weight_continuous i).mul b.continuous_normed
  have hsub : Continuous (fun t : ℝ => 2*c - t) := continuous_const.sub continuous_id
  have hc' : Continuous (fun t => u (2*c - t)) := hc.comp hsub
  have hadd : (∫ t in a..z, u t) + (∫ t in a..z, u (2*c - t)) = 2 * weight i c := by
    rw [← intervalIntegral.integral_add
      (hc.intervalIntegrable (μ := volume) a z)
      (hc'.intervalIntegrable (μ := volume) a z),
      hpair, intervalIntegral.integral_const_mul, hone, mul_one]
  rw [hreflect] at hadd
  change (∫ t in (0 : ℝ)..Real.pi, u t) = weight i c
  rw [intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hπ,
    ← intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hu]
  linarith only [hadd]

/-- The outer radius is half the smaller distance to the two cores. -/
def bumpAt (x : ℝ) (hx : 0 < x) (hx' : x < 1) : InteriorBump x := by
  let c := x * Real.pi
  have hc : 0 < c := mul_pos hx Real.pi_pos
  have hc' : c < Real.pi := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx' Real.pi_pos
  let δ := min c (Real.pi - c)
  have hδ : 0 < δ := lt_min hc (sub_pos.mpr hc')
  let b : ContDiffBump c :=
    ⟨δ / 4, δ / 2, by linarith only [hδ], by linarith only [hδ]⟩
  have hl : 0 < c - b.rOut := by
    have h : δ ≤ c := min_le_left _ _
    change 0 < c - δ / 2
    linarith only [h, hδ]
  have hr : c + b.rOut < Real.pi := by
    have h : δ ≤ Real.pi - c := min_le_right _ _
    change c + δ / 2 < Real.pi
    linarith only [h, hδ]
  refine ⟨b.normed volume, ?_, b.nonneg_normed (μ := volume), ?_, ?_, ?_⟩
  · intro n
    exact contDiff_infty.mp (b.contDiff_normed (μ := volume) (n := ⊤)) n
  · refine ⟨min (c - b.rOut) (Real.pi - (c + b.rOut)), lt_min hl (sub_pos.mpr hr), ?_⟩
    intro t ht
    by_contra hn
    have hm : t ∈ Function.support (b.normed volume) := hn
    obtain ⟨htl, htr⟩ := bump_interval b hm
    rcases ht with h | h
    · exact (not_lt_of_ge htl.le) (lt_of_lt_of_le h (min_le_left _ _))
    · have hmin := min_le_right (c - b.rOut) (Real.pi - (c + b.rOut))
      linarith only [htr, hmin, h]
  · rw [mass_at_center b hl hr]
    change 1 - (x * Real.pi) / Real.pi = 1 - x
    field_simp [Real.pi_ne_zero]
  · rw [mass_at_center b hl hr]
    change (x * Real.pi) / Real.pi = x
    field_simp [Real.pi_ne_zero]

/-!
# Uniformity of the band averages from pointwise estimates

A continuous additive discrepancy on a compact space is uniformly sublinear
if every starting point admits a finite block of arbitrarily small relative
discrepancy. The good length may depend on the starting point. A finite
subcover bounds the choices, and one keeps only a bounded final remainder.
This avoids any assumption of uniform convergence near the resonant levels.
-/

/-- The sphere of spin labels is a closed subset of the coordinate cube. -/
theorem compact_labels : CompactSpace Label := by
  let S : Set Atlas.X := {q | (∑ i : Fin 4, q i ^ 2) = 1}
  have hcont : Continuous (fun q : Atlas.X => ∑ i : Fin 4, q i ^ 2) := by
    simp only [Fin.sum_univ_succ]
    fun_prop
  have hcl : IsClosed S := isClosed_eq hcont (continuous_const (y := (1 : ℝ)))
  have hsub : S ⊆ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
    intro q hq
    have hs (i : Fin 4) : q i ^ 2 ≤ 1 := by
      calc
        q i ^ 2 ≤ ∑ j : Fin 4, q j ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 4 => q j ^ 2)
            (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
        _ = 1 := hq
    constructor
    · intro i
      change -1 ≤ q i
      nlinarith only [hs i, sq_nonneg (q i + 1)]
    · intro i
      change q i ≤ 1
      nlinarith only [hs i, sq_nonneg (q i - 1)]
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hcl hsub
  exact isCompact_iff_compactSpace.mp hc

/-- A compactness lemma for continuous additive errors, with no restriction
on the choice of successor point other than the displayed additive law. -/
theorem uniform_additive_error (f : ℕ → Label → ℝ) (nextPoint : ℕ → Label → Label)
    (hc : ∀ n, Continuous (f n)) (hz : ∀ q, f 0 q = 0)
    (ha : ∀ n k q, f (n+k) q = f n q + f k (nextPoint n q))
    (hs : ∀ (q : Label) (ε : ℝ), 0 < ε → ∃ k : ℕ, 0 < k ∧ |f k q| < ε * k)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q, |f n q| ≤ ε * n := by
  letI : CompactSpace Label := compact_labels
  have hp := half_pos he
  let U : ℕ → Set Label := fun k => {q | |f k q| < ε / 2 * k}
  have hopen (k : ℕ) : IsOpen (U k) := isOpen_lt (hc k).abs continuous_const
  have hcover : (Set.univ : Set Label) ⊆ ⋃ k, U k := by
    intro q _
    obtain ⟨k, _, hk⟩ := hs q (ε/2) hp
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨s, hsub⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  let L : ℕ := s.sup id
  have hchoose (q : Label) : ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ |f k q| ≤ ε/2 * k := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub (Set.mem_univ q))
    obtain ⟨hks, hval⟩ := Set.mem_iUnion.mp hk
    change |f k q| < ε/2 * (k : ℝ) at hval
    have hkpos : 0 < k := by
      by_contra h
      have hkzero : k = 0 := by omega
      simp [hkzero, hz] at hval
    exact ⟨k, hkpos, Finset.le_sup (f := id) hks, hval.le⟩
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (hc 1).abs.continuousOn
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have h1 (q : Label) : |f 1 q| ≤ B := by
    have hq : |f 1 q| ≤ C := hC ⟨q, Set.mem_univ q, rfl⟩
    exact hq.trans (le_max_left _ _)
  have hlinear : ∀ (n : ℕ) q, |f n q| ≤ B * n := by
    intro n
    induction n with
    | zero => intro q; simp [hz]
    | succ n ih =>
      intro q
      rw [ha n 1 q, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (by linarith only [ih q, h1 (nextPoint n q)])
  have htail : ∀ (n : ℕ) q, |f n q| ≤ ε/2 * n + B * L := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro j ih q
    obtain ⟨k, hk, hL, hgood⟩ := hchoose q
    by_cases hkj : k ≤ j
    · have ht := ih (j-k) (by omega) (nextPoint k q)
      rw [Nat.cast_sub hkj] at ht
      have heq := ha k (j-k) q
      rw [show k + (j-k) = j by omega] at heq
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith only [hgood, ht])
    · have hjL : j ≤ L := by omega
      have hu : B * (j : ℝ) ≤ B * L :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hjL) hB
      exact (hlinear j q).trans (hu.trans (le_add_of_nonneg_left
        (mul_nonneg hp.le (Nat.cast_nonneg _))))
  obtain ⟨N, hN⟩ := exists_nat_gt ((B * L) / (ε/2))
  refine ⟨N, ?_⟩
  intro n hn q
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsmall := (div_lt_iff₀ hp).mp (hN.trans_le hcast)
  linarith only [htail n q, hsmall]

def orbitPrefix (b : Cylinder) (v : Label → ℝ) (n : ℕ) (q : Label) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * blockTime n), v (b.φ t q)

/-- Each point may choose its own positive number of blocks. -/
def smallPrefixes (b : Cylinder) (v : Label → ℝ) : Prop :=
  ∀ (q : Label) (ε : ℝ), 0 < ε → ∃ k : ℕ, 0 < k ∧ |orbitPrefix b v k q| < ε * k

theorem continuous_orbitPrefix (b : Cylinder) {v : Label → ℝ}
    (hv : Continuous v) (n : ℕ) : Continuous (orbitPrefix b v n) := by
  let F : Label → ℝ → ℝ := fun q t => v (b.φ t q)
  have hswap : Continuous (fun z : Label × ℝ => (z.2, z.1)) :=
    continuous_snd.prodMk continuous_fst
  have hc : Continuous (Function.uncurry F) := hv.comp (b.continuousFlow.comp hswap)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := F) hc 0 (2 * blockTime n)

theorem orbitPrefix_shift (b : Cylinder) (v : Label → ℝ) (n : ℕ) (q : Label) (s : ℝ) :
    orbitPrefix b v n (b.φ s q) = ∫ t in s..(2 * blockTime n + s), v (b.φ t q) := by
  let f : ℝ → ℝ := fun t => v (b.φ t q)
  calc
    _ = ∫ t in (0 : ℝ)..(2 * blockTime n), f (t + s) := by
      simp only [orbitPrefix, f, b.flow]
    _ = _ := by rw [intervalIntegral.integral_comp_add_right f s, zero_add]

theorem orbitPrefix_add (b : Cylinder) {v : Label → ℝ} (hv : Continuous v)
    (n k : ℕ) (q : Label) :
    orbitPrefix b v (n+k) q = orbitPrefix b v n q +
      orbitPrefix b v k (b.φ (2 * blockTime n) q) := by
  have hc := b.continuous_orbit_value hv q
  have ht : 2 * blockTime (n + k) = 2 * blockTime k + 2 * blockTime n := by
    unfold blockTime
    rw [Nat.cast_add]
    ring
  rw [orbitPrefix_shift]
  unfold orbitPrefix
  rw [ht]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) _ _) (hc.intervalIntegrable (μ := volume) _ _)).symm

theorem uniform_timeMean_of_prefixes {b : Cylinder} {v : Label → ℝ}
    (hv : Continuous v) (hs : smallPrefixes b v) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ q,
      |timeMean b.φ (blockTime n) v q| ≤ ε := by
  have hz : ∀ q, orbitPrefix b v 0 q = 0 := by simp [orbitPrefix, blockTime]
  obtain ⟨N, hN⟩ := uniform_additive_error (orbitPrefix b v)
    (fun k => b.φ (2 * blockTime k)) (continuous_orbitPrefix b hv) hz
    (orbitPrefix_add b hv) hs (ε * (2 * Real.pi))
    (mul_pos he (mul_pos (by norm_num) Real.pi_pos))
  refine ⟨N, ?_⟩
  intro n hn hnpos q
  have ht : 0 < 2 * blockTime n := mul_pos (by norm_num) (blockTime_pos hnpos)
  have hshift := orbitPrefix_shift b v n q (-blockTime n)
  rw [show 2 * blockTime n + -blockTime n = blockTime n by poly_close] at hshift
  unfold timeMean
  rw [← hshift, abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  exact (hN n hn (b.φ (-blockTime n) q)).trans (by unfold blockTime; exact le_of_eq (by poly_close))

/-- Difference from the predicted angular value, with the scale already applied. -/
def bandError (d : Data) (a : Label → Angular) (i : Side) (q : Label) : ℝ :=
  d.scale * (moment i d.band q - (a q).value i)

theorem timeMean_bandError {d : Data} {a : Label → Angular} (i : Side)
    (hb : Continuous (moment i d.band)) (hi : ∀ t q, (a (d.b.φ t q)).value i = (a q).value i)
    {n : ℕ} (hn : 0 < n) (q : Label) :
    timeMean d.b.φ (blockTime n) (bandError d a i) q =
      d.scale * blockMean d n i d.band q - d.scale * (a q).value i := by
  have hf := d.b.continuous_orbit_value hb q
  have hc : Continuous (fun _ : ℝ => (a q).value i) := continuous_const
  have ht := blockTime_pos hn
  unfold blockMean timeMean bandError
  simp only [hi]
  rw [intervalIntegral.integral_const_mul d.scale,
      intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) _ _)
        (hc.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  field_simp [ht.ne']
  poly_close

/-- This supplies the uniformBand field from pointwise prefixes.
The interval lengths do not need to be uniform across labels or signs. -/
theorem uniformBand_of_prefixes {d : Data} {a : Label → Angular}
    (hb : ∀ i, Continuous (moment i d.band))
    (ha : ∀ i, Continuous (fun q => (a q).value i))
    (hi : ∀ i t q, (a (d.b.φ t q)).value i = (a q).value i)
    (hp : ∀ i, smallPrefixes d.b (bandError d a i)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
      |d.scale * blockMean d n i d.band q - d.scale * (a q).value i| ≤ ε := by
  intro ε he
  have hc (i : Side) : Continuous (bandError d a i) :=
    continuous_const.mul ((hb i).sub (ha i))
  obtain ⟨L, hL⟩ := uniform_timeMean_of_prefixes (hc .minus) (hp .minus) ε he
  obtain ⟨R, hR⟩ := uniform_timeMean_of_prefixes (hc .plus) (hp .plus) ε he
  refine ⟨max L R, ?_⟩
  intro n hn hnpos i q
  rw [← timeMean_bandError (d := d) (a := a) i (hb i) (hi i) hnpos q]
  cases i with
  | minus => exact hL n ((le_max_left _ _).trans hn) hnpos q
  | plus => exact hR n ((le_max_right _ _).trans hn) hnpos q

/-!
# A positive filling with both prescribed moments

The functions and constants here do not depend on the plane or on the
perturbation parameter. The only smoothness required of the two averages
is the existence of smooth extensions in the ambient label coordinates.
-/

namespace Fill

def solve (η x y : ℝ) : ℝ := ((1-η)*x-η*y)/(1-2*η)

theorem solve_eq {η : ℝ} (hη : η < 1/2) (x y : ℝ) :
    solve η x y * (1-η) + solve η y x * η = x := by
  have hd : 1-2*η ≠ 0 := by linarith only [hη]
  unfold solve
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
  poly_close

theorem solve_pos {η x y m M : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    (h : η * (m+M) < m) (hx : m ≤ x) (hy : y ≤ M) : 0 < solve η x y := by
  refine div_pos ?_ (by linarith only [hη'])
  have hl := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-η by linarith only [hη'])
  have hr := mul_le_mul_of_nonneg_left hy hη.le
  linarith only [hl, hr, h]

theorem choose_eta {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ η * (m+M) < m := by
  have hs := add_pos hm hM
  refine ⟨(m/2)/(m+M), div_pos (half_pos hm) hs, ?_, ?_⟩
  · exact (div_lt_iff₀ hs).mpr (by linarith only [hM])
  · rw [div_mul_cancel₀ _ hs.ne']
    exact half_lt_self hm

/-- The interpolation operator on pairs of real moments. -/
def mix {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y t : ℝ) := solve η x y * p.f t + solve η y x * q.f t

theorem mix_mass {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (hη : η < 1/2) (x y : ℝ) (i : Side) :
    radialMass i (mix p q x y) = (match i with | .minus => x | .plus => y) := by
  unfold mix
  rw [mass_linear i (p.smooth 0).continuous (q.smooth 0).continuous]
  cases i with
  | minus =>
    rw [p.left, q.left, sub_sub_cancel]
    exact solve_eq hη x y
  | plus =>
    rw [p.right, q.right, add_comm]
    exact solve_eq hη y x

theorem mix_cont {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y : ℝ) : Continuous (mix p q x y) :=
  (continuous_const.mul (p.smooth 0).continuous).add
    (continuous_const.mul (q.smooth 0).continuous)

theorem mix_smooth {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y : ℝ) (n : ℕ) : ContDiff ℝ n (mix p q x y) :=
  (contDiff_const.mul (p.smooth n)).add (contDiff_const.mul (q.smooth n))

theorem dual_exists :
    ∃ β : Side → ℝ → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (β i)) ∧
      (∀ i j, radialMass i (β j) = if i = j then (1 : ℝ) else 0) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi-a < t → ∀ i, β i t = 0) := by
  let p := bumpAt (1/4) (by norm_num) (by norm_num)
  let q := bumpAt (1-1/4) (by norm_num) (by norm_num)
  let β : Side → ℝ → ℝ
    | .minus => mix p q 1 0
    | .plus => mix p q 0 1
  refine ⟨β, ?_, ?_, ?_⟩
  · intro i n
    cases i with
    | minus => exact mix_smooth p q 1 0 n
    | plus => exact mix_smooth p q 0 1 n
  · intro i j
    cases i <;> cases j <;> simp [β, mix_mass p q (by norm_num : (1:ℝ)/4 < 1/2)]
  · obtain ⟨u, hu, hp⟩ := p.vanish
    obtain ⟨v, hv, hq⟩ := q.vanish
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro t ht i
    have hvn : (t < u ∨ Real.pi-u < t) ∧ (t < v ∨ Real.pi-v < t) := by
      rcases ht with h | h
      · exact ⟨Or.inl (h.trans_le (min_le_left _ _)), Or.inl (h.trans_le (min_le_right _ _))⟩
      · exact ⟨Or.inr ((sub_le_sub_left (min_le_left u v) Real.pi).trans_lt h),
          Or.inr ((sub_le_sub_left (min_le_right u v) Real.pi).trans_lt h)⟩
    cases i <;> simp [β, mix, hp t hvn.1, hq t hvn.2]

/-- The choice is fixed independently of the geometric data. -/
def beta : Side → ℝ → ℝ := Classical.choose dual_exists

theorem beta_smooth (i : Side) (n : ℕ) : ContDiff ℝ n (beta i) :=
  (Classical.choose_spec dual_exists).1 i n

theorem beta_dual (i j : Side) : radialMass i (beta j) =
    if i = j then (1:ℝ) else 0 := (Classical.choose_spec dual_exists).2.1 i j

theorem beta_support : ∃ a : ℝ, 0 < a ∧
    ∀ t, t < a ∨ Real.pi-a < t → ∀ i, beta i t = 0 :=
  (Classical.choose_spec dual_exists).2.2

end Fill

def RegularAverages (d : Data) (T : ℝ) : Prop :=
  ∃ A : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (A i)) ∧
    ∀ i (q : Label), A i q.val = d.avg T i q

theorem RegularAverages.upper {d : Data} {T : ℝ} (h : RegularAverages d T) :
    ∃ M : ℝ, 0 < M ∧ ∀ i q, d.avg T i q ≤ M := by
  letI : CompactSpace Label := compact_labels
  obtain ⟨A, hA, hr⟩ := h
  have hu (i : Side) : ∃ m : ℝ, ∀ q : Label, d.avg T i q ≤ m := by
    have hc : Continuous (fun q : Label => A i q.val) :=
      (hA i 0).continuous.comp continuous_subtype_val
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    refine ⟨C, ?_⟩
    intro q
    exact hC ⟨q, Set.mem_univ q, hr i q⟩
  obtain ⟨a, ha⟩ := hu .minus
  obtain ⟨b, hb⟩ := hu .plus
  refine ⟨max 1 (max a b), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i q
  cases i with
  | minus => exact ((ha q).trans (le_max_left _ _)).trans (le_max_right _ _)
  | plus => exact ((hb q).trans (le_max_right _ _)).trans (le_max_right _ _)

structure CutoffData (d : Data) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n d.cut
  nonneg : ∀ t, regular t → 0 ≤ d.cut t
  vanish : ∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi-a < t → d.cut t = 0

namespace Fill
theorem small_scale (c : Side → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, |s * c i| < a / 2 := by
  let M := |c .minus| + |c .plus| + 1
  have hp : 0 < M := by unfold M; positivity
  let s := (a/2) / M
  have hs : 0 < s := div_pos (half_pos ha) hp
  refine ⟨s, hs, ?_⟩
  intro i
  have hc : |c i| < M := by
    cases i <;> unfold M <;> linarith only [abs_nonneg (c .minus), abs_nonneg (c .plus)]
  rw [abs_mul, abs_of_pos hs]
  exact (mul_lt_mul_of_pos_left hc hs).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem widen {t a b : ℝ} (h : t < a ∨ Real.pi - a < t) (hab : a ≤ b) :
    t < b ∨ Real.pi - b < t :=
  h.imp (fun e => e.trans_le hab) (fun e => (sub_le_sub_left hab Real.pi).trans_lt e)

theorem solve_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ) {x y : X → ℝ} {n : ℕ} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun z => solve η (x z) (y z)) :=
  ((contDiff_const.mul hx).sub (contDiff_const.mul hy)).div_const _

theorem exists_filling {d : Data} {T : ℝ}
    (hcut : CutoffData d) (hdual : DualBumps d) (hav : RegularAverages d T)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ i q, a ≤ d.avg T i q) :
    Nonempty (Filling d T) := by
  obtain ⟨a, ha, hlo⟩ := hpos
  obtain ⟨M, hM, hhi⟩ := hav.upper
  obtain ⟨A, hA, hAe⟩ := hav
  let c := fun i => radialMass i d.cut
  obtain ⟨s, hs, hc⟩ := small_scale c ha
  let R : Side → Atlas.X → ℝ := fun i z => A i z - s * c i
  have hR (i : Side) (n : ℕ) : ContDiff ℝ n (R i) := (hA i n).sub contDiff_const
  have hr (i : Side) (q : Label) :
      a/2 ≤ R i q.val ∧ R i q.val ≤ M + a/2 := by
    dsimp only [R]
    rw [hAe]
    obtain ⟨hm,hp⟩ := abs_lt.mp (hc i)
    constructor <;> linarith only [hlo i q, hhi i q, hm, hp]
  obtain ⟨η, hη, hη', hsmall⟩ := choose_eta (half_pos ha) (add_pos hM (half_pos ha))
  let p := bumpAt η hη (by linarith only [hη'])
  let w := bumpAt (1-η) (by linarith only [hη']) (by linarith only [hη])
  let F : ℝ × Atlas.X → ℝ := fun z =>
    s * d.cut z.1 + mix p w (R .minus z.2) (R .plus z.2) z.1
  let B : FieldOnCylinder := fun t q => F (t, q.val)
  have hb (t : ℝ) (q : Label) : s * d.cut t ≤ B t q := by
    have hx := hr .minus q
    have hy := hr .plus q
    have h₁ := solve_pos hη hη' hsmall hx.1 hy.2
    have h₂ := solve_pos hη hη' hsmall hy.1 hx.2
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg h₁.le (p.nonneg t))
      (mul_nonneg h₂.le (w.nonneg t)))
  refine ⟨⟨B, s/2, half_pos hs, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t q ht
    exact (mul_nonneg hs.le (hcut.nonneg t ht)).trans (hb t q)
  · intro t q _ ht
    have he := mul_le_mul_of_nonneg_left ht hs.le
    linarith only [he, hb t q]
  · intro i q
    rw [corrected_moments hdual]
    let x := R .minus q.val
    let y := R .plus q.val
    have he := mass_linear i (hcut.smooth 0).continuous (mix_cont p w x y) s 1
    simp only [one_mul, mix_mass p w hη'] at he
    change radialMass i (fun t => s * d.cut t + mix p w x y t) = _
    rw [he]
    cases i <;> simp only [x, y, R, hAe, c] <;> poly_close
  · obtain ⟨u, hu, hu'⟩ := hcut.vanish
    obtain ⟨v, hv, hv'⟩ := p.vanish
    obtain ⟨r, hr', hr''⟩ := w.vanish
    refine ⟨min u (min v r), lt_min hu (lt_min hv hr'), ?_⟩
    intro t q ht
    have hv₁ := widen ht (min_le_right _ _)
    have h₀ := hu' t (widen ht (min_le_left _ _))
    have h₁ := hv' t (widen hv₁ (min_le_left _ _))
    have h₂ := hr'' t (widen hv₁ (min_le_right _ _))
    simp only [B, F, mix, h₀, h₁, h₂, mul_zero, add_zero]
  · refine ⟨F, ?_, fun _ _ => rfl⟩
    intro n
    have hx : ContDiff ℝ n (fun z : ℝ × Atlas.X => R .minus z.2) :=
      (hR .minus n).comp contDiff_snd
    have hy : ContDiff ℝ n (fun z : ℝ × Atlas.X => R .plus z.2) :=
      (hR .plus n).comp contDiff_snd
    exact (contDiff_const.mul ((hcut.smooth n).comp contDiff_fst)).add
      (((solve_smooth η hx hy).mul ((p.smooth n).comp contDiff_fst)).add
       ((solve_smooth η hy hx).mul ((w.smooth n).comp contDiff_fst)))

end Fill
end Twisted

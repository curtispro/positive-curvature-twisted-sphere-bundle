import Twisted.Moments

/-!
# Passing from one interval to the finite averages in Section 12

Condition (6) is imposed on the initial interval [0, 2π] for each label
at an end level. The flow law translates each piece of the centered interval
to that interval, and conservation keeps the translated labels at end levels.
The estimate concerns the integral over a full number of pieces. It requires
neither a closed orbit nor convergence of the time averages of Q.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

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
  have hlast : A n = blockTime n := by dsimp only [A, blockTime]; ring
  have hstep (k : ℕ) : A (k + 1) = 2 * Real.pi + A k := by
    dsimp only [A]
    rw [Nat.cast_add, Nat.cast_one]
    ring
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
      ring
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
      ring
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
    ring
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

end Twisted
end

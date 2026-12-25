import Twisted.BlockBounds

/-!
# Uniformity of the band averages from pointwise estimates

A continuous additive discrepancy on a compact space is uniformly sublinear
if every starting point admits a finite block of arbitrarily small relative
discrepancy. The good length may depend on the starting point. A finite
subcover bounds the choices, and one keeps only a bounded final remainder.
This avoids any assumption of uniform convergence near the resonant levels.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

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
  rw [show 2 * blockTime n + -blockTime n = blockTime n by ring] at hshift
  unfold timeMean
  rw [← hshift, abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  exact (hN n hn (b.φ (-blockTime n) q)).trans (by unfold blockTime; exact le_of_eq (by ring))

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
  ring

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

end Twisted
end

import Twisted.Trim
import Twisted.Filling

/-!
# Smooth radial functions for the two collars

The conformal potential is a sum of disjoint quadratic caps. Both
endpoint values are zero. The width of the final cutoff is chosen
independently after bounds for the resulting source are available.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Conformal
open Filter
open scoped Topology ContDiff

def bump (c : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffBump c :=
  ⟨r/2, r, half_pos hr, half_lt_self hr⟩

def quad (B c t : ℝ) : ℝ := -B * (t-c)^2 / 2

def potential (B : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) : ℝ :=
  bump 0 hr t * quad B 0 t + bump Real.pi hr t * quad B Real.pi t

theorem potential_smooth (B : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContDiff ℝ n (potential B hr) := by
  have hq (c : ℝ) : ContDiff ℝ n (quad B c) :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const _
  have hb (c : ℝ) : ContDiff ℝ n (fun t => bump c hr t) :=
    contDiff_infty.mp ((bump c hr).contDiff (n := ⊤)) n
  exact ((hb 0).mul (hq 0)).add ((hb Real.pi).mul (hq Real.pi))

theorem potential_left (B : ℝ) {r : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    {t : ℝ} (ht : |t| < r/2) : potential B hr t = -B * t^2 / 2 := by
  have h₀ : bump 0 hr t = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact ht.le
  have hπ : bump Real.pi hr t = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    change r ≤ |t-Real.pi|
    exact le_trans (by linarith only [hs, hr, (abs_lt.mp ht).2]) (neg_le_abs _)
  simp only [potential, h₀, hπ, zero_mul, one_mul, add_zero, quad, sub_zero]

theorem potential_right (B : ℝ) {r : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    {t : ℝ} (ht : |t-Real.pi| < r/2) :
    potential B hr t = -B * (Real.pi-t)^2 / 2 := by
  have hπ : bump Real.pi hr t = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact ht.le
  have h₀ : bump 0 hr t = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    change r ≤ |t|
    exact le_trans (by linarith only [hs, hr, (abs_lt.mp ht).1]) (le_abs_self t)
  simp only [potential, h₀, hπ, zero_mul, one_mul, zero_add, quad]
  ring

theorem quad_deriv (B c : ℝ) :
    deriv (quad B c) = fun t => -B * (t-c) := by
  funext t
  have h := ((((hasDerivAt_id' t).sub_const c).fun_pow 2).const_mul (-B)).div_const 2
  exact h.deriv.trans (by norm_num; ring)

theorem end_jet (B : ℝ) {r : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    {c t : ℝ} (hc : c = 0 ∨ c = Real.pi) (ht : |t-c| < r/2) :
    deriv (potential B hr) t = -B * (t-c) ∧
    -deriv (deriv (potential B hr)) t = B := by
  have h : potential B hr =ᶠ[𝓝 t] quad B c := by
    have hmem : t ∈ Metric.ball c (r/2) := by
      rwa [Metric.mem_ball, Real.dist_eq]
    filter_upwards [Metric.isOpen_ball.eventually_mem hmem] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rcases hc with rfl | rfl
    · rw [sub_zero] at hy
      simpa only [quad, sub_zero] using potential_left B hr hs hy
    · rw [potential_right B hr hs hy, quad]
      ring
  constructor
  · rw [h.deriv_eq, quad_deriv]
  · rw [h.deriv.deriv_eq, quad_deriv, (((hasDerivAt_id' t).sub_const c).const_mul (-B)).deriv]
    ring

theorem potential_data (B : ℝ) {r : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi) :
    ConformalData (potential B hr) := by
  obtain ⟨h, h₁⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty.mpr (potential_smooth B hr))
  obtain ⟨h', h₂⟩ := contDiff_infty_iff_deriv.mp h₁
  have h₀ : |(0:ℝ)| < r/2 := by simpa only [abs_zero] using half_pos hr
  have hπ : |Real.pi - Real.pi| < r/2 := by rw [sub_self, abs_zero]; exact half_pos hr
  refine ⟨h,h',h₂.continuous,?_,?_,?_⟩
  · rw [potential_left B hr hs h₀, potential_right B hr hs hπ, sub_self]
  · simpa using (end_jet B hr hs (Or.inl rfl) (t := 0) (by rwa [sub_zero])).1
  · simpa using (end_jet B hr hs (Or.inr rfl) hπ).1

theorem gain (B : ℝ) {r : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    {t : ℝ} (ht : regular t) (hend : t < r/2 ∨ Real.pi-r/2 < t) :
    -deriv (deriv (potential B hr)) t = B := by
  rcases hend with hl | hu
  · exact (end_jet B hr hs (Or.inl rfl) (t := t)
      (by rw [sub_zero, abs_of_pos ht.1]; exact hl)).2
  · exact (end_jet B hr hs (Or.inr rfl) (t := t)
      (by rw [abs_lt]; constructor <;> linarith only [ht.2, hu, hr])).2

/-- The transition strips have width a/2 at both ends. -/
def midBump {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi) : ContDiffBump (Real.pi/2) :=
  ⟨Real.pi/2-a, Real.pi/2-a/2, by linarith only [hs], by linarith only [ha]⟩

def cutoff {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi) : ℝ → ℝ := midBump ha hs

theorem cutoff_one {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi)
    (t : ℝ) (ht : t ∈ Set.Icc a (Real.pi-a)) : cutoff ha hs t = 1 := by
  apply (midBump ha hs).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(Real.pi/2-a) ≤ _ ∧ _ ≤ Real.pi/2-a
  constructor <;> linarith only [ht.1, ht.2]

theorem cutoff_zero {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi)
    (t : ℝ) (ht : t < a/2 ∨ Real.pi-a/2 < t) : cutoff ha hs t = 0 := by
  apply (midBump ha hs).zero_of_le_dist
  rw [Real.dist_eq]
  change Real.pi/2 - a/2 ≤ |t - Real.pi/2|
  rcases ht with h | h
  · exact le_trans (by linarith only [h]) (neg_le_abs _)
  · exact le_trans (by linarith only [h]) (le_abs_self _)

theorem cutoff_bounds {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi)
    (t : ℝ) : 0 ≤ cutoff ha hs t ∧ cutoff ha hs t ≤ 1 :=
  ⟨(midBump ha hs).nonneg, (midBump ha hs).le_one⟩

theorem cutoff_data {d : Data} {a : ℝ} (ha : 0 < a) (hs : 2*a < Real.pi)
    (h : d.cut = cutoff ha hs) : CutoffData d := by
  constructor
  · rw [h]
    exact contDiff_infty.mp ((midBump ha hs).contDiff (n := ⊤))
  · rw [h]
    exact fun t _ => (cutoff_bounds ha hs t).1
  · rw [h]
    exact ⟨a/2, half_pos ha, cutoff_zero ha hs⟩

/-- This bound on the discarded moment is independent of the cutoff profile. -/
theorem choose_width {r gap : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    (hg : 0 < gap) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ 2*a < Real.pi ∧ a < r/2 ∧ 2*a*C ≤ gap/4 := by
  let a := min (r/4) ((gap/8) / (|C|+1))
  have hp : 0 < |C|+1 := by positivity
  have ha : 0 < a := lt_min (by positivity) (div_pos (by positivity) hp)
  have hr' : a ≤ r/4 := min_le_left _ _
  have hw : a * (|C|+1) ≤ gap/8 := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hb := mul_le_mul_of_nonneg_left (show C ≤ |C|+1 by linarith only [le_abs_self C]) ha.le
  exact ⟨a, ha, by linarith only [hr, hr', hs], by linarith only [hr, hr'],
    by linarith only [hb, hw]⟩

theorem collar {d : Data} {r a B : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    (ha : 0 < a) (hs' : 2*a < Real.pi) (hw : a < r/2)
    (hf : d.F = potential B hr) (hc : d.cut = cutoff ha hs')
    (hQ : ∀ t q, regular t → 1-B ≤ d.Q₁ t q) : Collar d := by
  constructor
  · rw [hc]
    exact fun t _ => (cutoff_bounds ha hs' t).2
  · intro t q ht hc'
    have hend : t < r/2 ∨ Real.pi-r/2 < t := by
      by_contra! h
      have hmid : t ∈ Set.Icc a (Real.pi-a) :=
        ⟨hw.le.trans h.1, h.2.trans (sub_le_sub_left hw.le _)⟩
      rw [hc, cutoff_one ha hs' t hmid] at hc'
      exact (lt_irrefl _ hc')
    unfold Data.Q₂
    rw [hf]
    linarith only [gain B hr hs ht hend, hQ t q ht]

/-- A uniform bound on Q₁ is sufficient to choose both radial functions.
The gap is fixed before choosing the width. The implication for every
realization allows the geometric data to use these functions by construction. -/
theorem prepare {r C B gap : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi)
    (hg : 0 < gap) (hB : C+1 ≤ B) {Q : FieldOnCylinder}
    (hQ : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ q, |Q t q| ≤ C) :
    ∃ cut : ℝ → ℝ, ∀ (d : Data) (b : Budget d),
      d.Q₁ = Q → d.F = potential B hr → d.cut = cut → b.gap = gap →
      TrimControl d b ∧ Collar d ∧ CutoffData d := by
  have hF := potential_data B hr hs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).bddAbove_image
    hF.continuous₂.abs.continuousOn
  obtain ⟨a, ha, hs', hw, hcost⟩ := choose_width hr hs hg (C+K)
  refine ⟨cutoff ha hs', ?_⟩
  intro d b hq hf hc hgap
  refine ⟨?_, collar hr hs ha hs' hw hf hc ?_, cutoff_data ha hs' hc⟩
  · refine ⟨?_, a, C+K, ha, by linarith only [hs'], ?_, ?_, ?_, ?_⟩
    · rwa [hf]
    · rwa [hgap]
    · rw [hc]
      exact cutoff_one ha hs'
    · rw [hc]
      exact fun t _ => cutoff_bounds ha hs' t
    · intro t ht q
      unfold Data.Q₂
      rw [hq, hf]
      have hk : |deriv (deriv (potential B hr)) t| ≤ K := hK ⟨t, ht, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hQ t ht q) hk)
  · intro t q ht
    rw [hq]
    linarith only [hB, (abs_le.mp (hQ t ⟨ht.1.le, ht.2.le⟩ q)).1]

end Twisted.Conformal
end

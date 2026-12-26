import Twisted.Moments

noncomputable section
set_option autoImplicit false

/-!
# Smooth radial functions for the two collars

The conformal potential is a sum of disjoint quadratic caps. Both
endpoint values are zero. The width of the final cutoff is chosen
independently after bounds for the resulting source are available.
-/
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
  poly_close

theorem quad_deriv (B c : ℝ) :
    deriv (quad B c) = fun t => -B * (t-c) := by
  funext t
  have h := ((((hasDerivAt_id' t).sub_const c).fun_pow 2).const_mul (-B)).div_const 2
  exact h.deriv.trans (by norm_num; poly_close)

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
      poly_close
  constructor
  · rw [h.deriv_eq, quad_deriv]
  · rw [h.deriv.deriv_eq, quad_deriv, (((hasDerivAt_id' t).sub_const c).const_mul (-B)).deriv]
    poly_close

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

/-!
# Smoothness of the two finite-time averages

The derivative in the ambient label variable has a bound on the product
of a closed ball and the integration interval. The same argument applies
after every differentiation, taking values in continuous linear maps.
-/

namespace Twisted
open MeasureTheory

/-- Integrating a smooth family over a fixed finite interval preserves all
orders of differentiability. The endpoints need not be ordered. -/
theorem smooth_label_integral (a b : ℝ) (n : ℕ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × X → E} (hF : ∀ k : ℕ, ContDiff ℝ k F) :
    ContDiff ℝ n (fun x : X => ∫ t in a..b, F (t,x)) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (x : X) (t : ℝ) => F (t,x))
      ((hF 0).continuous.comp (continuous_snd.prodMk continuous_fst)) a b
  | succ n ih =>
    let D : ℝ × X → X →L[ℝ] E :=
      fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ X)
    have hD (k : ℕ) : ContDiff ℝ k D := by
      have hk := hF (k+1)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hk
      exact hk.2.2.clm_comp contDiff_const
    have hdiff (t : ℝ) (x : X) :
        HasFDerivAt (fun y => F (t,y)) (D (t,x)) x := by
      have hx := ((hF 1).differentiable (by simp) (t,x)).hasFDerivAt
      exact hx.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have h (x : X) :
        HasFDerivAt (fun y : X => ∫ t in a..b, F (t,y))
          (∫ t in a..b, D (t,x)) x := by
      obtain ⟨C,hC⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
        (isCompact_closedBall x 1)).exists_bound_of_continuousOn (hD 0).continuous.continuousOn
      have hc (y : X) : Continuous (fun t => F (t,y)) :=
        (hF 0).continuous.comp (Continuous.prodMk_left y)
      have hd : Continuous (fun t => D (t,x)) :=
        (hD 0).continuous.comp (Continuous.prodMk_left x)
      exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y t => F (t,y)) (F' := fun y t => D (t,y)) (bound := fun _ => C)
        (ε := 1) zero_lt_one
        (Filter.Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
        ((hc x).intervalIntegrable a b)
        (intervalIntegrable_iff.mp (hd.intervalIntegrable a b)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ht y hy =>
          hC (t,y) ⟨Set.uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hy⟩)
        (continuous_const.intervalIntegrable a b)
        (Filter.Eventually.of_forall fun t _ y _ => hdiff t y)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [funext fun x => (h x).fderiv]
      exact ih hD

/-- Joint smoothness on the ambient space of labels after the cutoff. -/
def SmoothTrimmed (d : Data) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
    ∀ t (q : Label), F (t,q.val) = d.trimmed t q

theorem SmoothTrimmed.continuous {d : Data} (h : SmoothTrimmed d) :
    Continuous (Function.uncurry d.trimmed) := by
  obtain ⟨F,hF,he⟩ := h
  have hx : Function.uncurry d.trimmed = fun p : ℝ × Label => F (p.1,p.2.val) :=
    funext fun p => (he p.1 p.2).symm
  rw [hx]
  exact (hF 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem SmoothTrimmed.moments {d : Data} (h : SmoothTrimmed d) :
    ∃ V : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (V i)) ∧
      ∀ i (q : Label), V i q.val = d.V i q := by
  obtain ⟨F,hF,he⟩ := h
  let G (i : Side) (p : ℝ × Atlas.X) := weight i p.1 * F p
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) := by
    have hw : ContDiff ℝ n (fun p : ℝ × Atlas.X => weight i p.1) := by
      cases i with
      | minus => exact contDiff_const.sub (contDiff_fst.div_const Real.pi)
      | plus => exact contDiff_fst.div_const Real.pi
    exact hw.mul (hF n)
  refine ⟨fun i x => ∫ t in (0 : ℝ)..Real.pi, G i (t,x),
    fun i n => smooth_label_integral 0 Real.pi n (hG i), ?_⟩
  intro i q
  unfold Data.V moment
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (fun z => weight i t * z) (he t q)

/-- Integrate along the ambient smooth extension of the spin flow. Its
restriction to the sphere gives the finite-time mean for either weight. -/
theorem SmoothTrimmed.averages {d : Data} (h : SmoothTrimmed d) (T : ℝ) :
    RegularAverages d T := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨Φ,hΦ,hp⟩ := d.b.smoothFlow
  let H (i : Side) (p : ℝ × Atlas.X) := V i (Φ p)
  have hH (i : Side) (n : ℕ) : ContDiff ℝ n (H i) := (hV i n).comp (hΦ n)
  refine ⟨fun i x => (∫ t in (-T)..T, H i (t,x)) / (2 * T),
    fun i n => (smooth_label_integral (-T) T n (hH i)).div_const (2 * T), ?_⟩
  intro i q
  unfold Data.avg timeMean
  apply congrArg (fun z : ℝ => z / (2 * T))
  apply intervalIntegral.integral_congr
  intro t _
  change V i (Φ (t,q.val)) = d.V i (d.b.φ t q)
  rw [hp, he]

/-!
# Ambient smoothness of the two correcting coefficients

Split the time kernel at its corner. For the triangular radial primitive,
write an integral from zero to a variable limit as an integral from zero
to one. This also proves smoothness at the zero limit.
-/

def SmoothField (v : FieldOnCylinder) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
    ∀ t (q : Label), F (t,q.val) = v t q

theorem SmoothTrimmed.potential {d : Data} (h : SmoothTrimmed d) {T : ℝ} (hT : 0 < T) :
    ∃ U : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (U i)) ∧
      ∀ i (q : Label), U i q.val = d.U T i q := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨Φ,hΦ,hp⟩ := d.b.smoothFlow
  let H (i : Side) (p : ℝ × Atlas.X) := V i (Φ p)
  let L (i : Side) (p : ℝ × Atlas.X) := (T + p.1) ^ 2 * H i p
  let R (i : Side) (p : ℝ × Atlas.X) := (T - p.1) ^ 2 * H i p
  have hH (i : Side) (n : ℕ) : ContDiff ℝ n (H i) := (hV i n).comp (hΦ n)
  have hL (i : Side) (n : ℕ) : ContDiff ℝ n (L i) :=
    ((contDiff_const.add contDiff_fst).pow 2).mul (hH i n)
  have hR (i : Side) (n : ℕ) : ContDiff ℝ n (R i) :=
    ((contDiff_const.sub contDiff_fst).pow 2).mul (hH i n)
  refine ⟨fun i x => -((∫ t in (-T)..(0 : ℝ), L i (t,x)) +
      (∫ t in (0 : ℝ)..T, R i (t,x))) / (4 * T),
    fun i n => ((smooth_label_integral (-T) 0 n (hL i)).add
      (smooth_label_integral 0 T n (hR i))).neg.div_const (4*T), ?_⟩
  intro i q
  let K (t : ℝ) := (T - |t|) ^ 2 * d.V i (d.b.φ t q)
  have hK : Continuous K := by
    have hk : Continuous (fun t : ℝ => (T - |t|) ^ 2 * H i (t,q.val)) :=
      ((continuous_const.sub continuous_id.abs).pow 2).mul
        ((hH i 0).continuous.comp (Continuous.prodMk_left q.val))
    simpa only [H, hp, he] using hk
  have hl : (∫ t in (-T)..(0 : ℝ), L i (t,q.val)) = ∫ t in (-T)..(0 : ℝ), K t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (neg_nonpos.mpr hT.le)] at ht
    simp only [L, H, K, hp, he, abs_of_nonpos ht.2, sub_neg_eq_add]
  have hr : (∫ t in (0 : ℝ)..T, R i (t,q.val)) = ∫ t in (0 : ℝ)..T, K t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [R, H, K, hp, he, abs_of_nonneg ht.1]
  dsimp only
  rw [hl, hr, intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable (μ := volume) (-T) 0) (hK.intervalIntegrable (μ := volume) 0 T)]
  rfl

theorem SmoothTrimmed.smoothTime {d : Data} (h : SmoothTrimmed d) {T : ℝ}
    (hT : 0 < T) (hβ : d.β = Fill.beta) : SmoothField (timeCorrection d T) := by
  obtain ⟨U,hU,he⟩ := h.potential hT
  let G (i : Side) (p : ℝ × Atlas.X) := Fill.beta i p.1 * U i p.2
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) :=
    ((Fill.beta_smooth i n).comp contDiff_fst).mul ((hU i n).comp contDiff_snd)
  refine ⟨fun p => 2 * (G .minus p + G .plus p),
    fun n => contDiff_const.mul ((hG .minus n).add (hG .plus n)), ?_⟩
  intro t q
  simp only [G, he, timeCorrection, hβ]

theorem SmoothTrimmed.smoothQ₃ {d : Data} (h : SmoothTrimmed d) (T : ℝ)
    (hβ : d.β = Fill.beta) : SmoothField (d.Q₃ T) := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨A,hA,ha⟩ := h.averages T
  obtain ⟨F,hF,hf⟩ := h
  let G (i : Side) (p : ℝ × Atlas.X) := Fill.beta i p.1 * (V i p.2 - A i p.2)
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) :=
    ((Fill.beta_smooth i n).comp contDiff_fst).mul
      (((hV i n).comp contDiff_snd).sub ((hA i n).comp contDiff_snd))
  refine ⟨fun p => F p - (G .minus p + G .plus p),
    fun n => (hF n).sub ((hG .minus n).add (hG .plus n)), ?_⟩
  intro t q
  simp only [G, hf, he, ha, Data.Q₃, hβ]

theorem scale_unit_integral (f : ℝ → ℝ) (t : ℝ) :
    t * (∫ r in (0 : ℝ)..1, f (t*r)) = ∫ y in (0 : ℝ)..t, f y := by
  by_cases ht : t = 0
  · simp [ht]
  rw [intervalIntegral.integral_comp_mul_left f ht, mul_zero, mul_one, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem SmoothTrimmed.smoothRadial {d : Data} (h : SmoothTrimmed d) {T : ℝ}
    (hβ : d.β = Fill.beta) (b : Filling d T) : SmoothField (d.radialPrimitive T b.B) := by
  obtain ⟨G,hG,hg⟩ := h.smoothQ₃ T hβ
  obtain ⟨B,hB,hb⟩ := b.smooth
  let Φ (p : ℝ × ℝ × Atlas.X) := (p.2.1 * p.1, p.2.2)
  let H (p : ℝ × ℝ × Atlas.X) := (p.2.1 - p.2.1 * p.1) * (G (Φ p) - B (Φ p))
  have hH (n : ℕ) : ContDiff ℝ n H := by
    have hx : ContDiff ℝ n (fun p : ℝ × ℝ × Atlas.X => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hΦ : ContDiff ℝ n Φ :=
      (hx.mul contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)
    exact (hx.sub (hx.mul contDiff_fst)).mul (((hG n).comp hΦ).sub ((hB n).comp hΦ))
  refine ⟨fun p => 2 * (p.1 * (∫ r in (0 : ℝ)..1, H (r,p))),
    fun n => contDiff_const.mul (contDiff_fst.mul (smooth_label_integral 0 1 n hH)), ?_⟩
  intro t q
  simp only [H, Φ, hg, hb, Data.radialPrimitive]
  exact congrArg (fun z : ℝ => 2 * z)
    (scale_unit_integral (fun y => (t-y) * (d.Q₃ T y q - b.B y q)) t)

/-!
# Quantitative control of moving planes in Sections 4 and 13

This reduction uses directional derivatives of the actual sectional-curvature
formula along segments.  The three classes of estimates are hypotheses on the
geometry.  In particular, establishing them for the proposed family is still
required.  All radii and constants in the estimates are independent of the
frame.  No sign assumption on the minimized coefficient is used here.
-/

namespace Motion

/-- On the unit interval, an upper bound on the absolute derivative
bounds the increment from the left endpoint. -/
theorem increment {F : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv F x| ≤ D)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |F x - F 0| ≤ D := by
  have h₁ : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F (deriv F y) (Set.Icc 0 1) y :=
    fun y hy => (hd y hy).hasDerivAt.hasDerivWithinAt
  have h₂ : ∀ y ∈ Set.Ico (0 : ℝ) 1, ‖deriv F y‖ ≤ D := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact hb y ⟨hy.1, hy.2.le⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' h₁ h₂ x hx
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right hD hx.2)

/-- The residual after subtracting the proposed Taylor polynomial has
zero derivatives through order two at zero.  Bound its third derivative
along the segment, before making any estimate of the residual itself. -/
structure ThirdOrder (F : ℝ → ℝ) (D : ℝ) : Prop where
  zero : F 0 = 0
  first : deriv F 0 = 0
  second : deriv (deriv F) 0 = 0
  d₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F x
  d₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv F) x
  d₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv F)) x
  bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv F)) x| ≤ D

theorem ThirdOrder.error {F : ℝ → ℝ} {D : ℝ} (h : ThirdOrder F D)
    (hD : 0 ≤ D) : |F 1| ≤ D := by
  have h₂ := increment hD h.d₂ h.bound
  simp only [h.second, sub_zero] at h₂
  have h₁ := increment hD h.d₁ h₂
  simp only [h.first, sub_zero] at h₁
  have h₀ := increment hD h.d₀ h₁ 1 ⟨zero_le_one, le_rfl⟩
  rwa [h.zero, sub_zero] at h₀

/-- The off-graph estimate needs only a positive reference margin and a
first derivative bound. -/
def Far (K : ℝ → ℝ) (ρ δ C : ℝ) : Prop :=
  δ ≤ K 0 ∧ ∀ s : ℝ, 0 < s → s < ρ →
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun x => K (x * s)) τ ∧ |deriv (fun x => K (x * s)) τ| ≤ C * s

theorem Far.estimate {K : ℝ → ℝ} {ρ δ C s : ℝ} (h : Far K ρ δ C)
    (hC : 0 ≤ C) (hs : 0 < s) (hr : s < ρ) (hs₁ : s ≤ 1)
    (hd : s * (C + 1) ≤ δ) : s ^ 2 ≤ K s := by
  have ht := h.2 s hs hr
  have hb := increment (F := fun x => K (x * s)) (mul_nonneg hC hs.le)
    (fun x hx => (ht x hx).1) (fun x hx => (ht x hx).2) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_mul, zero_mul] at hb
  linarith only [h.1, (abs_le.mp hb).1, hd, mul_le_mul_of_nonneg_left hs₁ hs.le]

end Motion

end Twisted

/-!
# Openness of the metric condition for two fixed smooth variations

Use bounded representatives in the four charts and unit tangent vectors
in the coordinate norms. The tensor transformation law transfers positivity
to all representatives. The inverse comes from the positive definite matrix.
-/

namespace Twisted.Atlas

open Filter Topology

/-- A smooth symmetric tensor, without any positivity requirement. -/
structure Variation (k : Tensor) : Prop where
  smooth : ∀ c i j, ∀ n : ℕ, ContDiff ℝ n (fun p : X => k c p i j)
  symmetry : ∀ c p i j, k c p i j = k c p j i
  transition : Compatible k

theorem IsMetric.variation {g h : Tensor} (hg : IsMetric g h) : Variation g :=
  ⟨hg.smooth, hg.symmetry, hg.transition⟩

theorem eval_family (g h k : Tensor) (s : ℝ) (c : Chart) (p u v : X) :
    eval (family g h k s) c p u v = eval g c p u v + s * eval h c p u v +
      s ^ 2 * eval k c p u v := by
  unfold eval family
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  poly_close

theorem Variation.family_tensor {g h k : Tensor}
    (h₀ : Variation g) (h₁ : Variation h) (h₂ : Variation k) (s : ℝ) :
    Variation (family g h k s) := by
  constructor
  · intro c i j n
    exact ((h₀.smooth c i j n).add (contDiff_const.mul (h₁.smooth c i j n))).add
      (contDiff_const.mul (h₂.smooth c i j n))
  · intro c p i j
    unfold family
    rw [h₀.symmetry c p i j, h₁.symmetry c p i j, h₂.symmetry c p i j]
  · constructor
    · intro a b p hz u v
      rw [eval_family, eval_family, h₀.transition.1 a b p hz u v,
        h₁.transition.1 a b p hz u v, h₂.transition.1 a b p hz u v]
    · intro a b p hw u v
      rw [eval_family, eval_family, h₀.transition.2 a b p hw u v,
        h₁.transition.2 a b p hw u v, h₂.transition.2 a b p hw u v]

theorem Variation.toMetric {g : Tensor} (h : Variation g)
    (hp : ∀ c p u, u ≠ 0 → 0 < eval g c p u u) :
    IsMetric g (inverseField g) := by
  refine ⟨h.smooth, h.symmetry, hp, h.transition, ?_⟩
  intro c p i j
  have hpd : (matrixAt g c p).PosDef := by
    constructor
    · unfold Matrix.IsHermitian
      apply Matrix.ext
      intro a b
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact h.symmetry c p b a
    · intro u hu
      have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
          eval g c p u u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
        unfold eval
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro b _
        change u a * (g c p a b * u b) = g c p a b * u a * u b
        ring
      rw [he]
      exact hp c p u hu
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  have he := congrArg (fun A : Matrix I4 I4 ℝ => A i j) hi
  change (matrixAt g c p * (matrixAt g c p)⁻¹) i j = (1 : Matrix I4 I4 ℝ) i j at he
  rw [Matrix.mul_apply, Matrix.one_apply] at he
  exact he

theorem Variation.continuous_eval {g : Tensor} (h : Variation g) (c : Chart) :
    Continuous (fun x : X × X => eval g c x.1 x.2 x.2) := by
  unfold eval
  refine continuous_finset_sum _ ?_
  intro i _
  refine continuous_finset_sum _ ?_
  intro j _
  exact (((h.smooth c i j 0).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).mul ((continuous_apply j).comp continuous_snd)

set_option maxHeartbeats 2000000 in
private theorem metric_chart_tube {g inv h k : Tensor}
    (h₀ : IsMetric g inv) (h₁ : Variation h) (h₂ : Variation k) (c : Chart) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ Metric.closedBall (0 : X) 1, ∀ u ∈ Metric.sphere (0 : X) 1,
      0 < eval (family g h k s) c p u u := by
  let W := {x : ℝ × X × X | 0 < eval (family g h k x.1) c x.2.1 x.2.2 x.2.2}
  have ho : IsOpen W := by
    unfold W
    simp only [eval_family]
    refine isOpen_lt continuous_const ?_
    exact ((h₀.variation.continuous_eval c).comp continuous_snd |>.add
      (continuous_fst.mul ((h₁.continuous_eval c).comp continuous_snd))).add
      ((continuous_fst.pow 2).mul ((h₂.continuous_eval c).comp continuous_snd))
  let K := Metric.closedBall (0 : X) 1 ×ˢ Metric.sphere (0 : X) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,p,u⟩ ⟨hs, _, hu⟩
    change s = 0 at hs
    subst s
    have hn : u ≠ 0 := by
      intro e
      change u ∈ Metric.sphere (0 : X) 1 at hu
      simp [e] at hu
    change 0 < eval (family g h k 0) c p u u
    simpa only [eval_family, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero] using
      h₀.definite c p u hn
  obtain ⟨U,V,hU,_,h0,hK,ht⟩ := generalized_tube_lemma isCompact_singleton hc ho hsub
  filter_upwards [hU.mem_nhds (h0 (Set.mem_singleton 0))]
  intro s hs p hp u hu
  exact ht (show (s,p,u) ∈ U ×ˢ V from ⟨hs, hK ⟨hp, hu⟩⟩)

theorem Compatible.positive_of_unit {g : Tensor} (hg : Compatible g)
    (hp : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 →
      ∀ u ∈ Metric.sphere (0 : X) 1, 0 < eval g c p u u) :
    ∀ c p u, u ≠ 0 → 0 < eval g c p u u := by
  intro c p u hu
  obtain ⟨d, q, h, hq⟩ := bounded_representative c p
  obtain ⟨ho, rfl⟩ := samePoint_iff_change.mp h
  rw [hg.on_overlap ho]
  let v := fderiv ℝ (chartChange c d) p u
  have hv : v ≠ 0 := by
    intro hzero
    exact hu ((chartChange_derivative_bijective ho).1 (hzero.trans (map_zero _).symm))
  let a : ℝ := ‖v‖⁻¹
  have hn : a • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have hpos := hp d _ hq _ hn
  have he : eval g d (chartChange c d p) (a • v) (a • v) =
      a ^ 2 * eval g d (chartChange c d p) v v := by
    unfold eval
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    poly_close
  rw [he] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg a)

/-- A uniform two-sided time interval works for the entire twisted bundle. -/
theorem IsMetric.open_family {g inv h k : Tensor}
    (h₀ : IsMetric g inv) (h₁ : Variation h) (h₂ : Variation k) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, |s| < radius →
      IsMetric (family g h k s) (inverseField (family g h k s)) := by
  have hall : ∀ᶠ s : ℝ in 𝓝 0, ∀ c p, p ∈ Metric.closedBall (0 : X) 1 →
      ∀ u ∈ Metric.sphere (0 : X) 1, 0 < eval (family g h k s) c p u u :=
    eventually_all.mpr (metric_chart_tube h₀ h₁ h₂)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨r, hr, ?_⟩
  intro s hs
  have ht := h₀.variation.family_tensor h₁ h₂ s
  have hm : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hs
  exact ht.toMetric (ht.transition.positive_of_unit (hb hm))

end Twisted.Atlas

/-!
# Extending the cutoff source from the regular cylinder

Smoothness on the cylinder is a within-set condition. Radial projection
gives the extension near the unit sphere. Two cutoffs remove the singular
set of this projection and the ends of the cylinder.
-/

namespace Twisted
open Filter
open scoped Topology

namespace LabelExtension

def square (x : Atlas.X) : ℝ := ∑ i, x i ^ 2

def regularLabels : Set (ℝ × Atlas.X) := {p | regular p.1 ∧ square p.2 = 1}

def onLabel (v : FieldOnCylinder) (p : ℝ × Atlas.X) : ℝ :=
  if h : square p.2 = 1 then v p.1 ⟨p.2, h⟩ else 0

theorem onLabel_eq (v : FieldOnCylinder) (t : ℝ) (q : Label) :
    onLabel v (t,q.val) = v t q := by
  unfold onLabel
  rw [dif_pos (show square (t,q.val).2 = 1 from q.property)]

def project (p : ℝ × Atlas.X) : ℝ × Atlas.X :=
  (p.1, (Real.sqrt (square p.2))⁻¹ • p.2)

theorem project_eq (t : ℝ) (q : Label) : project (t,q.val) = (t,q.val) := by
  have hq : square q.val = 1 := q.property
  simp [project, hq]

theorem square_smooth (n : ℕ) : ContDiff ℝ n square := by
  exact ContDiff.sum (f := fun (i : Fin 4) (x : Atlas.X) => x i ^ 2)
    fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem project_smooth (n : ℕ) (p : ℝ × Atlas.X) (hp : 0 < square p.2) :
    ContDiffAt ℝ n project p := by
  have h : ContDiffAt ℝ n (fun y : ℝ × Atlas.X => square y.2) p :=
    ((square_smooth n).comp contDiff_snd).contDiffAt
  exact contDiffAt_fst.prodMk
    (((h.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul contDiffAt_snd)

theorem project_mem {p : ℝ × Atlas.X} (ht : regular p.1) (hp : 0 < square p.2) :
    project p ∈ regularLabels := by
  refine ⟨ht, ?_⟩
  change (∑ i, ((Real.sqrt (square p.2))⁻¹ • p.2 : Atlas.X) i ^ 2) = 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change (Real.sqrt (square p.2))⁻¹ ^ 2 * square p.2 = 1
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem project_nhds {p : ℝ × Atlas.X} (ht : regular p.1) (hp : 0 < square p.2) :
    project ⁻¹' regularLabels ∈ 𝓝 p := by
  have hs : Continuous (fun x : ℝ × Atlas.X => square x.2) :=
    (square_smooth 0).continuous.comp continuous_snd
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2),
    hs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with y hy hz
  exact project_mem hy hz

def shell : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

theorem shell_one : shell 1 = 1 :=
  shell.one_of_mem_closedBall (Metric.mem_closedBall_self shell.rIn_pos.le)

theorem shell_vanish {p : ℝ × Atlas.X} (hp : ¬ 0 < square p.2) :
    ∀ᶠ y : ℝ × Atlas.X in 𝓝 p, shell (square y.2) = 0 := by
  have hs : Continuous (fun x : ℝ × Atlas.X => square x.2) :=
    (square_smooth 0).continuous.comp continuous_snd
  have h : square p.2 < 1/2 := by linarith
  filter_upwards [hs.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with y hy
  change square y.2 < 1/2 at hy
  apply shell.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |square y.2 - 1|
  exact (by linarith : 1/2 ≤ -(square y.2 - 1)).trans (neg_le_abs _)

theorem cut_vanish {d : Data} (hc : CutoffData d) {p : ℝ × Atlas.X} (ht : ¬ regular p.1) :
    ∀ᶠ y : ℝ × Atlas.X in 𝓝 p, d.cut y.1 = 0 := by
  obtain ⟨a,ha,he⟩ := hc.vanish
  by_cases h : 0 < p.1
  · have hu : Real.pi-a < p.1 :=
      (sub_lt_self _ ha).trans_le (not_lt.mp (fun h' => ht ⟨h,h'⟩))
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu)] with y hy
    exact he y.1 (Or.inr hy)
  · have hl := (not_lt.mp h).trans_lt ha
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hl)] with y hy
    exact he y.1 (Or.inl hy)

end LabelExtension

open LabelExtension

/-- Only the values and smoothness on (0,π) × S³ are required. -/
def RegularSource (d : Data) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₂) regularLabels

theorem RegularSource.trimmed {d : Data} (h : RegularSource d) (hc : CutoffData d) :
    SmoothTrimmed d := by
  let F (p : ℝ × Atlas.X) := d.cut p.1 * shell (square p.2) * onLabel d.Q₂ (project p)
  refine ⟨F, ?_, ?_⟩
  · intro n
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases ht : regular p.1
    · by_cases hp : 0 < square p.2
      · have hpr : ContDiffAt ℝ n (onLabel d.Q₂ ∘ project) p :=
          ((h n _ (project_mem ht hp)).comp p (project_smooth n p hp).contDiffWithinAt
            (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
        have hb : ContDiff ℝ n (fun x => shell (square x)) :=
          shell.contDiff.comp (square_smooth n)
        exact (((hc.smooth n).comp contDiff_fst).contDiffAt.mul
          (hb.comp contDiff_snd).contDiffAt).mul hpr
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [shell_vanish hp] with y hy
        simp only [F, hy, mul_zero, zero_mul]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [cut_vanish hc ht] with y hy
      simp only [F, hy, zero_mul]
  · intro t q
    have hq : square q.val = 1 := q.property
    simp only [F, project_eq, hq, shell_one, mul_one, onLabel_eq, Data.trimmed]

end Twisted

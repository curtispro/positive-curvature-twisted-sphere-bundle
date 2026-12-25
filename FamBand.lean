import Section10
import Twisted.BandBridge

/-!
# Time averages of the resonant northern modes

On the developed annulus a turn at time zero has
cos θ = √(1-m²) cos (2t/a₀). We use an explicit periodic time
parametrization. On the southern half the argument of the profile is
clamped to 1, where it vanishes. No regularity of the inverse time at
the two endpoints is required for the change of variables.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Resonant
open Set MeasureTheory Background BandRealization
open scoped ContDiff

variable {n : ℕ} {m y σ b a : ℝ}

def period (n : ℕ) : ℝ := Real.pi * ratio n

theorem ratio_pos (hn : 1 ≤ n) : 0 < ratio n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem period_pos (hn : 1 ≤ n) : 0 < period n := mul_pos Real.pi_pos (ratio_pos hn)

private lemma sqgap (hm : 0 < m) (hu : m < 1) : 0 < 1 - m^2 := by nlinarith

def clockArg (m y : ℝ) : ℝ := Real.sqrt (1-y^2) / Real.sqrt (1-m^2)

def clock (n : ℕ) (m y : ℝ) : ℝ := ratio n / 2 * Real.arccos (clockArg m y)

def timeDensity (n : ℕ) (m y : ℝ) : ℝ :=
  ratio n * y / (2 * Real.sqrt (1-y^2) * Real.sqrt (y^2-m^2))

theorem clock_first (hm : 0 < m) (hu : m < 1) :
    clock n m m = 0 := by
  simp [clock, clockArg, (Real.sqrt_pos.mpr (sqgap hm hu)).ne']

theorem clock_last : clock n m 1 = period n / 4 := by
  simp [clock, clockArg, period, Real.arccos_zero]
  ring

theorem clockArg_sq (hm : 0 < m) (h : m < y) (hy : y < 1) :
    1 - clockArg m y ^ 2 = (y^2 - m^2) / (1-m^2) := by
  rw [clockArg, div_pow, Real.sq_sqrt (sqgap (hm.trans h) hy).le,
    Real.sq_sqrt (sqgap hm (h.trans hy)).le,
    one_sub_div (sqgap hm (h.trans hy)).ne']
  ring

theorem clock_deriv (hm : 0 < m) (h : m < y) (hy : y < 1) :
    HasDerivAt (clock n m) (timeDensity n m y) y := by
  have ha := sqgap (hm.trans h) hy
  have hb := sqgap hm (h.trans hy)
  have hc : 0 < y^2 - m^2 := by nlinarith
  have he := clockArg_sq hm h hy
  have ht : 0 < 1 - clockArg m y ^ 2 := he.symm ▸ div_pos hc hb
  have h₁ : clockArg m y ≠ -1 := by intro he'; rw [he'] at ht; norm_num at ht
  have h₂ : clockArg m y ≠ 1 := by intro he'; rw [he'] at ht; norm_num at ht
  have hd := ((((hasDerivAt_id' y).pow 2).const_sub 1).sqrt ha.ne').div_const (Real.sqrt (1-m^2))
  change HasDerivAt (clockArg m) _ y at hd
  apply (((Real.hasDerivAt_arccos h₁ h₂).comp y hd).const_mul (ratio n / 2)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [he, Real.sqrt_div hc.le]
  have hA := Real.sqrt_pos.mpr ha
  have hB := Real.sqrt_pos.mpr hb
  have hC := Real.sqrt_pos.mpr hc
  unfold timeDensity
  field_simp

theorem clock_integral (hn : 1 ≤ n) (hm : 0 < m) (hu : m < 1) (g : ℝ → ℂ) :
    (∫ t in (0:ℝ)..period n / 4, g t) =
      ∫ y in Ioo m 1, timeDensity n m y • g (clock n m y) := by
  have hcont : ContinuousOn (clock n m) (Icc m 1) := by
    unfold clock clockArg
    fun_prop
  have hmono : StrictMonoOn (clock n m) (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc m 1) hcont
    rw [interior_Icc]
    intro y hy
    rw [(clock_deriv hm hy.1 hy.2).deriv]
    have h₀ := ratio_pos hn
    have h₁ := hm.trans hy.1
    have h₂ := sqgap h₁ hy.2
    have h₃ : 0 < y^2 - m^2 := by nlinarith [hy.1]
    unfold timeDensity
    positivity
  have him : clock n m '' Ioo m 1 = Ioo (clock n m m) (clock n m 1) :=
    Subset.antisymm hmono.image_Ioo_subset (intermediate_value_Ioo hu.le hcont)
  rw [clock_first hm hu, clock_last] at him
  rw [intervalIntegral.integral_of_le (by have := period_pos hn; positivity),
    integral_Ioc_eq_integral_Ioo, ← him]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun y hy => (clock_deriv hm hy.1 hy.2).hasDerivWithinAt)
    (hmono.monotoneOn.mono Ioo_subset_Icc_self) g

/-- The nonnegative northern part of cos θ divided by √(1-m²). -/
def north (n : ℕ) (t : ℝ) : ℝ := max (Real.cos (2*t/ratio n)) 0

def latitude (n : ℕ) (m t : ℝ) : ℝ :=
  Real.sqrt (1-(1-m^2) * north n t ^ 2)

theorem latitude_min (hm : 0 < m) (hu : m < 1) (n : ℕ) (t : ℝ) :
    m ≤ latitude n m t := by
  have h : north n t ^ 2 ≤ 1 := by
    unfold north
    rcases le_total (Real.cos (2*t/ratio n)) 0 with h|h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]; exact Real.cos_sq_le_one _
  rw [latitude, Real.le_sqrt hm.le (by nlinarith [sqgap hm hu])]
  nlinarith [sqgap hm hu]

theorem clock_angle (hn : 1 ≤ n) (m y : ℝ) :
    2 * clock n m y / ratio n = Real.arccos (clockArg m y) := by
  have := ratio_pos hn
  unfold clock
  field_simp

theorem clock_lat (hn : 1 ≤ n) (hm : 0 < m) (h : m < y) (hy : y < 1) :
    latitude n m (clock n m y) = y := by
  have hb := sqgap hm (h.trans hy)
  have hc : 0 < y^2 - m^2 := by nlinarith
  have ht : 0 < 1 - clockArg m y ^ 2 := (clockArg_sq hm h hy).symm ▸ div_pos hc hb
  have hp : 0 ≤ clockArg m y := by unfold clockArg; positivity
  rw [latitude, north, clock_angle hn, Real.cos_arccos (by linarith) (by nlinarith),
    max_eq_left hp]
  have he : 1 - (1-m^2) * clockArg m y ^ 2 = y^2 := by
    have he := (eq_div_iff hb.ne').mp (clockArg_sq hm h hy)
    nlinarith
  rw [he, Real.sqrt_sq (hm.trans h).le]


/-- Phase relative to the northern turn on the outgoing passage. The
arccosine of the longitude argument is the developed longitude increment.
Its integral formula is proved in `mode_at_pair`. -/
def phase (n : ℕ) (σ m y : ℝ) : ℝ :=
  σ * (n * Real.arccos (Longitude.argument m y)) - Real.arccos (m/y) / 2

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

def passageValue (n : ℕ) (σ m : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  wave (phase n σ m (latitude n m t)) * f (latitude n m t)

/-- The coefficient relative to the turning longitude. Its argument
on the returning passage is the negative of the outgoing argument. -/
def mode (n : ℕ) (σ m : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ Real.sin (2*t/ratio n)
  then passageValue n σ m f t
  else wave (-phase n σ m (latitude n m t)) * f (latitude n m t)

variable {f : ℝ → ℂ}

theorem mode_periodic (hn : 1 ≤ n) (σ m : ℝ) (f : ℝ → ℂ) :
    Function.Periodic (mode n σ m f) (period n) := by
  intro t
  have h : 2 * (t + period n) / ratio n = 2*t/ratio n + 2*Real.pi := by
    have := ratio_pos hn
    unfold period
    field_simp
  simp only [mode, passageValue, latitude, north, h, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem mode_continuous (hm : 0 < m) (hu : m < 1) (hf : Continuous f)
    (hz : f 1 = 0) (n : ℕ) (σ : ℝ) : Continuous (mode n σ m f) := by
  have hc : Continuous (latitude n m) := by unfold latitude north; fun_prop
  have hpos (t : ℝ) : 0 < latitude n m t := hm.trans_le (latitude_min hm hu n t)
  have hp : Continuous (fun t => phase n σ m (latitude n m t)) := by
    have ha : Continuous (fun t => Longitude.argument m (latitude n m t)) := by
      unfold Longitude.argument
      exact (continuous_const.mul (by fun_prop)).div (hc.mul continuous_const)
        (fun t => (mul_pos (hpos t) (Real.sqrt_pos.mpr (sqgap hm hu))).ne')
    have hb := (continuous_const (y := m)).div hc (fun t => (hpos t).ne')
    exact (continuous_const.mul (continuous_const.mul (Real.continuous_arccos.comp ha))).sub
      ((Real.continuous_arccos.comp hb).div_const _)
  have hw : Continuous wave := by unfold wave; fun_prop
  unfold mode passageValue
  apply Continuous.if_le ((hw.comp hp).mul (hf.comp hc)) ((hw.comp hp.neg).mul (hf.comp hc))
    continuous_const (by fun_prop)
  intro t ht
  simp only [Function.comp_apply]
  have he := Real.sin_sq_add_cos_sq (2*t/ratio n)
  rw [← ht] at he
  rcases le_total (Real.cos (2*t/ratio n)) 0 with h|h
  · have hlat : latitude n m t = 1 := by simp [latitude, north, max_eq_right h]
    simp [hlat, hz]
  · have hlat : latitude n m t = m := by
      rw [latitude, north, max_eq_left h, show Real.cos (2*t/ratio n)^2 = 1 by linarith,
        mul_one, sub_sub_cancel, Real.sqrt_sq hm.le]
    have harg : Longitude.argument m m = 1 :=
      div_self (mul_pos hm (Real.sqrt_pos.mpr (sqgap hm hu))).ne'
    simp [hlat, phase, harg, hm.ne']

theorem mode_at_pair (hn : 1 ≤ n) (hm : 0 < m) (h : m < y) (hy : y < 1)
    (σ : ℝ) (f : ℝ → ℂ) :
    mode n σ m f (clock n m y) + mode n σ m f (-clock n m y) =
      (2 * Real.cos (σ * (frequency n * Longitude.increment n m y) -
        Real.arccos (m/y) / 2)) • f y := by
  have hsin : 0 < Real.sin (2*clock n m y/ratio n) := by
    rw [clock_angle hn, Real.sin_arccos, clockArg_sq hm h hy]
    exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (sqgap hm (h.trans hy)))
  have he : 2 * -clock n m y / ratio n = -(2 * clock n m y / ratio n) := by ring
  have hlat : latitude n m (-clock n m y) = y := by
    simp only [latitude,north,he,Real.cos_neg]
    exact clock_lat hn hm h hy
  rw [mode, if_pos hsin.le, passageValue, mode, he, Real.sin_neg, if_neg (by linarith),
    hlat, clock_lat hn hm h hy, ← add_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
    Longitude.increment_eq hm h.le hy hn]
  simp only [wave, Complex.ofReal_neg]
  rfl

theorem mode_density (hn : 1 ≤ n) (hm : 0 < m) (h : m < y) (hy : y < 1)
    (σ : ℝ) (f : ℝ → ℂ) :
    timeDensity n m y • (mode n σ m f (clock n m y) + mode n σ m f (-clock n m y)) =
      period n • (Abel.root (y-m) • (Longitude.passage n σ m y • f y)) := by
  rw [mode_at_pair hn hm h hy, smul_smul, smul_smul, smul_smul]
  congr 1
  have hy₀ := hm.trans h
  have h₁ := Real.sqrt_pos.mpr (sqgap hy₀ hy)
  have h₂ := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have h₃ := Real.sqrt_pos.mpr (add_pos hy₀ hm)
  rw [timeDensity, show y^2 - m^2 = (y-m)*(y+m) by ring,
    Real.sqrt_mul (sub_nonneg.mpr h.le), period, Abel.root, Longitude.passage]
  have := Real.pi_pos
  field_simp


private theorem supported_zero (hs : tsupport f ⊆ Ioo a b) (h : b ≤ y) : f y = 0 := by
  by_contra hh
  exact h.not_gt (hs (subset_tsupport f hh)).2

theorem turn_integral (hn : 1 ≤ n) (hm : 0 < m) (hmb : m ≤ b) (hb : b < 1)
    (hs : tsupport f ⊆ Ioo a b) (σ : ℝ) :
    (∫ t in (0:ℝ)..period n / 4, mode n σ m f t + mode n σ m f (-t)) =
      period n • Abel.transform b (fun y => Longitude.passage n σ m y • f y) m := by
  let k := fun y => Abel.root (y-m) • (Longitude.passage n σ m y • f y)
  have hcut : (∫ y in Ioo m 1, k y) = ∫ y in Ioo m b, k y := by
    have he := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (Ioo m 1)) (s := Iio b) (f := k)
      (fun y hy => by
        have hz := supported_zero hs (not_lt.mp hy)
        simp [k,hz])
    have hset : Iio b ∩ Ioo m 1 = Ioo m b := by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hb⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iio, hset] at he
    exact he.symm
  rw [clock_integral hn hm (hmb.trans_lt hb), Abel.transform,
    intervalIntegral.integral_of_le hmb, integral_Ioc_eq_integral_Ioo, ← hcut,
    ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun y hy => mode_density hn hm hy.1 hy.2 σ f

theorem south_pair (hn : 1 ≤ n) (hz : f 1 = 0) (m σ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (period n / 4) (period n / 2)) :
    mode n σ m f t + mode n σ m f (-t) = 0 := by
  have h₁ := ht.1
  have h₂ := ht.2
  unfold period at h₁ h₂
  have hc : Real.cos (2*t/ratio n) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ (ratio_pos hn)]; linarith
    · rw [div_le_iff₀ (ratio_pos hn)]
      nlinarith [mul_pos Real.pi_pos (ratio_pos hn)]
  have he : 2 * -t / ratio n = -(2*t/ratio n) := by ring
  simp only [mode, passageValue, latitude, north, he, Real.cos_neg, max_eq_right hc]
  simp [hz]

theorem period_integral (hn : 1 ≤ n) (hm : 0 < m) (hmb : m ≤ b) (hb : b < 1)
    (hf : Continuous f) (hs : tsupport f ⊆ Ioo a b) (σ : ℝ) :
    (∫ t in (0:ℝ)..period n, mode n σ m f t) =
      period n • Abel.transform b (fun y => Longitude.passage n σ m y • f y) m := by
  let g := mode n σ m f
  let T := period n
  have hz := supported_zero hs hb.le
  have hc : Continuous g := mode_continuous hm (hmb.trans_lt hb) hf hz n σ
  have hi (x y : ℝ) := hc.intervalIntegrable (μ := volume) x y
  have negc : Continuous (fun t => g (-t)) := hc.comp continuous_id.neg
  have hip (x y : ℝ) := (hc.add negc).intervalIntegrable (μ := volume) x y
  have hp := (mode_periodic hn σ m f).intervalIntegral_add_eq 0 (-(T/2))
  rw [zero_add, show -(T/2) + period n = T/2 by dsimp [T]; ring] at hp
  rw [hp]
  have he : (∫ t in -(T/2)..T/2, g t) =
      ∫ t in (0:ℝ)..T/2, g t + g (-t) := by
    rw [intervalIntegral.integral_add (hi _ _) (negc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg, neg_zero, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hz' : (∫ t in T/4..T/2, g t + g (-t)) = 0 := by
    have he : (∫ t in T/4..T/2, g t + g (-t)) = ∫ _t in T/4..T/2, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by have hp : 0 < T := period_pos hn; linarith)]
      exact fun t ht => south_pair hn hz m σ ht
    rw [he]; simp
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals (hip 0 (T/4)) (hip (T/4) (T/2)),
    hz', add_zero]
  exact turn_integral hn hm hmb hb hs σ


/-- A complex mean over one oscillation, before changing the normal frame. -/
structure Mean (n : ℕ) (g : ℝ → ℂ) (z : ℂ) : Prop where
  continuous : Continuous g
  periodic : Function.Periodic g (period n)
  integral : (∫ t in (0:ℝ)..period n, g t) = period n • z

namespace Mean

variable {g : ℝ → ℂ} {z w : ℂ}

theorem of_mode (hn : 1 ≤ n) (hm : 0 < m) (hmb : m ≤ b) (hb : b < 1)
    (hf : Continuous f) (hs : tsupport f ⊆ Ioo a b) (σ : ℝ) :
    Mean n (mode n σ m f) (Abel.transform b (fun y => Longitude.passage n σ m y • f y) m) :=
  ⟨mode_continuous hm (hmb.trans_lt hb) hf (supported_zero hs hb.le) _ _,
   mode_periodic hn σ m f,period_integral hn hm hmb hb hf hs σ⟩

theorem of_miss (hm : 0 < m) (hu : m < 1) (hbm : b ≤ m)
    (hs : tsupport f ⊆ Ioo a b) (n : ℕ) (σ : ℝ) :
    Mean n (mode n σ m f) 0 := by
  have he : mode n σ m f = fun _ => 0 := by
    ext t
    all_goals simp [mode, passageValue, supported_zero hs (hbm.trans (latitude_min hm hu n t))]
  rw [he]
  exact ⟨continuous_const,fun _ => rfl,by simp⟩

theorem add (hf : Mean n f z) (hg : Mean n g w) :
    Mean n (fun t => f t + g t) (z+w) := by
  refine ⟨hf.continuous.add hg.continuous, fun t => by rw [hf.periodic t,hg.periodic t], ?_⟩
  rw [intervalIntegral.integral_add (hf.continuous.intervalIntegrable _ _)
    (hg.continuous.intervalIntegrable _ _),hf.integral,hg.integral,smul_add]

theorem mul (hf : Mean n f z) (c : ℂ) :
    Mean n (fun t => c * f t) (c*z) := by
  refine ⟨continuous_const.mul hf.continuous,fun t => by rw [hf.periodic t],?_⟩
  rw [intervalIntegral.integral_const_mul,hf.integral,mul_smul_comm]

theorem shift (hf : Mean n f z) (s : ℝ) :
    Mean n (fun t => f (s+t)) z := by
  refine ⟨hf.continuous.comp (continuous_const.add continuous_id),
    fun t => by rw [← add_assoc, hf.periodic _],?_⟩
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    hf.periodic.intervalIntegral_add_eq s 0,zero_add,hf.integral]

theorem reverse (hf : Mean n f z) (s : ℝ) :
    Mean n (fun t => -Complex.I * f (s-t)) (-Complex.I * z) := by
  have h : Mean n (fun t => f (s-t)) z := by
    refine ⟨hf.continuous.comp (continuous_const.sub continuous_id),
      fun t => by rw [← sub_sub, hf.periodic.sub_eq _],?_⟩
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    have hi := hf.periodic.intervalIntegral_add_eq (s-period n) 0
    rwa [sub_add_cancel,zero_add,hf.integral] at hi
  exact h.mul _

theorem project (hf : Mean n f z) (hn : 1 ≤ n) (L : ℂ →L[ℝ] ℝ) :
    PeriodMean n (fun t => L (f t)) (L z) := by
  let k : ℤ := 2*n-1
  have hk : k • period n = 2 * blockTime n := by
    have he : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hd : 2 * (n:ℝ) - 1 ≠ 0 := by linarith
    rw [zsmul_eq_mul, period, blockTime, ratio]
    dsimp only [k]
    push_cast
    field_simp
  refine ⟨L.continuous.comp hf.continuous,?_⟩
  rw [L.intervalIntegral_comp_comm (hf.continuous.intervalIntegrable _ _)]
  have hi := hf.periodic.intervalIntegral_add_zsmul_eq k 0
    (fun x y => hf.continuous.intervalIntegrable x y)
  rw [zero_add,zero_add,hf.integral,← smul_assoc,hk] at hi
  rw [hi,map_smul,smul_eq_mul]

theorem poles (hf : Mean n f z) (hn : 1 ≤ n) (i : Side) (A : Angular)
    (hx : z.re = componentX A i) (hy : z.im = componentY A i) :
    PoleData i A (fun t => rotated A i (f t).re (f t).im) := by
  exact PoleData.resonant hn
    (show PeriodMean n (fun t => (f t).re) (componentX A i) from
      hx ▸ hf.project hn Complex.reCLM)
    (show PeriodMean n (fun t => (f t).im) (componentY A i) from
      hy ▸ hf.project hn Complex.imCLM)
    (fun _ => rfl)
end Mean

end Twisted.Resonant
end


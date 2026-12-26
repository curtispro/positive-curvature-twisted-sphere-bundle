import FamTransfer
import Section10

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-!
# Time averages of the resonant northern modes

On the developed annulus a turn at time zero has
cos θ = √(1-m²) cos (2t/a₀). We use an explicit periodic time
parametrization. On the southern half the argument of the profile is
clamped to 1, where it vanishes. No regularity of the inverse time at
the two endpoints is required for the change of variables.
-/
namespace Twisted.Resonant
open Set MeasureTheory Background BandRealization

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
    clock n m m = 0 := by simp [clock, clockArg, (Real.sqrt_pos.mpr (sqgap hm hu)).ne']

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
  have he : 2 * -clock n m y / ratio n = -(2 * clock n m y / ratio n) := by poly_close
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
  rw [timeDensity, show y^2 - m^2 = (y-m)*(y+m) by poly_close,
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
  have he : 2 * -t / ratio n = -(2*t/ratio n) := by poly_close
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
  rw [zero_add, show -(T/2) + period n = T/2 by dsimp [T]; poly_close] at hp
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

/-!
# Both pole prescriptions on the resonant bands

The profiles chosen here are simultaneous for all Clairaut levels and
turning longitudes. The westward signal is the quarter turn of the
time-reversed eastward signal.
-/
namespace Twisted.Resonant
open Schedule BandRealization Set

variable {n : ℕ} {m u δ : ℝ} {p : Choice}

def coefficient (p : Choice) : Side → Bool → ℂ
  | .minus, true => 1
  | .minus, false => 0
  | .plus, true => -1
  | .plus, false => Complex.I * p.f.k

def target (p : Choice) (δ : ℝ) (i : Side) (e : Bool) (m : ℝ) : ℂ :=
  coefficient p i e * (cutoff δ m : ℂ)

def signal (n : ℕ) (f : Side → Bool → ℝ → ℂ) (i : Side) (m ζ t : ℝ) : ℂ :=
  wave ζ * mode n 1 m (f i true) t + wave (-ζ) * mode n (-1) m (f i false) t

theorem wave_eq (x : ℝ) : wave x = Real.cos x + Complex.I * Real.sin x :=
  Level8.phase_formula x

def prescribed (p : Choice) (δ : ℝ) (i : Side) (m ζ : ℝ) : ℂ :=
  wave ζ * target p δ i true m + wave (-ζ) * target p δ i false m

/-- The two real components transform together under reversal. -/
theorem east_components (p : Choice) (δ : ℝ) (i : Side) (hm : 0 < m) (ζ : ℝ) :
    (prescribed p δ i m ζ).re = componentX (p.angular δ m ζ) i ∧
    (prescribed p δ i m ζ).im = componentY (p.angular δ m ζ) i := by
  cases i <;>
    simp [prescribed, target, coefficient, wave_eq, Complex.cos_ofReal_re, Complex.sin_ofReal_re, componentX, componentY,
      Choice.angular, Choice.orient, abs_of_pos hm,hm.not_gt]
  all_goals constructor <;> poly_close

theorem west_components (p : Choice) (δ : ℝ) (i : Side) (hm : 0 < m) (ζ : ℝ) :
    (-Complex.I * prescribed p δ i m ζ).re =
        componentX (p.angular δ (-m) (ζ-Real.pi/2)) i ∧
    (-Complex.I * prescribed p δ i m ζ).im =
        componentY (p.angular δ (-m) (ζ-Real.pi/2)) i := by
  have h := east_components p δ i hm ζ
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.mul_im, h.1,h.2]
  cases i <;> simp [componentX,componentY,Choice.angular, Choice.orient, abs_of_pos hm,
    hm,hm.not_gt,Schedule.reverse,Real.cos_sub,Real.sin_sub]
  poly_close

/-- These fields include the time-domain mean on the entire resonant
annulus. The existence proof uses the Abel inversion for each sign. -/
structure Profiles (n : ℕ) (p : Choice) (δ u : ℝ) where
  f : Side → Bool → ℝ → ℂ
  smooth : ∀ i e, ContDiff ℝ ∞ (f i e)
  compact : ∀ i e, HasCompactSupport (f i e)
  support : ∀ i e, tsupport (f i e) ⊆ Ioo (u/2) (1-δ/4)
  average : ∀ i m ζ, u ≤ m → m ≤ 1 →
    Mean n (signal n f i m ζ) (prescribed p δ i m ζ)

theorem profiles_exist (hn : 1 ≤ n) (p : Choice) (hu : 0 < u) (hud : u ≤ δ/2)
    (hd : δ < 1/2) : Nonempty (Profiles n p δ u) := by
  have hd₀ : 0 < δ := by linarith
  let b := 1-δ/4
  let d := 1-δ/2
  let a := u/2
  have ha : 0 < a := by unfold a; linarith
  have hau : a < u := by unfold a; linarith
  have hud' : u < d := by unfold d; linarith
  have hdb : d < b := by unfold b d; linarith
  have hb : b < 1 := by unfold b; linarith
  have hc (i : Side) (e : Bool) : ContDiffOn ℝ ∞ (target p δ i e) (Icc a b) := by
    unfold target
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cutoff_smooth δ))).contDiffOn
  have hz (i : Side) (e : Bool) : EqOn (target p δ i e) 0 (Icc d b) := by
    intro m hm
    simp [target,cutoff_right hd₀ hm.1]
  choose f hf using fun i => Longitude.both_signs ha hau hud' hdb hb hn (hc i) (hz i)
  refine ⟨f,fun i e => (hf i e).1,fun i e => (hf i e).2.1,
    fun i e => (hf i e).2.2.1,?_⟩
  intro i m ζ hl hr
  have hm := hu.trans_le hl
  have one (e : Bool) :
      Mean n (mode n (if e then 1 else -1) m (f i e)) (target p δ i e m) := by
    rcases hf i e with ⟨hc',_,hs,he⟩
    rcases le_total m b with he₁|he₁
    · rw [← he m ⟨hl,he₁⟩]
      exact Mean.of_mode hn hm he₁ hb hc'.continuous hs _
    · have hzero : target p δ i e m = 0 := by
        simp [target,cutoff_right hd₀ (hdb.le.trans he₁)]
      rw [hzero]
      rcases hr.eq_or_lt with rfl|hlt
      · have hmode : mode n (if e then 1 else -1) 1 (f i e) = fun _ => 0 := by
          funext t
          have hz' : f i e 1 = 0 := by
            by_contra hh
            exact hb.not_ge (hs (subset_tsupport _ hh)).2.le
          simp [mode,passageValue,latitude,hz']
        rw [hmode]; exact ⟨continuous_const,fun _ => rfl, by simp⟩
      · exact Mean.of_miss hm hlt he₁ hs n _
  exact ((one true).mul (wave ζ)).add ((one false).mul (wave (-ζ)))

end Twisted.Resonant

/-! A complete quantitative schedule on the moving spin flow. The remaining
pole hypotheses are identities for scalar pullbacks in the atlas. The ODE,
both averaging bounds, profiles and numerical constants are selected here. -/
namespace Twisted.Schedule.Spin
open Glide Resonant BandRealization Filter Topology

variable {n : ℕ} {p : Choice} {ρ u : ℝ}

structure Setup (n : ℕ) (d : Data) (u : ℝ) : Prop where
  positive : 0 < u
  small : u < d.δ/2
  flow : d.b.φ = Glide.flow (u^2) (amplitude n)
  level : d.b.clairaut = roundClairaut

namespace Setup

variable {d : Data} (h : Setup n d u)

def chart : Annulus d.b d.δ (order n / 2) :=
  annulus (show 0 < u^2 by exact pow_pos h.positive 2) d.δpos
    (pow_lt_pow_left₀ h.small h.positive.le (by norm_num)) n d.b h.flow h.level

def isotopy (p : Choice) : Isotopy d.b (p.angles d.δ d.b h.chart.phase) :=
  h.chart.contact p (frequency_pos n)

theorem select (p : Choice) (C R : ℝ) {ε : ℝ} (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    Nonempty (Profiles (n+3) p d.δ u) ∧
    ∃ R' : ℝ, ∃ s : Speeds (h.isotopy p) p C R',
      R < s.L ∧ Q (1/s.L) ∧ ∀ q, dist ((h.isotopy p).G (1/s.L) q) q < ε :=
  ⟨profiles_exist (by omega) p h.positive h.small.le (by linarith [d.δsmall]),
    h.chart.scheduled p (frequency_pos n) C R he hQ⟩

theorem same_G {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    (p : Choice) : (h.isotopy p).G = (k.isotopy p).G := by
  have hc : (h.chart.flow p (frequency_pos n)).G =
      (k.chart.flow p (frequency_pos n)).G := by

    let hx (δ₀ : ℝ) (h₀ : 0 < δ₀) : ℝ → Coord → Coord :=
      (Classical.choice (contact_flow p h₀ (frequency_pos n))).G
    change hx d.δ d.δpos = hx e.δ e.δpos
    have iden : ∀ δ₁ δ₂ (h₁ : 0 < δ₁) (h₂ : 0 < δ₂), δ₁ = δ₂ → hx δ₁ h₁ = hx δ₂ h₂ := by
      rintro _ _ _ _ rfl
      rfl
    exact iden _ _ d.δpos e.δpos he.symm
  funext t q
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    let z := h.chart.pick q
    have h₁ : h.chart.project z = q := hz'
    have h₂ : k.chart.project z = q := hz'
    have h₃ : z.1 ∈ k.chart.W := hz
    conv_lhs => rw [← h₁]
    conv_rhs => rw [← h₂]
    unfold isotopy Annulus.contact
    simp only [Annulus.isotopy]
    rw [h.chart.lift (h.chart.contact_generator p (frequency_pos n) _) hz,
      k.chart.lift (k.chart.contact_generator p (frequency_pos n) _) h₃,hc]
    rfl
  · have hq₁ : d.b.clairaut q ∉ h.chart.W := by rw [h.level]; exact hq
    have hq₂ : e.b.clairaut q ∉ k.chart.W := by rw [k.level]; exact hq
    simp [isotopy,Annulus.contact,Annulus.isotopy,Annulus.descend,hq₁,hq₂]

theorem same_obs {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    (p : Choice) (j : Signal) (q : Label) :
    j.observe (p.angles d.δ d.b h.chart.phase q) =
      j.observe (p.angles e.δ e.b k.chart.phase q) := by
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    have h₃ : (h.chart.pick q).1 ∈ k.chart.W := hz
    rw [← hz',h.chart.on_chart p hz]
    refine Eq.trans ?_ (k.chart.on_chart p h₃ j).symm
    rw [he]
  · have hq₁ : ¬active d.δ (d.b.clairaut q) := fun hh => hq (by
      rw [← h.level]; exact h.chart.wide _ hh)
    have hq₂ : ¬active e.δ (e.b.clairaut q) := fun hh => hq (by
      rw [← k.level]; exact k.chart.wide _ hh)
    rw [h.chart.zero_off p j hq₁,k.chart.zero_off p j hq₂]

def transport {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    {C R : ℝ} (s : Speeds (h.isotopy p) p C R) : Speeds (k.isotopy p) p C R where
  L := s.L
  M := s.M
  P := s.P
  positive := s.positive
  large := s.large
  speedS := by
    intro q t ht
    have ez (r : ℝ) : longitude (p.angles e.δ e.b k.chart.phase ((k.isotopy p).G r q)) =
        longitude (p.angles d.δ d.b h.chart.phase ((h.isotopy p).G r q)) := by
      rw [h.same_G k he p]
      exact (h.same_obs k he p .transfer _).symm
    simp_rw [ez]
    exact s.speedS q t ht
  speedP := by
    intro q t ht
    have ez (r : ℝ) : rightJet (p.angles e.δ e.b k.chart.phase ((k.isotopy p).G r q)) =
        rightJet (p.angles d.δ d.b h.chart.phase ((h.isotopy p).G r q)) := by
      rw [h.same_G k he p]
      exact (h.same_obs k he p .right _).symm
    simp_rw [ez]
    exact s.speedP q t ht
  smallS := s.smallS
  smallP := s.smallP

end Setup

/-- The numerical selection is made on a fixed angular chart before
the tensor and disk gluing are specified. The result works unchanged in
any other chart with the same spin flow and Clairaut function. -/
def initial (n : ℕ) {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4) : Data :=
  {frozen (u^2) (by positivity) n with δ := ρ, δpos := hρ, δsmall := hs}

def initialSetup (n : ℕ) {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4)
    (h : u < ρ/2) : Setup n (initial n hu hρ hs) u := ⟨hu,h,rfl,rfl⟩

structure Plan (n : ℕ) (u ρ C : ℝ) (p : Choice) where
  hu : 0 < u
  hρ : 0 < ρ
  hs : ρ < 1/4
  h : u < ρ/2
  profile : Profiles (n+3) p ρ u
  floor : ℝ
  speeds : Speeds ((initialSetup n hu hρ hs h).isotopy p) p C floor

namespace Plan
variable {C : ℝ} (x : Plan n u ρ C p)

def L : ℝ := x.speeds.L

def G : ℝ → Label → Label :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).G

theorem exists_plan (n : ℕ) (p : Choice) (C R : ℝ)
    (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4) (h : u < ρ/2)
    {ε : ℝ} (he : 0 < ε) {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    ∃ x : Plan n u ρ C p, R < x.L ∧ Q (1/x.L) ∧ ∀ q, dist (x.G (1/x.L) q) q < ε := by
  obtain ⟨⟨P⟩,B,s,hL,hT,hg⟩ := (initialSetup n hu hρ hs h).select p C R he hQ
  exact ⟨⟨hu,hρ,hs,h,P,B,s⟩,hL,hT,hg⟩

end Plan
end Twisted.Schedule.Spin

/-! Uniform loss after minimizing on the four slope directions. This uses
the same weighted blocks and row estimates as the all-plane estimate.
No inverse with a uniform lower spectral bound is required. -/
namespace Twisted.Weighted
open ScaledBlocks

variable {B : Quadratic} {H : Six → Six → ℝ} {κ C x w : ℝ}

theorem Rows.schur_bound (h : Rows C x w H)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 2)
    (v : Vec) :
    (2*mixedRow H v)^2 ≤ 80*C^2*mass x w v := by
  let a (i : Fin 5) := (H 5 i.castSucc + H i.castSucc 5) / 2
  have ha (i : Fin 5) : |a i| ≤ 2*C*collar x w i.castSucc := by
    have h₁ := h.bound hc hx hu hw hb 5 i.castSucc
    have h₂ := h.bound hc hx hu hw hb i.castSucc 5
    rw [show collar x w 5 = 0 from rfl,zero_add] at h₁
    rw [show collar x w 5 = 0 from rfl,add_zero] at h₂
    unfold a
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₁,h₂,abs_add_le (H 5 i.castSucc) (H i.castSucc 5)]
  have hm : (∑ i : Fin 5, (collar x w i.castSucc * v i)^2) = mass x w v := by
    simp [Fin.sum_univ_succ,collar,mass,mul_pow,Real.sq_sqrt hw]
    poly_close
  have h₂ : (∑ i : Fin 5, (a i * v i)^2) ≤ (2*C)^2 * mass x w v := by
    rw [← hm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow,mul_pow (collar x w i.castSucc),← mul_assoc,← mul_pow (2*C) (collar x w i.castSucc)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((ha i).trans (le_abs_self _))) (sq_nonneg _)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 5 => (1:ℝ)) (fun i => a i * v i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at hh
  change (2 * ∑ i : Fin 5, a i * v i)^2 ≤ _
  linarith only [hh,h₂]

theorem Model.mass_bound {F : Vec → ℝ} (h : Model κ x w F) (hw : 0 ≤ w) (v : Vec) :
    min κ (1/512) * mass x w v ≤ F v := by
  let ξ : Six → ℝ := ![v 0,v 1,v 2,v 3,v 4,0]
  have hv : transverse ξ = v := by funext i; fin_cases i <;> rfl
  have h' := h.lower hw ξ
  rw [← mass_eq hw,hv] at h'
  exact h'

def ceilingLoss (κ C : ℝ) := 20*C^2/min κ (1/512)

theorem weighted_loss (hk : 0 < κ) (hc : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hw : 0 ≤ w) (hb : w ≤ 2)
    (hB : Model κ x w (fun v => B v v)) (hH : Rows C x w H)
    (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    schurLoss B (mixedRow H) ≤ ceilingLoss κ C := by
  have hp : 0 < min κ (1/512) := by positivity
  have he : ceilingLoss κ C = (80*C^2/min κ (1/512))/4 := by
    unfold ceilingLoss
    poly_close
  rw [he]
  apply schurLoss_upper hpd (by positivity)
  intro v _
  refine (hH.schur_bound hc hx hu hw hb v).trans ?_
  exact (show 80*C^2*mass x w v =
      80*C^2/min κ (1/512)*(min κ (1/512)*mass x w v) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left (hB.mass_bound hw v) (by positivity))

theorem minimized (k : ℝ) (hs : ∀ u v, B u v = B v u)
    (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) (H : Six → Six → ℝ) :
    IsLeast {r : ℝ | ∃ v : Vec, v 3 = 0 ∧ r = k+B v v+2*mixedRow H v}
      (k - schurLoss B (mixedRow H)) := by
  have hp (v) : 0 ≤ B v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpd v hv).le
  obtain ⟨h₁,h₂⟩ := schur_minimum hs hp (schurSolution_mem B (mixedRow H))
    (schurSolution_stationary (mixedRow H) hpd)
  rw [schurLoss_eq _ hpd]
  refine ⟨⟨-schurSolution B (mixedRow H),by simp [schurSolution_mem],by linarith only [h₂]⟩,?_⟩
  rintro r ⟨v,hv,rfl⟩
  linarith only [h₁ v hv]
end Twisted.Weighted

/-! Compute the minimized coefficient from the fixed plane, transverse
quadratic form and first row. Both the uniform bound and the limiting
argument allow the weights at the cores to go to zero. -/
namespace Twisted.Weighted
open ScaledBlocks LabelExtension Filter Topology

structure Probe where
  B : Quadratic
  H : Six → Six → ℝ
  fixed : ℝ

namespace Probe

def evals (p : Probe) : (Vec → Vec → ℝ) × (Six → Six → ℝ) × ℝ :=
  (fun u v => p.B u v,p.H,p.fixed)

instance : TopologicalSpace Probe := TopologicalSpace.induced evals inferInstance

def definite (p : Probe) := ∀ v : Vec, v ≠ 0 → 0 < p.B v v
def value (p : Probe) := p.fixed - schurLoss p.B (mixedRow p.H)
theorem exact_value (p : Probe) (hp : p.definite) (hs : ∀ u v, p.B u v = p.B v u) :
    IsLeast {r : ℝ | ∃ v : Vec, v 3 = 0 ∧ r = p.fixed+p.B v v+2*mixedRow p.H v}
      p.value := minimized p.fixed hs hp p.H

theorem continuous_value : ContinuousOn value {p | p.definite} := by
  have hc : Continuous evals := continuous_induced_dom
  have hB (u v : Vec) : Continuous (fun p : Probe => p.B u v) :=
    (continuous_apply v).comp ((continuous_apply u).comp hc.fst)
  have hH (i j : Six) : Continuous (fun p : Probe => p.H i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc.snd.fst)
  have hL (v : Vec) : Continuous (fun p : Probe => mixedRow p.H v) := by
    simp only [mixedRow_apply]
    exact continuous_finset_sum _ fun i _ =>
      (((hH 5 i.castSucc).add (hH i.castSucc 5)).div_const 2).mul continuous_const
  exact hc.snd.snd.continuousOn.sub
    (schurLoss_continuousOn (B:=Probe.B) (l:=fun p => mixedRow p.H)
      (fun u v => (hB u v).continuousOn) (fun v => (hL v).continuousOn) (fun _ hx => hx))

theorem tendsto {I : Type*} {l : Filter I} {P : I → Probe} {p : Probe}
    (hB : ∀ u v, Tendsto (fun i => (P i).B u v) l (𝓝 (p.B u v)))
    (hH : ∀ j k, Tendsto (fun i => (P i).H j k) l (𝓝 (p.H j k)))
    (hf : Tendsto (fun i => (P i).fixed) l (𝓝 p.fixed)) :
    Tendsto P l (𝓝 p) := by
  rw [nhds_induced, tendsto_comap_iff]
  exact (tendsto_pi_nhds.mpr (fun u => tendsto_pi_nhds.mpr (hB u))).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (hH j))).prodMk_nhds hf)

theorem value_limit {I : Type*} {l : Filter I} {P : I → Probe} {p : Probe}
    (hp : p.definite) (hP : ∀ᶠ i in l, (P i).definite) (ht : Tendsto P l (𝓝 p)) :
    Tendsto (fun i => (P i).value) l (𝓝 p.value) :=
  (continuous_value p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hP⟩)

structure Controlled (κ C R : ℝ) (p : Probe) : Prop where
  pd : p.definite
  fixed : |p.fixed| ≤ R
  estimates : ∃ x w, (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ w ∧ w ≤ 2) ∧
      Model κ x w (fun v => p.B v v) ∧ Rows C x w p.H

theorem Controlled.bound {p : Probe} {κ C R : ℝ} (hp : Controlled κ C R p)
    (hk : 0 < κ) (hc : 0 ≤ C) : |p.value| ≤ R + ceilingLoss κ C := by
  obtain ⟨x,w,hx,hw,hB,hH⟩ := hp.estimates
  refine (abs_sub _ _).trans (add_le_add hp.fixed ?_)
  rw [abs_of_nonneg (schurLoss_nonneg _ hp.pd)]
  exact weighted_loss hk hc hx.1 hx.2 hw.1 hw.2 hB hH hp.pd

abbrev Domain := ℝ × Atlas.X
def source (P : Domain → Probe) (t : ℝ) (q : Label) := (P (t,q.val)).value

structure Regular (P : Domain → Probe) : Prop where
  pd : ∀ x ∈ regularLabels, (P x).definite
  matrix : ∀ u v, ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).B u v) regularLabels
  row : ∀ i j, ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).H i j) regularLabels
  fixed : ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).fixed) regularLabels

variable {P : Domain → Probe}

theorem Regular.smooth (h : Regular P) (n : ℕ) :
    ContDiffOn ℝ n (fun x => (P x).value) regularLabels := by
  have hl (v : Vec) : ContDiffOn ℝ n (fun x => mixedRow (P x).H v) regularLabels := by
    simp only [mixedRow_apply]
    exact ContDiffOn.sum (fun i _ =>
      (((h.row 5 i.castSucc n).add (h.row i.castSucc 5 n)).div_const 2).mul contDiffOn_const)
  exact (h.fixed n).sub (schurLoss_contDiffOn (B:=fun x => (P x).B)
    (l:=fun x => mixedRow (P x).H) (fun u v => h.matrix u v n) hl h.pd)

theorem Regular.on_sphere (h : Regular P) (n : ℕ) :
    ContDiffOn ℝ n (onLabel (source P)) regularLabels := by
  apply (h.smooth n).congr
  exact fun x hx => onLabel_eq (source P) x.1 ⟨x.2,hx.2⟩

end Probe
end Twisted.Weighted

/-! The local plane calculation from a moving orthonormal frame.
Quantitative strict convexity away from the ends follows from the weights. -/
namespace Twisted.Weighted
open Atlas ScaledBlocks Filter Topology

theorem size_control {η x w : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hx : η ≤ x) (hw : η ≤ w) (v : Vec) :
    η^3 * size v ≤ mass x w v := by
  have ha : η^3 ≤ η^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hu
  have h₁ := ha.trans (pow_le_one₀ hη.le hu)
  have h₂ := ha.trans (pow_le_pow_left₀ hη.le hx 2)
  have h₃ : η^3 ≤ x^2*w := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hη.le hx 2) hw hη.le (sq_nonneg _)
  simp only [size,Fin.sum_univ_succ,mass]
  change η^3*(v 0^2 + (v 1^2 + (v 2^2 + (v 3^2 + (v 4^2 + 0))))) ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right h₂ (add_nonneg (sq_nonneg (v 2)) (sq_nonneg (v 3))),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (v 4))]

theorem Coframe.coercive {g h : Tensor} {κ C η : ℝ} {c : Chart} {p : X}
    (A : Coframe g h κ C c p) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ A.x) (hw : η ≤ A.W₀) (v : Vec) :
    size v ≤ (min κ (1/512)*η^3)⁻¹*A.B v := by
  have hp : 0 < min κ (1/512) := by positivity
  rw [le_inv_mul_iff₀ (by positivity : 0 < min κ (1/512)*η^3),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (size_control hη (hx.trans A.radius.2) hx hw v)
    hp.le).trans (A.blocks.mass_bound A.weight.1 v)

theorem J₁_cont {h : Tensor} (hh : Variation h) (c : Chart) :
    Continuous (J₁ h c) :=
  ((hh.continuous_eval c).comp (f := fun p : Triple => (p.1,p.2.1)) (by fun_prop)).add
    ((hh.continuous_eval c).comp (f := fun p : Triple => (p.1,p.2.2)) (by fun_prop))

namespace Probe
def loss (p : Probe) := schurLoss p.B (mixedRow p.H)

theorem loss_cont {Y : Type*} [TopologicalSpace Y] {P : Y → Probe} {y : Y}
    (h : ContinuousAt P y) (hp : ∀ᶠ z in 𝓝 y, (P z).definite) :
    ContinuousAt (fun z => (P z).loss) y := by
  have hc : Continuous evals := continuous_induced_dom
  have hv := value_limit hp.self_of_nhds hp h.tendsto
  have hl := ((hc.snd.snd.tendsto (P y)).comp h.tendsto).sub hv
  simpa only [Function.comp_def, evals, value, sub_sub_cancel,loss] using hl

variable {d : Data} {κ C : ℝ} {c : Chart} {x : Triple}

/-- Local information at a regular point. Only the transverse form and
row have to be read in a common continuous frame on a neighborhood. -/
structure Local (d : Data) (κ C : ℝ) (c : Chart) (x : Triple) where
  P : X → Probe
  cont : ContinuousAt P x.1
  definite : ∀ᶠ y in 𝓝 x.1, (P y).definite
  η : ℝ
  pos : 0 < η
  frame : ∀ᶠ y in 𝓝 x.1, y ∈ Metric.closedBall (0 : X) 1 →
    ∃ A : Coframe d.g d.h₁ κ C c y, (∀ v, A.B v = (P y).B v v) ∧ A.H = (P y).H ∧
      (∀ u v, (P y).B u v = (P y).B v u) ∧ η ≤ A.x ∧ η ≤ A.W₀

theorem Local.regular (L : Local d κ C c x) (hk : 0 < κ) (hh : Variation d.h₁) :
    ∃ R D : ℝ, ∀ᶠ y in 𝓝 x, y ∈ unitFrames d.g c →
      RegularAt d.g d.h₁ c y κ C (L.P y.1).loss R D := by
  let e : Vec := Pi.single 3 1
  let u := fun z => (L.P z).B e e
  have hu : ContinuousAt u x.1 := by
    have h : Continuous evals := continuous_induced_dom
    have h' : Continuous (fun r : Probe => r.B e e) :=
      (continuous_apply e).comp ((continuous_apply e).comp h.fst)
    exact h'.continuousAt.comp L.cont
  have hl := loss_cont L.cont L.definite
  let R := max (max C (u x.1)) (max (L.P x.1).loss |J₁ d.h₁ c x|) + 1
  have hR : C < R ∧ u x.1 < R ∧ (L.P x.1).loss < R ∧ |J₁ d.h₁ c x| < R := by
    unfold R
    refine ⟨?_,?_,?_,?_⟩ <;> exact lt_add_of_le_of_pos (by simp) zero_lt_one
  have hf : Tendsto Prod.fst (𝓝 x) (𝓝 x.1) := continuous_fst.tendsto _
  refine ⟨R,(min κ (1/512)*L.η^3)⁻¹,?_⟩
  filter_upwards [hf.eventually L.definite,hf.eventually L.frame,
    hf.eventually (hu.eventually (gt_mem_nhds hR.2.1)),
    hf.eventually (hl.eventually (gt_mem_nhds hR.2.2.1)),
    (J₁_cont hh c).abs.continuousAt.eventually (gt_mem_nhds hR.2.2.2)] with y hp hA hU hL hJ
  intro hy
  obtain ⟨A,hB,hH,hs,hx,hw⟩ := hA hy.1
  refine ⟨A,(L.P y.1).B,hB,?_,le_of_lt hJ⟩
  refine ⟨hs,hp,fun v => ?_,le_of_lt hU,A.rows.flat,
    fun i j => (A.rows.all i j).trans hR.1.le,?_,le_of_lt hL⟩
  · rw [← hB]
    exact A.coercive hk L.pos hx hw v
  · rw [hH,loss,schurLoss_eq _ hp]
    have hn (v : Vec) : 0 ≤ (L.P y.1).B v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hp v hv).le
    exact (schur_minimum hs hn (schurSolution_mem _ _) (schurSolution_stationary _ hp)).1

structure Readout (d : Data) (κ C : ℝ) (c : Chart) (x : Triple) where
  frame : Local d κ C c x
  t : ℝ
  q : Label
  regular : Twisted.regular t
  point : SamePoint (d.b.chart t q) (d.b.point t q) c x.1
  fixed : (frame.P x.1).fixed = quadraticAt d.g d.h₁ 0 c x
  source : d.Q t q = (frame.P x.1).value
  variation : ∀ k, Variation k → deriv (frameSection d.g k 0 c x) 0 = d.b.lin k t q

theorem regular_calculation (hk : 0 < κ) (hh : Variation d.h₁)
    (hr : ∀ c x, x ∈ unitFrames d.g c → Atlas.w x.1 ≠ 0 →
      frameSection d.g d.h₁ 0 c x 0 ≤ 0 → Nonempty (Readout d κ C c x)) :
    RegularCalculation d κ C := by
  intro c x hx hw hz
  obtain ⟨r⟩ := hr c x hx hw hz
  obtain ⟨R,D,h⟩ := r.frame.regular hk hh
  refine ⟨r.t,r.q,fun y => (r.frame.P y.1).loss,R,D,r.regular,r.point,
    (loss_cont r.frame.cont r.frame.definite).comp continuousAt_fst,?_,r.variation,h⟩
  rw [r.source, value, r.fixed,sub_sub_cancel]
  rfl

end Probe
end Twisted.Weighted

/-! Bridge to the coframe and probe calculation. The moving angular data
are chosen before the geometric matching problem. -/
namespace Twisted.Schedule.Spin
open Glide Weighted Filter Topology

def tolerance (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem tol_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tol_limit : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

end Twisted.Schedule.Spin

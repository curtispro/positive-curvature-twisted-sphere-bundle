import Twisted

/-!
# The normalized longitude increment in Section 10

The integrand has an integrable singularity at the turning point. Its
primitive extends continuously to that point, so the nonnegative derivative
form of the fundamental theorem handles the endpoint without a cutoff.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Longitude
open MeasureTheory Set

def density (m z : ℝ) : ℝ :=
  m / (z * Real.sqrt (1 - z^2) * Real.sqrt (z^2 - m^2))

def argument (m z : ℝ) : ℝ :=
  m * Real.sqrt (1 - z^2) / (z * Real.sqrt (1 - m^2))

def angle (m z : ℝ) : ℝ := Real.arccos (argument m z)

variable {m z y : ℝ}

private theorem gap (hm : 0 < m) (h : m < 1) : 0 < 1 - m^2 := by
  nlinarith

theorem argument_sq (hm : 0 < m) (hm' : m < 1) (hmz : m ≤ z) (hz : z ≤ 1) :
    1 - argument m z ^ 2 = (z^2 - m^2) / (z * Real.sqrt (1 - m^2))^2 := by
  have hz0 := hm.trans_le hmz
  have hden := mul_pos hz0 (Real.sqrt_pos.mpr (gap hm hm'))
  rw [argument, div_pow, mul_pow m, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - z^2),
    one_sub_div (pow_ne_zero 2 hden.ne'), mul_pow z, Real.sq_sqrt (gap hm hm').le]
  ring

theorem argument_range (hm : 0 < m) (hm' : m < 1) (hmz : m ≤ z) (hz : z ≤ 1) :
    argument m z ∈ Icc (0 : ℝ) 1 := by
  have hz0 := hm.trans_le hmz
  have h := argument_sq hm hm' hmz hz
  have hn : 0 ≤ z^2 - m^2 := by nlinarith
  have hp := div_nonneg hn (sq_nonneg (z * Real.sqrt (1 - m^2)))
  exact ⟨by unfold argument; positivity, by nlinarith⟩

theorem argument_derivative (hm : 0 < m) (hmz : m < z) (hz : z < 1) :
    HasDerivAt (argument m) (-m / (z^2 * Real.sqrt (1-z^2) * Real.sqrt (1-m^2))) z := by
  have hz0 := hm.trans hmz
  have hz1 := gap hz0 hz
  have ha := Real.sqrt_pos.mpr hz1
  have hb := Real.sqrt_pos.mpr (gap hm (hmz.trans hz))
  have hd := (((hasDerivAt_id' z).pow 2).const_sub 1).sqrt hz1.ne'
  apply ((hd.const_mul m).div ((hasDerivAt_id' z).mul_const (Real.sqrt (1-m^2)))
    (mul_pos hz0 hb).ne').congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
  field_simp
  nlinarith [Real.sq_sqrt hz1.le]

theorem angle_derivative (hm : 0 < m) (hmz : m < z) (hz : z < 1) :
    HasDerivAt (angle m) (density m z) z := by
  have hz0 := hm.trans hmz
  have hden := mul_pos hz0 (Real.sqrt_pos.mpr (gap hm (hmz.trans hz)))
  have hg : 0 < z^2 - m^2 := by nlinarith
  have hs := argument_sq hm (hmz.trans hz) hmz.le hz.le
  have hp : 0 < 1 - argument m z ^ 2 := hs.symm ▸ div_pos hg (sq_pos_of_pos hden)
  have h₁ : argument m z ≠ -1 := by intro h; rw [h] at hp; norm_num at hp
  have h₂ : argument m z ≠ 1 := by intro h; rw [h] at hp; norm_num at hp
  apply ((Real.hasDerivAt_arccos h₁ h₂).comp z (argument_derivative hm hmz hz)).congr_deriv
  rw [hs, Real.sqrt_div hg.le, Real.sqrt_sq hden.le]
  have ha := Real.sqrt_pos.mpr (gap hz0 hz)
  have hb := Real.sqrt_pos.mpr (gap hm (hmz.trans hz))
  have hc := Real.sqrt_pos.mpr hg
  unfold density
  field_simp

theorem angle_continuous (hm : 0 < m) (hm' : m < 1) :
    ContinuousOn (angle m) (Ici m) := by
  unfold angle argument
  apply Real.continuous_arccos.comp_continuousOn
  exact (continuousOn_const.mul (by fun_prop)).div (by fun_prop)
    (fun t ht => (mul_pos (hm.trans_le ht) (Real.sqrt_pos.mpr (gap hm hm'))).ne')

theorem angle_self (hm : 0 < m) (hm' : m < 1) : angle m m = 0 := by
  rw [angle, argument, div_self (mul_pos hm (Real.sqrt_pos.mpr (gap hm hm'))).ne',
    Real.arccos_one]

theorem integrable_endpoint (hm : 0 < m) (hm' : m < 1) (hmy : m ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable (density m) volume m y := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hmy).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg
    ((angle_continuous hm hm').mono Icc_subset_Ici_self)
    (fun t ht => angle_derivative hm ht.1 (ht.2.trans_le hy))
    (fun t ht => by
      have ht0 := hm.trans ht.1
      unfold density
      positivity)

theorem integral_endpoint (hm : 0 < m) (hm' : m < 1) (hmy : m ≤ y) (hy : y ≤ 1) :
    (∫ z in m..y, density m z) = angle m y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmy
    ((angle_continuous hm hm').mono Icc_subset_Ici_self)
    (fun t ht => angle_derivative hm ht.1 (ht.2.trans_le hy))
    (integrable_endpoint hm hm' hmy hy), angle_self hm hm', sub_zero]

theorem integrable (hm : 0 < m) (hmy : m ≤ y) (hy : y < 1) :
    IntervalIntegrable (density m) volume m y :=
  integrable_endpoint hm (hmy.trans_lt hy) hmy hy.le

theorem integral_eq_arccos (hm : 0 < m) (hmy : m ≤ y) (hy : y < 1) :
    (∫ z in m..y, m / (z * Real.sqrt (1 - z^2) * Real.sqrt (z^2 - m^2))) =
      Real.arccos (m * Real.sqrt (1 - y^2) / (y * Real.sqrt (1 - m^2))) :=
  integral_endpoint hm (hmy.trans_lt hy) hmy hy.le


theorem integral_eq_angle (hm : 0 < m) (hmy : m ≤ y) (hy : y < 1) :
    (∫ z in m..y, density m z) = angle m y :=
  integral_endpoint hm (hmy.trans_lt hy) hmy hy.le

theorem cos_angle (hm : 0 < m) (hm' : m < 1) (hmy : m ≤ y) (hy : y ≤ 1) :
    Real.cos (angle m y) = argument m y := by
  obtain ⟨hl,hu⟩ := argument_range hm hm' hmy hy
  exact Real.cos_arccos (by linarith only [hl]) hu

theorem sin_angle (hm : 0 < m) (hm' : m < 1) (hmy : m ≤ y) (hy : y ≤ 1) :
    Real.sin (angle m y) = Real.sqrt (y^2 - m^2) / (y * Real.sqrt (1-m^2)) := by
  have hg : 0 ≤ y^2 - m^2 := by nlinarith
  rw [angle, Real.sin_arccos, argument_sq hm hm' hmy hy, Real.sqrt_div hg,
    Real.sqrt_sq (mul_nonneg (hm.trans_le hmy).le (Real.sqrt_nonneg _))]

theorem cos_integral (hm : 0 < m) (hmy : m ≤ y) (hy : y < 1) :
    Real.cos (∫ z in m..y, density m z) =
      m * Real.sqrt (1-y^2) / (y * Real.sqrt (1-m^2)) := by
  rw [integral_eq_angle hm hmy hy, cos_angle hm (hmy.trans_lt hy) hmy hy.le]
  rfl

theorem sin_integral (hm : 0 < m) (hmy : m ≤ y) (hy : y < 1) :
    Real.sin (∫ z in m..y, density m z) =
      Real.sqrt (y^2 - m^2) / (y * Real.sqrt (1-m^2)) := by
  rw [integral_eq_angle hm hmy hy, sin_angle hm (hmy.trans_lt hy) hmy hy.le]

theorem integral_one (hm : 0 < m) (hm' : m < 1) :
    (∫ z in m..1, density m z) = Real.pi / 2 := by
  rw [integral_endpoint hm hm' hm'.le le_rfl]
  simp [angle, argument, Real.arccos_zero]

end Twisted.Longitude
end

/-! Half-angle and longitude factors in the Abel kernel.
The formulas include the diagonal m = y, where both sine factors vanish. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Longitude

theorem angle_ratios {m y : ℝ} (hm : 0 < m) (hle : m ≤ y) (hy : y < 1) :
    let d := Real.arccos (m * Real.sqrt (1-y^2) / (y * Real.sqrt (1-m^2)))
    let p := Real.arccos (m/y) / 2
    Real.cos d = m * Real.sqrt (1-y^2) / (y * Real.sqrt (1-m^2)) ∧
    Real.cos p = Real.sqrt (y+m) / Real.sqrt (2*y) ∧
    Real.sin d * Real.sin p = (y-m) / (y * Real.sqrt (1-m^2)) *
      (Real.sqrt (y+m) / Real.sqrt (2*y)) := by
  dsimp only
  have hy₀ : 0 < y := hm.trans_le hle
  have hy₂ : 0 < 1 - y^2 := by nlinarith
  have hm₂ : 0 < 1 - m^2 := by nlinarith
  have hsub : 0 ≤ y - m := sub_nonneg.mpr hle
  have hadd : 0 < y + m := add_pos hy₀ hm
  have hden : 0 < y * Real.sqrt (1-m^2) := by positivity
  have hp : Real.cos (Real.arccos (m/y)) = m/y :=
    Real.cos_arccos (by linarith [div_pos hm hy₀]) ((div_le_one hy₀).mpr hle)
  have hrad : 1 - (m * Real.sqrt (1-y^2) / (y * Real.sqrt (1-m^2)))^2 =
      (y-m) * (y+m) / (y * Real.sqrt (1-m^2))^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hy₂.le]
    field_simp
    rw [Real.sq_sqrt hm₂.le]
    ring
  refine ⟨Real.cos_arccos ?_ ?_, ?_, ?_⟩
  · exact (neg_nonpos.mpr zero_le_one).trans (by positivity)
  · have hn : 0 ≤ 1 - (m * Real.sqrt (1-y^2) / (y * Real.sqrt (1-m^2)))^2 := by
      rw [hrad]
      positivity
    nlinarith
  · rw [Real.cos_half ((neg_nonpos.mpr Real.pi_pos.le).trans (Real.arccos_nonneg _))
      (Real.arccos_le_pi _), hp, show (1 + m/y)/2 = (y+m)/(2*y) by field_simp,
      Real.sqrt_div hadd.le]
  · rw [Real.sin_arccos, hrad, Real.sin_half_eq_sqrt (Real.arccos_nonneg _)
      ((Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])), hp,
      show (1 - m/y)/2 = (y-m)/(2*y) by field_simp,
      Real.sqrt_div (mul_nonneg hsub hadd.le), Real.sqrt_sq hden.le,
      Real.sqrt_mul hsub, Real.sqrt_div hsub]
    calc
      _ = Real.sqrt (y-m)^2 / (y * Real.sqrt (1-m^2)) *
          (Real.sqrt (y+m) / Real.sqrt (2*y)) := by ring
      _ = _ := by rw [Real.sq_sqrt hsub]

end Twisted.Longitude
end

/-!
# A smooth expression for the two resonant Abel kernels

The real and sine components of a multiple angle can be computed by
polynomials in the cosine. The sine of the developed longitude and the
sine of the half-angle occur as a product. Their two square roots give
a factor y-m, so no singular derivative is needed at a turning point.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Longitude
open Set
open scoped ContDiff

def modes : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | n+1, x =>
    (x * (modes n x).1 - (1-x^2) * (modes n x).2,
      (modes n x).1 + x * (modes n x).2)

theorem modes_smooth (n : ℕ) : ContDiff ℝ ∞ (modes n) := by
  induction n with
  | zero =>
    change ContDiff ℝ ∞ (fun _ : ℝ => ((1:ℝ),(0:ℝ)))
    exact contDiff_const
  | succ n ih =>
    have he : modes (n+1) = fun x => (x * (modes n x).1 - (1-x^2) * (modes n x).2,
        (modes n x).1 + x * (modes n x).2) := rfl
    rw [he]
    fun_prop

theorem modes_one (n : ℕ) : (modes n 1).1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [modes,ih]

theorem modes_trig (n : ℕ) (x : ℝ) :
    Real.cos (n*x) = (modes n (Real.cos x)).1 ∧
    Real.sin (n*x) = Real.sin x * (modes n (Real.cos x)).2 := by
  induction n with
  | zero => simp [modes]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add,ih.1,ih.2]
    simp only [modes]
    constructor
    · linear_combination -(modes n (Real.cos x)).2 * Real.sin_sq_add_cos_sq x
    · ring

def cosine (z : ℝ × ℝ) : ℝ :=
  z.1 * Real.sqrt (1-z.2^2) / (z.2 * Real.sqrt (1-z.1^2))

def ratio (z : ℝ × ℝ) : ℝ := (z.2-z.1) / (z.2 * Real.sqrt (1-z.1^2))

def kernel (n : ℕ) (σ : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 / (Real.pi * Real.sqrt (1-z.2^2) * Real.sqrt (2*z.2)) *
    ((modes n (cosine z)).1 + σ * ratio z * (modes n (cosine z)).2)

theorem kernel_smooth {a b : ℝ} (ha : 0 < a) (hb : b < 1) (n : ℕ) (σ : ℝ) :
    ContDiffOn ℝ ∞ (kernel n σ) (Abel.triangle a b) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hm := ha.trans_le hz.1
  have hy := hm.trans_le hz.2.1
  have hu := hz.2.2.trans_lt hb
  have hv := hz.2.1.trans_lt hu
  have hd : 0 < 1-z.1^2 := by nlinarith
  have he : 0 < 1-z.2^2 := by nlinarith
  have h₁ : 0 < 2*z.2 := by positivity
  have h₂ : 0 < z.2 * Real.sqrt (1-z.1^2) := by positivity
  have h₃ : 0 < Real.pi * Real.sqrt (1-z.2^2) * Real.sqrt (2*z.2) := by positivity
  have hc : ContDiffAt ℝ ∞ cosine z := by
    unfold cosine
    fun_prop (disch := positivity)
  have hr : ContDiffAt ℝ ∞ ratio z := by
    unfold ratio
    fun_prop (disch := positivity)
  have hM : ContDiffAt ℝ ∞ (fun x => modes n (cosine x)) z :=
    (modes_smooth n).contDiffAt.comp z hc
  unfold kernel
  fun_prop (disch := positivity)

theorem kernel_diagonal {x : ℝ} (hx : 0 < x) (hy : x < 1) (n : ℕ) (σ : ℝ) :
    0 < kernel n σ (x,x) := by
  have h : 0 < 1-x^2 := by nlinarith
  have hc : cosine (x,x) = 1 := div_self (by positivity : x * Real.sqrt (1-x^2) ≠ 0)
  have hr : ratio (x,x) = 0 := by simp [ratio]
  simp only [kernel, hc, hr, modes_one, mul_zero,zero_mul,add_zero,mul_one]
  positivity

theorem realize {a m d b : ℝ} (ha : 0 < a) (ham : a < m) (hm : m < d) (hb : d < b)
    (hb₁ : b < 1) (n : ℕ) (σ : ℝ) {R : ℝ → ℂ}
    (hR : ContDiffOn ℝ ∞ R (Icc a b)) (hz : EqOn R 0 (Icc d b)) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo a b ∧
      ∀ x ∈ Icc m b, Abel.transform b (fun y => kernel n σ (x,y) • f y) x = R x :=
  Abel.solve_supported ham hm hb (kernel_smooth ha hb₁ n σ)
    (fun _ hx => (kernel_diagonal (ha.trans_le hx.1) (hx.2.trans_lt hb₁) n σ).ne') hR hz


def increment (n : ℕ) (m y : ℝ) : ℝ :=
  ∫ z in m..y, Background.ratio n * m /
    (z * Real.sqrt (1-z^2) * Real.sqrt (z^2-m^2))

def passage (n : ℕ) (σ m y : ℝ) : ℝ :=
  y * Real.cos (σ * (Background.frequency n * increment n m y) -
    Real.arccos (m/y) / 2) / (Real.pi * Real.sqrt (1-y^2) * Real.sqrt (y+m))

theorem increment_eq {m y : ℝ} (hm : 0 < m) (hl : m ≤ y) (hy : y < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Background.frequency n * increment n m y = n * Real.arccos (cosine (m,y)) := by
  unfold increment
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, Background.resonance n hn,
    integral_eq_arccos hm hl hy]
  rfl

theorem phase_formula {m y : ℝ} (hm : 0 < m) (hl : m ≤ y) (hy : y < 1)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    Real.cos (σ * (Background.frequency n * increment n m y) - Real.arccos (m/y) / 2) =
      Real.sqrt (y+m) / Real.sqrt (2*y) *
      ((modes n (cosine (m,y))).1 + σ * ratio (m,y) * (modes n (cosine (m,y))).2) := by
  let d := Real.arccos (cosine (m,y))
  let p := Real.arccos (m/y) / 2
  have ht : Real.cos d = cosine (m,y) ∧
      Real.cos p = Real.sqrt (y+m) / Real.sqrt (2*y) ∧
      Real.sin d * Real.sin p = ratio (m,y) * (Real.sqrt (y+m) / Real.sqrt (2*y)) :=
    angle_ratios hm hl hy
  have ht' := modes_trig n d
  rw [ht.1] at ht'
  rw [increment_eq hm hl hy hn]
  change Real.cos (σ * (n*d) - p) = _
  rcases hs with rfl | rfl
  · rw [one_mul,Real.cos_sub,ht'.1,ht'.2,ht.2.1,mul_right_comm (Real.sin d),ht.2.2]
    ring
  · rw [neg_one_mul,Real.cos_sub,Real.cos_neg,Real.sin_neg,ht'.1,ht'.2,ht.2.1,
      neg_mul,mul_right_comm (Real.sin d),ht.2.2]
    ring

theorem passage_eq {m y : ℝ} (hm : 0 < m) (hl : m ≤ y) (hy : y < 1)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    passage n σ m y = kernel n σ (m,y) := by
  have h : 0 < y := hm.trans_le hl
  have hd : 0 < 1-y^2 := by nlinarith
  rw [passage,phase_formula hm hl hy hn hs]
  dsimp only [kernel]
  have he := Real.pi_pos
  field_simp


theorem passage_smooth {a b : ℝ} (ha : 0 < a) (hb : b < 1) {n : ℕ} (hn : 1 ≤ n)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => passage n σ z.1 z.2) (Abel.triangle a b) := by
  apply (kernel_smooth ha hb n σ).congr
  intro z hz
  exact passage_eq (ha.trans_le hz.1) hz.2.1 (hz.2.2.trans_lt hb) hn hs

theorem passage_diagonal {x : ℝ} (hx : 0 < x) (hy : x < 1) {n : ℕ}
    (hn : 1 ≤ n) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    0 < passage n σ x x := by
  rw [passage_eq hx le_rfl hy hn hs]
  exact kernel_diagonal hx hy n σ

/-- Exact solution of the integral equation with the longitude increment
inside the cosine. The output is smooth on the real line. -/
theorem solve_passage {a m d b : ℝ} (ha : 0 < a) (ham : a < m) (hm : m < d) (hb : d < b)
    (hb₁ : b < 1) {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ ∞ R (Icc a b)) (hz : EqOn R 0 (Icc d b)) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo a b ∧
      ∀ x ∈ Icc m b, Abel.transform b (fun y => passage n σ x y • f y) x = R x :=
  Abel.solve_supported ham hm hb (passage_smooth ha hb₁ hn hs)
    (fun _ hx => (passage_diagonal (ha.trans_le hx.1) (hx.2.trans_lt hb₁) hn hs).ne') hR hz

/-- The two complex profiles can be realized independently. This is the
integral equation step. The geodesic average still has to be identified
with the two passages in these coordinates. -/
theorem both_signs {a m d b : ℝ} (ha : 0 < a) (ham : a < m) (hm : m < d) (hb : d < b)
    (hb₁ : b < 1) {n : ℕ} (hn : 1 ≤ n)
    {R : Bool → ℝ → ℂ} (hR : ∀ i, ContDiffOn ℝ ∞ (R i) (Icc a b))
    (hz : ∀ i, EqOn (R i) 0 (Icc d b)) :
    ∃ f : Bool → ℝ → ℂ, ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
      tsupport (f i) ⊆ Ioo a b ∧ ∀ x ∈ Icc m b,
        Abel.transform b (fun y => passage n (if i then 1 else -1) x y • f i y) x = R i x := by
  have hs (i : Bool) : (if i then (1:ℝ) else -1) = 1 ∨
      (if i then (1:ℝ) else -1) = -1 := by cases i <;> simp
  exact Classical.axiomOfChoice fun i => solve_passage ha ham hm hb hb₁ hn (hs i) (hR i) (hz i)

end Twisted.Longitude
end

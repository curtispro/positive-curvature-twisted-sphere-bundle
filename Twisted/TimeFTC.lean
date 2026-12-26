import Twisted.Conformal
import Twisted.IntegralProof

noncomputable section
set_option autoImplicit false

/-!
# The time primitive in Section 13

Translate the two halves of the integral into moving intervals.
Only the endpoints and the polynomial weights are differentiated.
Continuity along the orbit is enough, even at a point where the time
kernel has a corner.
-/

namespace Twisted
open MeasureTheory

namespace TimeFTC

/-- Integral over a translating interval. -/
def moving (f : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  ∫ x in (a + s)..(b + s), f x

/-- First moment about k+s. -/
def firstMoment (f : ℝ → ℝ) (a b k s : ℝ) : ℝ :=
  moving (fun x => x * f x) a b s - (k + s) * moving f a b s

/-- Second moment about k+s, written in terms of three translated integrals. -/
def secondMoment (f : ℝ → ℝ) (a b k s : ℝ) : ℝ :=
  moving (fun x => x ^ 2 * f x) a b s -
    2 * (k + s) * moving (fun x => x * f x) a b s +
    ((k + s) * (k + s)) * moving f a b s

theorem moving_deriv {f : ℝ → ℝ} (hf : Continuous f) (a b s : ℝ) :
    HasDerivAt (moving f a b) (f (b + s) - f (a + s)) s := by
  have hend (u : ℝ) :
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..(u + t), f x) (f (u + s)) s := by
    exact (hf.integral_hasStrictDerivAt 0 (u + s)).hasDerivAt.comp_const_add u s
  have hfun : moving f a b =
      fun t => (∫ x in (0 : ℝ)..(b + t), f x) - ∫ x in (0 : ℝ)..(a + t), f x := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable (μ := volume) 0 (b + t)) (hf.intervalIntegrable (μ := volume) 0 (a + t))).symm
  rw [hfun]
  exact (hend b).fun_sub (hend a)

theorem first_deriv {f : ℝ → ℝ} (hf : Continuous f) (a b k s : ℝ) :
    HasDerivAt (firstMoment f a b k)
      ((b - k) * f (b + s) - (a - k) * f (a + s) - moving f a b s) s := by
  have hm := moving_deriv hf a b s
  have h₁ : Continuous (fun x => x * f x) := continuous_id.mul hf
  have hn := moving_deriv h₁ a b s
  have hk := (hasDerivAt_id' s).const_add k
  refine (hn.fun_sub (hk.fun_mul hm)).congr_deriv ?_
  poly_close

theorem second_deriv {f : ℝ → ℝ} (hf : Continuous f) (a b k s : ℝ) :
    HasDerivAt (secondMoment f a b k)
      ((b - k) ^ 2 * f (b + s) - (a - k) ^ 2 * f (a + s) - 2 * firstMoment f a b k s) s := by
  have hm := moving_deriv hf a b s
  have h₁ : Continuous (fun x => x * f x) := continuous_id.mul hf
  have hn := moving_deriv h₁ a b s
  have h₂ : Continuous (fun x => x ^ 2 * f x) := (continuous_id.pow 2).mul hf
  have hp := moving_deriv h₂ a b s
  have hk := (hasDerivAt_id' s).const_add k
  have h := (hp.fun_sub ((hk.const_mul 2).fun_mul hn)).fun_add ((hk.fun_mul hk).fun_mul hm)
  refine h.congr_deriv ?_
  unfold firstMoment
  poly_close

theorem second_integral {f : ℝ → ℝ} (hf : Continuous f) (a b k s : ℝ) :
    (∫ x in a..b, (x - k) ^ 2 * f (x + s)) = secondMoment f a b k s := by
  have hc : Continuous (fun x => x ^ 2 * f x) := (continuous_id.pow 2).mul hf
  have hd : Continuous (fun x => 2 * (k + s) * (x * f x)) :=
    continuous_const.mul (continuous_id.mul hf)
  have he : Continuous (fun x => ((k + s) * (k + s)) * f x) :=
    continuous_const.mul hf
  calc
    _ = ∫ x in a..b, ((x + s) - (k + s)) ^ 2 * f (x + s) := by
      apply intervalIntegral.integral_congr
      intro x _
      change (x - k) ^ 2 * f (x + s) = ((x + s) - (k + s)) ^ 2 * f (x + s)
      poly_close
    _ = ∫ x in (a + s)..(b + s), (x - (k + s)) ^ 2 * f x :=
      intervalIntegral.integral_comp_add_right (fun x => (x - (k + s)) ^ 2 * f x) s
    _ = ∫ x in (a + s)..(b + s),
          x ^ 2 * f x - 2 * (k + s) * (x * f x) + ((k + s) * (k + s)) * f x := by
      apply intervalIntegral.integral_congr
      intro x _
      change (x - (k + s)) ^ 2 * f x =
        x ^ 2 * f x - 2 * (k + s) * (x * f x) + ((k + s) * (k + s)) * f x
      poly_close
    _ = _ := by
      rw [intervalIntegral.integral_add ((hc.sub hd).intervalIntegrable (μ := volume) _ _)
        (he.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) _ _) (hd.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const_mul (2 * (k + s)) (fun x => x * f x),
        intervalIntegral.integral_const_mul ((k + s) * (k + s)) f]
      rfl

def kernelOrbit (f : ℝ → ℝ) (T s : ℝ) : ℝ :=
  -(secondMoment f (-T) 0 (-T) s + secondMoment f 0 T T s) / (4 * T)

def kernelSlope (f : ℝ → ℝ) (T s : ℝ) : ℝ :=
  (firstMoment f (-T) 0 (-T) s + firstMoment f 0 T T s) / (2 * T)

/-- Translation of the two kernel pieces before taking derivatives. -/
theorem kernel_eq {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    -(∫ x in (-T)..T, (T - |x|) ^ 2 * f (x + s)) / (4 * T) =
      kernelOrbit f T s := by
  have ht : Continuous (fun _ : ℝ => T) := continuous_const
  have hs : Continuous (fun _ : ℝ => s) := continuous_const
  have hc : Continuous (fun x => (T - |x|) ^ 2 * f (x + s)) :=
    ((ht.sub continuous_id.abs).pow 2).mul (hf.comp (continuous_id.add hs))
  have hl : (∫ x in (-T)..(0 : ℝ), (T - |x|) ^ 2 * f (x + s)) =
      secondMoment f (-T) 0 (-T) s := by
    rw [← second_integral hf]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (neg_nonpos.mpr hT.le)] at hx
    change (T - |x|) ^ 2 * f (x + s) = (x - (-T)) ^ 2 * f (x + s)
    rw [abs_of_nonpos hx.2]
    poly_close
  have hr : (∫ x in (0 : ℝ)..T, (T - |x|) ^ 2 * f (x + s)) =
      secondMoment f 0 T T s := by
    rw [← second_integral hf]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hT.le] at hx
    change (T - |x|) ^ 2 * f (x + s) = (x - T) ^ 2 * f (x + s)
    rw [abs_of_nonneg hx.1]
    poly_close
  unfold kernelOrbit
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-T) 0) (hc.intervalIntegrable (μ := volume) 0 T), hl, hr]

/-- The boundary terms from the two halves cancel at the first derivative. -/
theorem potential_deriv {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (kernelOrbit f T) (kernelSlope f T s) s := by
  have h := (second_deriv hf (-T) 0 (-T) s).fun_add (second_deriv hf 0 T T s)
  refine (h.fun_neg.div_const (4 * T)).congr_deriv ?_
  unfold kernelSlope
  field_simp [hT.ne']
  poly_close

/-- The two endpoint contributions at zero survive in the second derivative. -/
theorem slope_deriv_zero {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (kernelSlope f T) (f 0 - (∫ x in (-T)..T, f x) / (2 * T)) 0 := by
  have h := (first_deriv hf (-T) 0 (-T) 0).fun_add (first_deriv hf 0 T T 0)
  refine (h.div_const (2 * T)).congr_deriv ?_
  simp only [moving, add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-T) 0) (hf.intervalIntegrable (μ := volume) 0 T)]
  field_simp [hT.ne']
  poly_close

end TimeFTC

open TimeFTC

/-- The time equation along a single orbit, without differentiability of v. -/
theorem kernel_along_twice (b : Cylinder) (q : Label) {T : ℝ} (hT : 0 < T)
    (v : Label → ℝ) (hf : Continuous (fun x => v (b.φ x q))) :
    along b.φ (along b.φ (kernelPotential b.φ T v)) q =
      v q - timeMean b.φ T v q := by
  let f := fun x : ℝ => v (b.φ x q)
  have he (s : ℝ) : kernelPotential b.φ T v (b.φ s q) = kernelOrbit f T s := by
    unfold kernelPotential
    simp only [← b.flow]
    exact kernel_eq hf hT s
  have hs : (fun s => along b.φ (kernelPotential b.φ T v) (b.φ s q)) = kernelSlope f T := by
    funext s
    unfold along
    have hfun : (fun y => kernelPotential b.φ T v (b.φ y (b.φ s q))) =
        fun y => kernelOrbit f T (y + s) := by
      funext y
      rw [← b.flow, he]
    rw [hfun, deriv_comp_add_const (kernelOrbit f T) s (0 : ℝ), zero_add]
    exact (potential_deriv hf hT s).deriv
  change deriv (fun s => along b.φ (kernelPotential b.φ T v) (b.φ s q)) 0 = _
  rw [hs]
  simpa only [f, b.start, timeMean] using (slope_deriv_zero hf hT).deriv

/-- Only continuity of the two moment functions is required. -/
theorem timeEquation_of_continuous {d : Data} {T : ℝ}
    (hV : ∀ i, Continuous (d.V i)) (hT : 0 < T) : TimeEquation d T := by
  intro i q
  exact kernel_along_twice d.b q hT (d.V i)
    ((hV i).comp (d.b.continuousFlow.comp (Continuous.prodMk_left q)))

/-- Joint continuity of the cutoff integrand gives continuity of both moments. -/
theorem continuousV_of_trimmed {d : Data}
    (hc : Continuous (Function.uncurry d.trimmed)) : ∀ i, Continuous (d.V i) := by
  intro i
  have hu : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hw : Continuous (weight i) := by
    cases i with
    | minus => exact hu.sub (continuous_id.div_const Real.pi)
    | plus => exact continuous_id.div_const Real.pi
  have hs : Continuous (fun p : Label × ℝ => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
  have hi : Continuous (Function.uncurry
      (fun (q : Label) (t : ℝ) => weight i t * d.trimmed t q)) :=
    (hw.comp (continuous_snd : Continuous (fun p : Label × ℝ => p.2))).mul (hc.comp hs)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (q : Label) (t : ℝ) => weight i t * d.trimmed t q)
    hi 0 Real.pi

/-!
# Section 13. Evaluating the linear cylinder operator on the correction

The geometric input specifies three values of the lifted tensor on the
regular cylinder. It contains no derivatives of the correction tensor.
The derivatives of the two integral terms come from the fundamental
theorem of calculus. Differentiating sums uses explicit regularity data.
-/

open Filter
open scoped Topology

/-- For the second derivative at x, the first derivative must be genuine
in a neighborhood of x. No continuity of the second derivative is needed. -/
def TwiceAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x

/-- T and X are orthonormal on the distinguished plane. The conformal
correction contributes 2F on each diagonal, dt² acts on T only, and α²
acts on X only. These pointwise identities must follow from the actual
extensions. Only the band and F carry differentiability hypotheses. -/
structure ComponentData (d : Data) (l : Lift) : Prop where
  tx : ∀ T : ℝ, 0 < T → ∀ b : Filling d T, ∀ t, regular t → ∀ q,
    d.b.pull (second d l T b.B) d.b.T d.b.X t q =
      d.scale * d.b.pull d.kBand d.b.T d.b.X t q
  xx : ∀ T : ℝ, 0 < T → ∀ b : Filling d T, ∀ t, regular t → ∀ q,
    d.b.pull (second d l T b.B) d.b.X d.b.X t q =
      d.scale * d.b.pull d.kBand d.b.X d.b.X t q + 2 * d.F t +
      d.radialPrimitive T b.B t q
  tt : ∀ T : ℝ, 0 < T → ∀ b : Filling d T, ∀ t, regular t → ∀ q,
    d.b.pull (second d l T b.B) d.b.T d.b.T t q =
      d.scale * d.b.pull d.kBand d.b.T d.b.T t q + 2 * d.F t +
      timeCorrection d T t q
  radialBand : ∀ t, regular t → ∀ q, TwiceAt (fun y =>
      d.b.pull d.kBand d.b.X d.b.X y q) t
  timeBand : ∀ t, regular t → ∀ q, TwiceAt (fun s =>
      d.b.pull d.kBand d.b.T d.b.T t (d.b.φ s q)) 0
  conformal : ∀ t, regular t → TwiceAt d.F t

namespace TwiceAt

theorem scale {f : ℝ → ℝ} {x : ℝ} (hf : TwiceAt f x) (c : ℝ) :
    TwiceAt (fun y => c * f y) x := by
  constructor
  · filter_upwards [hf.1] with y hy
    exact (hy.hasDerivAt.const_mul c).differentiableAt
  · rw [deriv_const_mul_field' c]
    exact (hf.2.hasDerivAt.const_mul c).differentiableAt

theorem shift {f : ℝ → ℝ} {x : ℝ} (hf : TwiceAt f x) (c : ℝ) :
    TwiceAt (fun y => f y + c) x := by
  constructor
  · filter_upwards [hf.1] with y hy
    exact (hy.hasDerivAt.add_const c).differentiableAt
  · rw [deriv_add_const' c]
    exact hf.2

theorem sum_rule {f g : ℝ → ℝ} {x : ℝ} (hf : TwiceAt f x) (hg : TwiceAt g x) :
    TwiceAt (fun y => f y + g y) x ∧
    deriv (deriv (fun y => f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have he : deriv (fun y => f y + g y) =ᶠ[𝓝 x]
      (fun y => deriv f y + deriv g y) := by
    filter_upwards [hf.1, hg.1] with y hy hz
    exact deriv_fun_add hy hz
  have h := hf.2.hasDerivAt.fun_add hg.2.hasDerivAt
  refine ⟨⟨?_, h.differentiableAt.congr_of_eventuallyEq he⟩, he.deriv_eq.trans h.deriv⟩
  filter_upwards [hf.1, hg.1] with y hy hz
  exact (hy.hasDerivAt.fun_add hz.hasDerivAt).differentiableAt

theorem radial_rule {f g u : ℝ → ℝ} {x : ℝ}
    (hf : TwiceAt f x) (hg : TwiceAt g x) (hu : TwiceAt u x) (A : ℝ) :
    deriv (deriv (fun y => A * f y + 2 * g y + u y)) x =
      A * deriv (deriv f) x + 2 * deriv (deriv g) x + deriv (deriv u) x := by
  have h := sum_rule (scale hf A) (scale hg 2)
  rw [(sum_rule h.1 hu).2, h.2]
  simp only [deriv_const_mul_field', deriv_const_mul_field]

theorem time_rule {f u v : ℝ → ℝ}
    (hf : TwiceAt f 0) (hu : TwiceAt u 0) (hv : TwiceAt v 0) (A C P Q : ℝ) :
    deriv (deriv (fun s => A * f s + C + 2 * (P * u s + Q * v s))) 0 =
      A * deriv (deriv f) 0 + 2 * (P * deriv (deriv u) 0 + Q * deriv (deriv v) 0) := by
  have h := sum_rule (scale hu P) (scale hv Q)
  rw [(sum_rule (shift (scale hf A) C) (scale h.1 2)).2]
  simp only [deriv_add_const', deriv_const_mul_field', deriv_const_mul_field, h.2]

/-- The translated time primitive is twice differentiable at the origin.
The corner of the kernel is accounted for by the derivative of kernelSlope. -/
theorem time_integral {d : Data} {T : ℝ}
    (hV : ∀ i, Continuous (d.V i)) (hT : 0 < T) (q : Label) (i : Side) :
    TwiceAt (fun s => d.U T i (d.b.φ s q)) 0 := by
  let f : ℝ → ℝ := fun s => d.V i (d.b.φ s q)
  have hf : Continuous f :=
    (hV i).comp (d.b.continuousFlow.comp (Continuous.prodMk_left q))
  have he : (fun s => d.U T i (d.b.φ s q)) = TimeFTC.kernelOrbit f T := by
    funext s
    unfold Data.U kernelPotential
    simp only [← d.b.flow]
    exact TimeFTC.kernel_eq hf hT s
  rw [he]
  constructor
  · exact Filter.Eventually.of_forall fun s =>
      (TimeFTC.potential_deriv hf hT s).differentiableAt
  · have hd : deriv (TimeFTC.kernelOrbit f T) = TimeFTC.kernelSlope f T :=
      funext fun s => (TimeFTC.potential_deriv hf hT s).deriv
    rw [hd]
    exact (TimeFTC.slope_deriv_zero hf hT).differentiableAt

/-- The radial primitive is twice differentiable for continuous sources. -/
theorem radial_integral {d : Data} {T : ℝ}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (b : Filling d T) (q : Label) (x : ℝ) :
    TwiceAt (fun y => d.radialPrimitive T b.B y q) x := by
  let f : ℝ → ℝ := fun r => d.Q₃ T r q - b.B r q
  have hf : Continuous f :=
    (corrected_radial_continuous htrim hβ T q).sub (b.radial_continuous q)
  change TwiceAt (fun y => 2 * (∫ r in (0 : ℝ)..y, (y-r) * f r)) x
  constructor
  · refine Filter.Eventually.of_forall fun y => ?_
    have hg : Continuous (fun r => r * f r) := continuous_id.mul hf
    have he : (fun z => 2 * (∫ r in (0 : ℝ)..z, (z-r) * f r)) =
        (fun z => 2 * (z * (∫ r in (0 : ℝ)..z, f r) - (∫ r in (0 : ℝ)..z, r * f r))) := by
      funext z
      rw [triangular_split hf z]
    rw [he]
    have ha := (hf.integral_hasStrictDerivAt 0 y).hasDerivAt
    have hb := (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
    exact ((((hasDerivAt_id' y).fun_mul ha).fun_sub hb).const_mul 2).differentiableAt
  · rw [triangular_deriv hf]
    exact ((hf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul 2).differentiableAt

end TwiceAt

/-- A second flow derivative is a second derivative of the same orbit
function. Translation of the derivative uses only the flow law. -/
theorem along_twice_curve (a : Cylinder) (q : Label) (v : Label → ℝ) :
    along a.φ (along a.φ v) q = deriv (deriv (fun s => v (a.φ s q))) 0 := by
  have he : (fun s => along a.φ v (a.φ s q)) = deriv (fun s => v (a.φ s q)) := by
    funext s
    unfold along
    have hfun : (fun y => v (a.φ y (a.φ s q))) =
        (fun y => v (a.φ (y + s) q)) := by
      funext y
      rw [a.flow]
    rw [hfun, deriv_comp_add_const (fun y => v (a.φ y q)) s (0 : ℝ), zero_add]
  change deriv (fun s => along a.φ v (a.φ s q)) 0 = _
  rw [he]

namespace ComponentData

/-- The mixed component scales by a constant. For real-valued functions
the derivative commutes with scalar multiplication even when the scalar
is zero. Only equality on a neighborhood of the regular point is used. -/
theorem mixed {d : Data} {l : Lift} {T t : ℝ}
    (h : ComponentData d l) (hT : 0 < T) (b : Filling d T) (ht : regular t) (q : Label) :
    deriv (fun r => along d.b.φ (d.b.pull (second d l T b.B) d.b.T d.b.X r) q) t =
    d.scale * deriv (fun r => along d.b.φ (d.b.pull d.kBand d.b.T d.b.X r) q) t := by
  have he : (fun r => along d.b.φ (d.b.pull (second d l T b.B) d.b.T d.b.X r) q)
      =ᶠ[𝓝 t] (fun r => d.scale * along d.b.φ (d.b.pull d.kBand d.b.T d.b.X r) q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hfun : d.b.pull (second d l T b.B) d.b.T d.b.X r =
        (fun p => d.scale * d.b.pull d.kBand d.b.T d.b.X r p) :=
      funext (h.tx T hT b r hr)
    rw [hfun]
    unfold along
    rw [deriv_const_mul_field]
  exact he.deriv_eq.trans (deriv_const_mul_field d.scale)

theorem radial {d : Data} {l : Lift} {T t : ℝ}
    (h : ComponentData d l)
    (htrim : ∀ q : Label, Continuous (fun y => d.trimmed y q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (hT : 0 < T) (b : Filling d T)
    (ht : regular t) (q : Label) :
    deriv (fun y => deriv (fun r => d.b.pull (second d l T b.B) d.b.X d.b.X r q) y) t =
      d.scale * deriv (fun y => deriv (fun r => d.b.pull d.kBand d.b.X d.b.X r q) y) t +
      2 * deriv (deriv d.F) t + deriv (deriv (fun r => d.radialPrimitive T b.B r q)) t := by
  have he : (fun r => d.b.pull (second d l T b.B) d.b.X d.b.X r q)
      =ᶠ[𝓝 t] (fun r => d.scale * d.b.pull d.kBand d.b.X d.b.X r q + 2 * d.F r +
        d.radialPrimitive T b.B r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact h.xx T hT b r hr q
  exact he.deriv.deriv_eq.trans (TwiceAt.radial_rule (h.radialBand t ht q)
    (h.conformal t ht) (TwiceAt.radial_integral htrim hβ b q t) d.scale)

theorem temporal {d : Data} {l : Lift} {T t : ℝ}
    (h : ComponentData d l) (hV : ∀ i, Continuous (d.V i))
    (hT : 0 < T) (b : Filling d T) (ht : regular t) (q : Label) :
    along d.b.φ (along d.b.φ (d.b.pull (second d l T b.B) d.b.T d.b.T t)) q =
      d.scale * along d.b.φ (along d.b.φ (d.b.pull d.kBand d.b.T d.b.T t)) q +
      2 * (d.β .minus t * along d.b.φ (along d.b.φ (d.U T .minus)) q +
           d.β .plus t * along d.b.φ (along d.b.φ (d.U T .plus)) q) := by
  have he : (fun s => d.b.pull (second d l T b.B) d.b.T d.b.T t (d.b.φ s q)) =
      (fun s => d.scale * d.b.pull d.kBand d.b.T d.b.T t (d.b.φ s q) + 2 * d.F t +
        2 * (d.β .minus t * d.U T .minus (d.b.φ s q) +
             d.β .plus t * d.U T .plus (d.b.φ s q))) := by
    funext s
    exact h.tt T hT b t ht (d.b.φ s q)
  simp only [along_twice_curve d.b q]
  rw [he]
  exact TwiceAt.time_rule (h.timeBand t ht q) (TwiceAt.time_integral hV hT q .minus)
    (TwiceAt.time_integral hV hT q .plus) d.scale (2 * d.F t) (d.β .minus t) (d.β .plus t)

end ComponentData

/-- Substitution of the three component identities into equation (1). -/
theorem linearization_of_components {d : Data} {l : Lift} {T : ℝ}
    (h : ComponentData d l) (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (hV : ∀ i, Continuous (d.V i))
    (hT : 0 < T) (b : Filling d T) : Linearization d l T b.B := by
  intro t q ht
  unfold Data.band Cylinder.lin
  rw [h.mixed hT b ht q, h.radial htrim hβ hT b ht q, h.temporal hV hT b ht q]
  poly_close

/-!
# The elementary lifts of Section 13

On the regular cylinder, dt and α are the metric duals of T and X.
The pullback of each rank-one tensor is computed directly in coordinates.
This is pointwise algebra. Smoothness across charts and at the two cores
remains a condition on the geometric construction.
-/

namespace Atlas

/-- The coordinate row of the covector g(u, ·). -/
def dualRow (g : Tensor) (c : Chart) (p u : X) : X :=
  fun j => ∑ i, g c p i j * u i

theorem dualRow_contract (g : Tensor) (c : Chart) (p u v : X) :
    (∑ j, dualRow g c p u j * v j) = eval g c p u v := by
  unfold dualRow eval
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem eval_rank_one (g k : Tensor) (c : Chart) (p w x y : X) (a : ℝ)
    (hk : ∀ i j, k c p i j = a * dualRow g c p w i * dualRow g c p w j) :
    eval k c p x y = a * eval g c p w x * eval g c p w y := by
  rw [← dualRow_contract g c p w x, ← dualRow_contract g c p w y]
  unfold eval
  rw [Finset.mul_sum _ _ a, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hk]
  ring

theorem eval_diagonal_sum (g : Tensor) (c : Chart) (p u v : X) :
    eval g c p (u+v) (u+v) =
      eval g c p u u + eval g c p u v + eval g c p v u + eval g c p v v := by
  unfold eval
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

end Atlas

/-- Polarizing the known squared lengths gives all four pairings. -/
theorem Background.Model.flat_gram {d : Data} (m : Background.Model d)
    (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull d.g d.b.T d.b.T t q = 1 ∧ d.b.pull d.g d.b.X d.b.X t q = 1 ∧
    d.b.pull d.g d.b.T d.b.X t q = 0 ∧ d.b.pull d.g d.b.X d.b.T t q = 0 := by
  have h₁ := Background.model_flat_pair m t q 1 0 ht
  have h₂ := Background.model_flat_pair m t q 0 1 ht
  have h₃ := Background.model_flat_pair m t q 1 1 ht
  norm_num [one_smul, zero_smul] at h₁ h₂ h₃
  rw [Atlas.eval_diagonal_sum, h₁, h₂,
    m.initial.eval_symm _ _ (d.b.X t q) (d.b.T t q)] at h₃
  unfold Cylinder.pull
  refine ⟨h₁, h₂, by linarith only [h₃], ?_⟩
  rw [m.initial.eval_symm]
  linarith only [h₃]

/-- The two second derivatives of the band tensor used in equation (1). -/
structure BandRegularity (d : Data) : Prop where
  radial : ∀ t, regular t → ∀ q, TwiceAt (fun y =>
      d.b.pull d.kBand d.b.X d.b.X y q) t
  time : ∀ t, regular t → ∀ q, TwiceAt (fun s =>
      d.b.pull d.kBand d.b.T d.b.T t (d.b.φ s q)) 0

/-- Elementary lift formulas at regular points. No smooth extension of an
arbitrary scalar is assumed. Only the fields used in the construction
must produce a smooth family. -/
structure LiftComponents (d : Data) (l : Lift) : Prop where
  radial : ∀ t, regular t → ∀ q i j,
    l.radial d.F d.g (d.b.chart t q) (d.b.point t q) i j =
      d.F t * d.g (d.b.chart t q) (d.b.point t q) i j
  dtSq : ∀ f t, regular t → ∀ q i j,
    l.dtSq f (d.b.chart t q) (d.b.point t q) i j =
      f t q * Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.T t q) i *
        Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.T t q) j
  alphaSq : ∀ f t, regular t → ∀ q i j,
    l.alphaSq f (d.b.chart t q) (d.b.point t q) i j =
      f t q * Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.X t q) i *
        Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.X t q) j
  band : BandRegularity d
  conformal : ∀ t, regular t → TwiceAt d.F t

namespace LiftComponents

theorem pull_radial {d : Data} {l : Lift} (h : LiftComponents d l)
    (u v : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull (l.radial d.F d.g) u v t q = d.F t * d.b.pull d.g u v t q := by
  unfold Cylinder.pull Atlas.eval
  simp only [Finset.mul_sum, h.radial t ht q, mul_assoc]

theorem eval_second (d : Data) (l : Lift) (T : ℝ) (B : FieldOnCylinder)
    (c : Atlas.Chart) (p u v : Atlas.X) :
    Atlas.eval (second d l T B) c p u v =
      d.scale * Atlas.eval d.kBand c p u v + 2 * Atlas.eval (l.radial d.F d.g) c p u v +
      Atlas.eval (l.dtSq (timeCorrection d T)) c p u v +
      Atlas.eval (l.alphaSq (d.radialPrimitive T B)) c p u v := by
  simp only [Atlas.eval, second, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  poly_close

theorem pull_second {d : Data} {l : Lift} (h : LiftComponents d l)
    (T : ℝ) (B : FieldOnCylinder) (u v : ℝ → Label → Atlas.X)
    (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull (second d l T B) u v t q =
      d.scale * d.b.pull d.kBand u v t q + 2 * (d.F t * d.b.pull d.g u v t q) +
      timeCorrection d T t q * d.b.pull d.g d.b.T u t q * d.b.pull d.g d.b.T v t q +
      d.radialPrimitive T B t q * d.b.pull d.g d.b.X u t q * d.b.pull d.g d.b.X v t q := by
  rw [← h.pull_radial u v t q ht]
  unfold Cylinder.pull
  rw [eval_second, Atlas.eval_rank_one _ _ _ _ _ _ _ _ (h.dtSq (timeCorrection d T) t ht q),
    Atlas.eval_rank_one _ _ _ _ _ _ _ _ (h.alphaSq (d.radialPrimitive T B) t ht q)]

theorem components {d : Data} {l : Lift} (h : LiftComponents d l)
    (m : Background.Model d) : ComponentData d l := by
  refine ⟨?_, ?_, ?_, h.band.radial, h.band.time, h.conformal⟩
  all_goals
    intro T _ b t ht q
    obtain ⟨htt, hxx, htx, hxt⟩ := m.flat_gram t q ht
    rw [h.pull_second _ _ _ _ t q ht]
    simp only [htt, hxx, htx, hxt, mul_one, mul_zero, add_zero]

end LiftComponents

/-- Regular inverse coordinates in a given chart, including the chart
vectors of the two distinguished fields. The cores are represented by
`none`. The equal conformal endpoint values let us use F(0) on both. -/
structure OrbitPoint where
  t : ℝ
  q : Label
  T : Atlas.X
  X : Atlas.X

def OrbitPoint.move (L : Atlas.X →L[ℝ] Atlas.X) (a : OrbitPoint) : OrbitPoint :=
  ⟨a.t, a.q, L a.T, L a.X⟩

structure OrbitCoordinates (b : Cylinder) where
  read : Atlas.Chart → Atlas.X → Option OrbitPoint
  recover : ∀ t q, regular t → read (b.chart t q) (b.point t q) =
    some ⟨t, q, b.T t q, b.X t q⟩
  base : ∀ a v p, Atlas.z p ≠ 0 →
    read (!a, v) (Atlas.changeBase v p) =
      (read (a, v) p).map (OrbitPoint.move (fderiv ℝ (Atlas.changeBase v) p))
  fiber : ∀ a v p, Atlas.w p ≠ 0 →
    read (a, !v) (Atlas.changeFiber p) =
      (read (a, v) p).map (OrbitPoint.move (fderiv ℝ Atlas.changeFiber p))

/-- A chart only has to encode one regular label for each point of the
cylinder. Transport of the two distinguished vectors will follow from
the derivative cocycle for the four charts. -/
def Cylinder.RegularInjective (b : Cylinder) : Prop :=
  ∀ {s t : ℝ} {p q : Label}, regular s → regular t →
    Atlas.SamePoint (b.chart s p) (b.point s p) (b.chart t q) (b.point t q) →
      s = t ∧ p = q

namespace OrbitCoordinates
open Atlas

def liesOver (b : Cylinder) (c : Chart) (p : X) (a : ℝ × Label) : Prop :=
  regular a.1 ∧ SamePoint (b.chart a.1 a.2) (b.point a.1 a.2) c p

def inChart (b : Cylinder) (c : Chart) (a : ℝ × Label) : OrbitPoint :=
  OrbitPoint.move (fderiv ℝ (chartChange (b.chart a.1 a.2) c) (b.point a.1 a.2))
    ⟨a.1, a.2, b.T a.1 a.2, b.X a.1 a.2⟩

def readAt (b : Cylinder) (c : Chart) (p : X) : Option OrbitPoint := by
  classical
  exact if h : ∃ a, liesOver b c p a then some (inChart b c (Classical.choose h)) else none

theorem readAt_known {b : Cylinder} (hi : b.RegularInjective)
    {c : Chart} {p : X} {a : ℝ × Label} (ha : liesOver b c p a) :
    readAt b c p = some (inChart b c a) := by
  have hex : ∃ x, liesOver b c p x := ⟨a, ha⟩
  have hx := Classical.choose_spec hex
  have hu := hi hx.1 ha.1 (hx.2.trans ha.2.symm)
  have he : Classical.choose hex = a := Prod.ext hu.1 hu.2
  rw [readAt, dif_pos hex, he]

theorem readAt_change {b : Cylinder} (hi : b.RegularInjective)
    {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    readAt b d q = (readAt b c p).map (OrbitPoint.move (fderiv ℝ (chartChange c d) p)) := by
  by_cases hex : ∃ a, liesOver b c p a
  · obtain ⟨a, ha⟩ := hex
    have hb : liesOver b d q a := ⟨ha.1, ha.2.trans h⟩
    obtain ⟨hc, hp⟩ := samePoint_iff_change.mp ha.2
    have hd := (samePoint_iff_change.mp hb.2).1
    have hcomp := chartChange_derivative_cocycle hc hd
    rw [hp] at hcomp
    rw [readAt_known hi ha, readAt_known hi hb, Option.map_some]
    unfold inChart
    rw [← hcomp]
    rfl
  · have he : ¬∃ a, liesOver b d q a := by
      rintro ⟨a, ha⟩
      exact hex ⟨a, ha.1, ha.2.trans h.symm⟩
    rw [readAt, dif_neg he, readAt, dif_neg hex]
    rfl

/-- A concrete choice of inverse coordinates, defined without a choice
of chart representative beyond the data of the cylinder itself. -/
def of_injective {b : Cylinder} (hi : b.RegularInjective) : OrbitCoordinates b where
  read := readAt b
  recover := by
    intro t q ht
    have ha : liesOver b (b.chart t q) (b.point t q) (t,q) :=
      ⟨ht, SamePoint.refl _ _⟩
    rw [readAt_known hi ha]
    simp only [inChart, chartChange_refl, fderiv_id, OrbitPoint.move]
    rfl
  base := by
    intro a v p hp
    have he : chartChange (a,v) (!a,v) = changeBase v := by
      funext x
      cases a <;> simp [chartChange, acrossBase, acrossFiber]
    rw [readAt_change hi (SamePoint.base a v p hp), he]
  fiber := by
    intro a v p hp
    have he : chartChange (a,v) (a,!v) = changeFiber := by
      funext x
      cases v <;> simp [chartChange, acrossBase, acrossFiber]
    rw [readAt_change hi (SamePoint.fiber a v p hp), he]

def radialTime {b : Cylinder} (r : OrbitCoordinates b) (c : Chart) (p : X) : ℝ :=
  match r.read c p with
  | none => 0
  | some a => a.t

/-- Scalar times the square of the metric dual, zero on the cores. -/
def square {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor) (U : OrbitPoint → X)
    (f : FieldOnCylinder) : Tensor := fun c p i j =>
  match r.read c p with
  | none => 0
  | some a => f a.t a.q * dualRow g c p (U a) i * dualRow g c p (U a) j

def lift {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor) : Lift where
  radial F k c p i j := F (r.radialTime c p) * k c p i j
  dtSq := r.square g OrbitPoint.T
  alphaSq := r.square g OrbitPoint.X

theorem formulas {d : Data} (r : OrbitCoordinates d.b) (hb : BandRegularity d)
    (hf : ConformalData d.F) : LiftComponents d (r.lift d.g) := by
  refine ⟨?_, ?_, ?_, hb, fun t _ => ⟨Filter.Eventually.of_forall hf.diff, hf.diff' t⟩⟩
  · intro t ht q i j
    simp only [lift, radialTime, r.recover t q ht]
  · intro f t ht q i j
    simp only [lift, square, r.recover t q ht]
  · intro f t ht q i j
    simp only [lift, square, r.recover t q ht]

theorem square_eval {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor)
    (U : OrbitPoint → X) (f : FieldOnCylinder) (c : Chart) (p u v : X) :
    eval (r.square g U f) c p u v =
    match r.read c p with
    | none => 0
    | some a => f a.t a.q * eval g c p (U a) u * eval g c p (U a) v := by
  cases h : r.read c p with
  | none => simp [eval, square, h]
  | some a =>
    exact eval_rank_one g (r.square g U f) c p (U a) u v (f a.t a.q)
      (by intro i j; simp only [square, h])

theorem square_compatible {b : Cylinder} (r : OrbitCoordinates b) {g : Tensor}
    (hg : Compatible g) (U : OrbitPoint → X)
    (hu : ∀ L a, U (OrbitPoint.move L a) = L (U a))
    (f : FieldOnCylinder) : Compatible (r.square g U f) := by
  constructor
  · intro a v p hp x y
    rw [r.square_eval, r.square_eval, r.base a v p hp]
    cases r.read (a, v) p with
    | none => rfl
    | some w =>
      simp only [Option.map_some, hu, hg.1 a v p hp]
      rfl
  · intro a v p hp x y
    rw [r.square_eval, r.square_eval, r.fiber a v p hp]
    cases r.read (a, v) p with
    | none => rfl
    | some w =>
      simp only [Option.map_some, hu, hg.2 a v p hp]
      rfl

theorem radial_eval {b : Cylinder} (r : OrbitCoordinates b) (g k : Tensor)
    (F : ℝ → ℝ) (c : Chart) (p x y : X) :
    eval ((r.lift g).radial F k) c p x y = F (r.radialTime c p) * eval k c p x y := by
  simp only [eval, lift, Finset.mul_sum, mul_assoc]

theorem radial_compatible {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor)
    {k : Tensor} (hk : Compatible k) (F : ℝ → ℝ) :
    Compatible ((r.lift g).radial F k) := by
  constructor
  · intro a v p hp x y
    rw [r.radial_eval, r.radial_eval, hk.1 a v p hp]
    unfold radialTime
    rw [r.base a v p hp]
    cases r.read (a, v) p <;> rfl
  · intro a v p hp x y
    rw [r.radial_eval, r.radial_eval, hk.2 a v p hp]
    unfold radialTime
    rw [r.fiber a v p hp]
    cases r.read (a, v) p <;> rfl

/-- Compatibility of the whole order-two tensor on all chart overlaps,
including at the cores. Smoothness there is a separate analytic issue. -/
theorem second_compatible {d : Data} (r : OrbitCoordinates d.b)
    (hg : Compatible d.g) (hk : Compatible d.kBand) (T : ℝ) (B : FieldOnCylinder) :
    Compatible (second d (r.lift d.g) T B) := by
  have hr := r.radial_compatible d.g hg d.F
  have ht : Compatible ((r.lift d.g).dtSq (timeCorrection d T)) :=
    r.square_compatible hg OrbitPoint.T (fun _ _ => rfl) _
  have hx : Compatible ((r.lift d.g).alphaSq (d.radialPrimitive T B)) :=
    r.square_compatible hg OrbitPoint.X (fun _ _ => rfl) _
  constructor
  · intro a v p hp x y
    rw [LiftComponents.eval_second, LiftComponents.eval_second,
      hk.1 a v p hp x y, hr.1 a v p hp x y, ht.1 a v p hp x y, hx.1 a v p hp x y]
  · intro a v p hp x y
    rw [LiftComponents.eval_second, LiftComponents.eval_second,
      hk.2 a v p hp x y, hr.2 a v p hp x y, ht.2 a v p hp x y, hx.2 a v p hp x y]

end OrbitCoordinates

/-- Fix the lift directly from the regular cylinder, transporting its
inverse labels by the atlas cocycle. -/
def Data.canonicalLift (d : Data) (hi : d.b.RegularInjective) : Lift :=
  (OrbitCoordinates.of_injective hi).lift d.g

theorem Data.canonical_components (d : Data) (hi : d.b.RegularInjective)
    (hb : BandRegularity d) (hf : ConformalData d.F) (m : Background.Model d) :
    ComponentData d (d.canonicalLift hi) :=
  ((OrbitCoordinates.of_injective hi).formulas hb hf).components m

/-!
# Remaining geometric inputs

The arithmetic, integration, averaging and filling lemmas feed into this
reduction. No declaration in this module asserts the existence of the
geometric inputs. The target is independently fixed in Standard.
-/
structure InputBounds (d : Data) (r : Reference) (b : Budget d)
    (a : Label → Angular) : Prop where
  continuousQ : ∀ i, Continuous (moment i d.Q)
  continuousBand : ∀ i, Continuous (moment i d.band)
  source : RegularSource d
  cutoff : CutoffData d
  integrableQ : ∀ i q, IntervalIntegrable (fun t => weight i t * d.Q t q) volume 0 Real.pi
  integrableBand : ∀ i q, IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi
  window : Matched r → ∀ i, endWindow d (moment i d.Q) b.low
  lower : ∀ i q, -b.bound ≤ moment i d.Q q
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  angularContinuous : ∀ i, Continuous (fun q => (a q).value i)
  angularInvariant : ∀ i t q, (a (d.b.φ t q)).value i = (a q).value i
  prefixes : ∀ i, smallPrefixes d.b (bandError d a i)
  trim : TrimControl d b

theorem InputBounds.smoothTrim {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) : SmoothTrimmed d :=
  h.source.trimmed h.cutoff

theorem InputBounds.radial {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) (q : Label) :
    Continuous (fun t => d.trimmed t q) :=
  h.smoothTrim.continuous.comp (Continuous.prodMk_left q)

theorem InputBounds.pointwise {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) :
    PointwiseFacts d r b a :=
  ⟨h.continuousQ, h.continuousBand, continuousV_of_trimmed h.smoothTrim.continuous,
   h.integrableQ, h.integrableBand, h.window, h.lower, h.glue, h.amplitude,
   uniformBand_of_prefixes h.continuousBand h.angularContinuous h.angularInvariant h.prefixes,
   fun i q => trim_control h.trim i q (h.integrableQ i q) (h.integrableBand i q) (h.radial q)⟩

def InteriorSupport (v : FieldOnCylinder) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi-a < t → v t q = 0

theorem time_support {d : Data} (h : d.β = Fill.beta) (T : ℝ) :
    InteriorSupport (timeCorrection d T) := by
  obtain ⟨a, ha, he⟩ := Fill.beta_support
  refine ⟨a,ha,?_⟩
  intro t q ht
  simp [timeCorrection, h, he t ht]

end Twisted

/-! Conversion to the Mathlib predicates in StandardTarget. -/

namespace Twisted.Atlas

theorem IsMetric.inverse_eq {g h : Tensor} (hg : IsMetric g h) :
    inverseField g = h := by
  funext c p i j
  have hr : matrixAt g c p * matrixAt h c p = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hg.inverse c p a b
  unfold inverseField
  rw [Matrix.inv_eq_right_inv hr]
  rfl

theorem IsMetric.posDef {g h : Tensor} (hg : IsMetric g h) (c : Chart) (p : X) :
    (matrixAt g c p).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact hg.symmetry c p j i
  · intro u hu
    have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
        eval g c p u u := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      unfold eval
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      change u i * (g c p i j * u j) = g c p i j * u i * u j
      ring
    rw [he]
    exact hg.definite c p u hu

/-- If all minors vanished, the relation with coefficients (vᵢ, −uᵢ)
would imply uᵢ = 0 for every i. -/
theorem minor_of_independent (u v : X) (h : LinearIndependent ℝ ![u, v]) :
    ∃ i j : I4, u i * v j ≠ u j * v i := by
  by_contra hn
  have he : ∀ i j : I4, u i * v j = u j * v i := by
    intro i j
    by_contra hij
    exact hn ⟨i, j, hij⟩
  have hu : u ≠ 0 := LinearIndependent.ne_zero (0 : Fin 2) h
  apply hu
  funext i
  let a : Fin 2 → ℝ := ![v i, -(u i)]
  have hz : (∑ k : Fin 2, a k • (![u, v] k)) = (0 : X) := by
    rw [Fin.sum_univ_two]
    funext j
    change v i * u j + -(u i) * v j = 0
    rw [neg_mul, he i j, mul_comm (v i)]
    exact add_neg_cancel _
  have hi : -(u i) = 0 := Fintype.linearIndependent_iff.mp h a hz 1
  exact neg_eq_zero.mp hi

theorem standard_of_atlas (ht : Target) : StandardTarget := by
  obtain ⟨g, h, hg, hp⟩ := ht
  refine ⟨g, ?_, hg.transition, hg.posDef, ?_⟩
  · intro c i j
    exact contDiff_infty.mpr (hg.smooth c i j)
  · intro c p u v hi
    rw [hg.inverse_eq]
    exact hp ⟨c, p, u, v, minor_of_independent u v hi⟩

end Twisted.Atlas

/-!
# Right k-rotation of the spin sphere

Write the quaternion coordinates in the order (1,i,j,k). Right multiplication
by exp(tk) rotates two orthogonal pairs. Its restriction to the unit sphere
is a smooth flow, preserves the round Clairaut function and has period 2π.
-/

namespace Twisted.Hopf

def generator (x : Atlas.X) : Atlas.X := ![-x 3, x 2, -x 1, x 0]

def rotate (t : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos t • x + Real.sin t • generator x

@[simp] theorem gen0 (x : Atlas.X) : generator x 0 = -x 3 := rfl
@[simp] theorem gen1 (x : Atlas.X) : generator x 1 = x 2 := rfl
@[simp] theorem gen2 (x : Atlas.X) : generator x 2 = -x 1 := rfl
@[simp] theorem gen3 (x : Atlas.X) : generator x 3 = x 0 := rfl

theorem rotate_pair (t x y : ℝ) :
    (Real.cos t*x - Real.sin t*y)^2 + (Real.cos t*y + Real.sin t*x)^2 = x^2+y^2 := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x^2+y^2) := by poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem rotate_outer (t : ℝ) (x : Atlas.X) :
    (rotate t x 0)^2 + (rotate t x 3)^2 = x 0 ^ 2 + x 3 ^ 2 := by
  simpa [rotate, generator, sub_eq_add_neg] using rotate_pair t (x 0) (x 3)

theorem rotate_inner (t : ℝ) (x : Atlas.X) :
    (rotate t x 2)^2 + (rotate t x 1)^2 = x 2 ^ 2 + x 1 ^ 2 := by
  simpa [rotate, generator, sub_eq_add_neg] using rotate_pair t (x 2) (x 1)

theorem rotate_sq (t : ℝ) (x : Atlas.X) :
    (∑ i : Fin 4, (rotate t x i)^2) = ∑ i : Fin 4, x i ^ 2 := by
  simp only [Fin.sum_univ_succ]
  change (rotate t x 0)^2 + ((rotate t x 1)^2 + ((rotate t x 2)^2 +
      ((rotate t x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [rotate_inner t x,rotate_outer t x]

def spin (t : ℝ) (q : Label) : Label :=
  ⟨rotate t q.val, (rotate_sq t q.val).trans q.property⟩

theorem spin_zero (q : Label) : spin 0 q = q := by
  apply Subtype.ext
  simp [spin,rotate]

theorem spin_add (s t : ℝ) (q : Label) : spin (s+t) q = spin s (spin t q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spin, rotate, Real.sin_add, Real.cos_add] <;> poly_close

theorem spin_period (q : Label) : Function.Periodic (fun t => spin t q) (2*Real.pi) := by
  have he : spin (2*Real.pi) q = q := by
    apply Subtype.ext
    simp [spin,rotate]
  intro t
  exact (spin_add t _ q).trans (congrArg (spin t) he)

theorem spin_half (q : Label) : (spin Real.pi q).val = -q.val := by simp [spin,rotate]

theorem spin_conserved (t : ℝ) (q : Label) :
    roundClairaut (spin t q) = roundClairaut q := by
  dsimp only [roundClairaut,spin]
  linarith only [rotate_inner t q.val,rotate_outer t q.val]

theorem generator_smooth (n : ℕ) : ContDiff ℝ n generator := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [generator] <;> fun_prop

theorem rotate_smooth (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × Atlas.X => rotate p.1 p.2) :=
  (contDiff_fst.cos.smul contDiff_snd).add
    (contDiff_fst.sin.smul ((generator_smooth n).comp contDiff_snd))

theorem spin_continuous : Continuous (fun p : ℝ × Label => spin p.1 p.2) := by
  have h := (rotate_smooth 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun p : ℝ × Label => (p.1,p.2.val))
  exact h.subtype_mk _

theorem spin_hasDerivAt (q : Label) (t : ℝ) :
    HasDerivAt (fun s => (spin s q).val) (generator (spin t q).val) t := by
  have hd := ((Real.hasDerivAt_cos t).smul_const q.val).add
    ((Real.hasDerivAt_sin t).smul_const (generator q.val))
  apply hd.congr_deriv
  funext i
  fin_cases i <;> simp [spin,rotate] <;> poly_close

end Twisted.Hopf

import Twisted.Assembly

/-!
# The time primitive in Section 13

Translate the two halves of the integral into moving intervals.
Only the endpoints and the polynomial weights are differentiated.
Continuity along the orbit is enough, even at a point where the time
kernel has a corner.
-/

noncomputable section
set_option autoImplicit false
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
  ring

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
  ring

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
      ring
    _ = ∫ x in (a + s)..(b + s), (x - (k + s)) ^ 2 * f x :=
      intervalIntegral.integral_comp_add_right (fun x => (x - (k + s)) ^ 2 * f x) s
    _ = ∫ x in (a + s)..(b + s),
          x ^ 2 * f x - 2 * (k + s) * (x * f x) + ((k + s) * (k + s)) * f x := by
      apply intervalIntegral.integral_congr
      intro x _
      change (x - (k + s)) ^ 2 * f x =
        x ^ 2 * f x - 2 * (k + s) * (x * f x) + ((k + s) * (k + s)) * f x
      ring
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
    ring
  have hr : (∫ x in (0 : ℝ)..T, (T - |x|) ^ 2 * f (x + s)) =
      secondMoment f 0 T T s := by
    rw [← second_integral hf]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hT.le] at hx
    change (T - |x|) ^ 2 * f (x + s) = (x - T) ^ 2 * f (x + s)
    rw [abs_of_nonneg hx.1]
    ring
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
  ring

/-- The two endpoint contributions at zero survive in the second derivative. -/
theorem slope_deriv_zero {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (kernelSlope f T) (f 0 - (∫ x in (-T)..T, f x) / (2 * T)) 0 := by
  have h := (first_deriv hf (-T) 0 (-T) 0).fun_add (first_deriv hf 0 T T 0)
  refine (h.div_const (2 * T)).congr_deriv ?_
  simp only [moving, add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-T) 0) (hf.intervalIntegrable (μ := volume) 0 T)]
  field_simp [hT.ne']
  ring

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

theorem timeEquation_of_trimmed {d : Data} {T : ℝ}
    (hc : Continuous (Function.uncurry d.trimmed)) (hT : 0 < T) :
    TimeEquation d T :=
  timeEquation_of_continuous (continuousV_of_trimmed hc) hT

end Twisted
end

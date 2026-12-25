import Twisted.TimeFTC
import Twisted.RadialFTC

/-!
# Section 13. Evaluating the linear cylinder operator on the correction

The geometric input specifies three values of the lifted tensor on the
regular cylinder. It contains no derivatives of the correction tensor.
The derivatives of the two integral terms come from the fundamental
theorem of calculus. Differentiating sums uses explicit regularity data.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted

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
  ring

end Twisted
end

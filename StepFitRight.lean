import StepRight
import StepFactor
import StepFieldSmooth
import StepMirror
import StepRescale

/-!
# Smooth rescaled remainders in the reflected collar

The rescaled coordinate z = r/δ is independent of r in the ambient
extensions. The matching takes place between fields whose leading terms
already agree. Thus the cutoff acts only on the two cubic remainders.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.First9

open Filter Topology Kernel9 PolarCalculation
open Gauge9 (A K I J dπ)
open End8 (plus)
open Rescale9 (Fits E Good orbit atWidth)
open scoped ContDiff

namespace Right

def lift (f : Atlas.X → ℝ) (p : E) := f (Hopf.rotate (-p.1) p.2.2.2)
def blend (p : E) := Real.smoothTransition (p.2.2.1-1)

theorem lift_smooth {f : Atlas.X → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (lift f) :=
  hf.comp ((Hopf.rotate_smooth 2).comp (f := fun p : E => (-p.1,p.2.2.2)) (by fun_prop))

theorem blend_smooth : ContDiff ℝ 2 blend :=
  (contDiff_infty.mp Real.smoothTransition.contDiff 2).comp
    (f := fun p : E => p.2.2.1-1) (by fun_prop)

def F (L N O U : ℝ → ℝ) (D H Y : Atlas.X → ℝ) (p : E) :=
  let t := p.2.1
  (1-blend p) * (-quadCoeff t (L t) (N t) (O t) (lift D p) (lift H p) (-18/5 * lift Y p)) +
    blend p * (2*U t * lift Y p)

def G (M N O V : ℝ → ℝ) (B H C Y : Atlas.X → ℝ) (p : E) :=
  let t := p.2.1
  (1-blend p) * linCoeff t (M t) (N t) (O t) (lift B p) (lift H p) (lift C p) +
    blend p * (2*V t * lift Y p)

private theorem near {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s z x, ContDiffAt ℝ 2 (fun p : E => f p.2.1) (s,t,z,x) := by
  filter_upwards [(contDiffAt_infty.mp hf 2).eventually (by norm_num)] with t ht
  intro s z x
  exact ht.comp (f := fun p : E => p.2.1) (s,t,z,x) (by fun_prop)

theorem good_F {L N O U : ℝ → ℝ} {D H Y : Atlas.X → ℝ}
    (hL : ContDiffAt ℝ ∞ L 0) (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hU : ContDiffAt ℝ ∞ U 0) (hD : ContDiff ℝ 2 D) (hH : ContDiff ℝ 2 H)
    (hY : ContDiff ℝ 2 Y) : Good (F L N O U D H Y) := by
  filter_upwards [near hL,near hN,near hO,near hU] with t h₁ h₂ h₃ h₄
  intro s z x
  have a := h₁ s z x
  have b := h₂ s z x
  have c := h₃ s z x
  have d := h₄ s z x
  have e := (lift_smooth hD).contDiffAt (x := (s,t,z,x))
  have f := (lift_smooth hH).contDiffAt (x := (s,t,z,x))
  have g := (lift_smooth hY).contDiffAt (x := (s,t,z,x))
  have h := blend_smooth.contDiffAt (x := (s,t,z,x))
  have ht : ContDiffAt ℝ 2 (fun p : E => p.2.1) (s,t,z,x) := by fun_prop
  have D₁ := ((b.sub a).add (((ht.pow 2).mul a).mul b)).mul e
  have D₂ := ((((c.sub (contDiffAt_const (c := (1:ℝ)))).sub
    ((ht.pow 2).mul (a.add c))).sub (((ht.pow 4).mul a).mul c)))
  have D₃ := (ht.mul a).mul ((contDiffAt_const (c := (-18/5:ℝ))).mul g)
  have raw := (D₁.add (((contDiffAt_const (c := (2:ℝ))).mul D₂).mul f)).sub D₃
  exact (((contDiffAt_const (c := (1:ℝ))).sub h).mul raw.neg).add
    (h.mul (((contDiffAt_const (c := (2:ℝ))).mul d).mul g))

theorem good_G {M N O V : ℝ → ℝ} {B H C Y : Atlas.X → ℝ}
    (hM : ContDiffAt ℝ ∞ M 0) (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hV : ContDiffAt ℝ ∞ V 0) (hB : ContDiff ℝ 2 B) (hH : ContDiff ℝ 2 H)
    (hC : ContDiff ℝ 2 C) (hY : ContDiff ℝ 2 Y) : Good (G M N O V B H C Y) := by
  filter_upwards [near hM,near hN,near hO,near hV] with t h₁ h₂ h₃ h₄
  intro s z x
  have a := h₁ s z x
  have b := h₂ s z x
  have c := h₃ s z x
  have d := h₄ s z x
  have e := (lift_smooth hB).contDiffAt (x := (s,t,z,x))
  have f := (lift_smooth hH).contDiffAt (x := (s,t,z,x))
  have g := (lift_smooth hC).contDiffAt (x := (s,t,z,x))
  have j := (lift_smooth hY).contDiffAt (x := (s,t,z,x))
  have h := blend_smooth.contDiffAt (x := (s,t,z,x))
  have ht : ContDiffAt ℝ 2 (fun p : E => p.2.1) (s,t,z,x) := by fun_prop
  have D₁ := ((c.add ((ht.pow 2).mul a)).add (((ht.pow 4).mul a).mul c)).mul e
  have D₂ := (((contDiffAt_const (c := (2:ℝ))).mul a).mul
    ((contDiffAt_const (c := (-1:ℝ))).add ((ht.pow 2).mul b))).mul f
  have D₃ := (((contDiffAt_const (c := (2:ℝ))).mul ht).mul a).mul g
  have raw := (D₁.add D₂).sub D₃
  exact (((contDiffAt_const (c := (1:ℝ))).sub h).mul raw).add
    (h.mul (((contDiffAt_const (c := (2:ℝ))).mul d).mul j))

end Right

theorem Right.lift_at {f : Atlas.X → ℝ} {g : Label → ℝ}
    (h : ∀ q : Label, f q.val = g q) (δ : ℝ) (q : Label) (s t : ℝ) :
    Right.lift f (Rescale9.point δ q s t) = g (Hopf.spin (-s) q) :=
  h (Hopf.spin (-s) q)

theorem Right.blend_at (δ : ℝ) (q : Label) (s t : ℝ) :
    Right.blend (Rescale9.point δ q s t) = Real.smoothTransition (t/δ-1) := rfl

theorem fits_right :
    Fits (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q)) := by
  obtain ⟨L,hL,eL⟩ := Factor9.f₁sq_factor
  obtain ⟨M,hM,eM⟩ := Factor9.f₂sq_factor
  obtain ⟨N,hN,eN⟩ := Factor9.G₁_factor
  obtain ⟨O,hO,eO⟩ := Factor9.G₂_factor
  obtain ⟨U,hU,eU⟩ := Factor9.targetW_factor
  obtain ⟨V,hV,eV⟩ := Factor9.targetW_reflected_factor
  obtain ⟨D,hD,eD⟩ := A_plus_smooth.alongI.alongK.spin (Real.pi/4)
  obtain ⟨H,hH,eH⟩ := A_plus_smooth.alongJ.spin (Real.pi/4)
  obtain ⟨B,hB,eB⟩ := A_plus_smooth.alongJ.alongK.spin (Real.pi/4)
  obtain ⟨J₀,hJ,eJ⟩ := A_plus_smooth.alongI.spin (Real.pi/4)
  obtain ⟨C,hC,eC⟩ := Gauge9.dπ_smooth y₂_smooth
  obtain ⟨Y,hY,eY⟩ := y₂_smooth
  obtain ⟨Z,hZ,eZ⟩ := y₁_smooth
  refine ⟨fun p => -18/5*y₂ p, fun p => 2*y₁ p, -1,
    Right.F L N O U D H Y, Right.G M N O V B J₀ C Z, y₂_smooth.const_mul _,
    y₁_smooth.const_mul _,Right.good_F hL hN hO hU (hD 2) (hH 2) (hY 2),
    Right.good_G hM hN hO hV (hB 2) (hJ 2) (hC 2) (hZ 2),?_⟩
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [Factor9.near_regular,hr,eL,eM,eN,eO,eU,eV] with t ht hr e₁ e₂ e₃ e₄ e₅ e₆
  intro δ hδ hδ' q s
  obtain ⟨hu,hv⟩ := right_interpolation hδ hδ' hr q s
  obtain ⟨hx,hy⟩ := right_expansion ht.1 hr e₁ e₂ e₃ e₄ (Hopf.spin (-s) q)
  have he : targetW (Real.pi-t) = -(t + t^3*V t) := by linarith only [e₆]
  rw [hx] at hu
  rw [hy] at hv
  constructor
  · rw [mirror,hu]
    simp only [leftW₁,orbit,neg_one_mul,atWidth,Right.F,Right.lift_at eD,Right.lift_at eH,
      Right.lift_at eY,Right.blend_at,RuRight,w₁,e₅,P]
    simp only [Rescale9.point]
    ring
  · rw [mirror,hv]
    simp only [leftW₂,orbit,neg_one_mul,atWidth,Right.G,Right.lift_at eB,Right.lift_at eJ,
      Right.lift_at eC,Right.lift_at eZ,Right.blend_at,RvRight,w₂,reflected,he,P]
    simp only [Rescale9.point]
    ring

end Twisted.First9
end

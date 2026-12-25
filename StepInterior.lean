import StepMatching
import StepFieldSmooth

/-! # Joint interior smoothness of the spin density
Both derivatives in each tilt block are taken on the open cylinder.
The determinant inequalities ensure the inverse block costs are smooth.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.PolarCalculation
open Kernel9 Filter Topology
open scoped ContDiff

def SmoothSpin (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, regular p.2 → ContDiffAt ℝ ∞ (Function.uncurry u) p

def SmoothTime (f : ℝ → ℝ) : Prop :=
  ∀ t, regular t → ContDiffAt ℝ ∞ f t

theorem SmoothTime.derivative {f : ℝ → ℝ} (h : SmoothTime f) : SmoothTime (deriv f) := by
  have hc : ContDiffOn ℝ ∞ f (Set.Ioo 0 Real.pi) := fun t ht => (h t ht).contDiffWithinAt
  exact fun _ ht => (hc.deriv_of_isOpen isOpen_Ioo (m:=∞) (by simp)).contDiffAt
    (Ioo_mem_nhds ht.1 ht.2)

theorem f₁_smooth : SmoothTime f₁ :=
  fun t ht => (Gauge9.f₁sq_smooth t ht).sqrt (Gauge9.f₁sq_pos ht).ne'

theorem f₂_smooth : SmoothTime f₂ :=
  fun t ht => (Gauge9.f₂sq_smooth t ht).sqrt (Gauge9.f₂sq_pos ht).ne'

theorem d₁_smooth : SmoothTime d₁ :=
  fun t ht => (f₁_smooth t ht).div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem d₂_smooth : SmoothTime d₂ :=
  fun t ht => (f₂_smooth t ht).div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem d₃_smooth : SmoothTime d₃ :=
  fun t ht => contDiffAt_const.div ((f₁_smooth t ht).mul (f₂_smooth t ht))
    (mul_ne_zero (f₁_pos ht).ne' (f₂_pos ht).ne')

theorem lam₁_smooth : SmoothTime lam₁ :=
  fun t ht => ((d₂_smooth t ht).add (d₃_smooth t ht)).sub (d₁_smooth t ht)

theorem lam₂_smooth : SmoothTime lam₂ :=
  fun t ht => ((d₃_smooth t ht).add (d₁_smooth t ht)).sub (d₂_smooth t ht)

theorem lam₃_smooth : SmoothTime lam₃ :=
  fun t ht => ((d₁_smooth t ht).add (d₂_smooth t ht)).sub (d₃_smooth t ht)

theorem rate₁_smooth : SmoothTime rate₁ :=
  fun t ht => (f₁_smooth.derivative t ht).div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem rate₂_smooth : SmoothTime rate₂ :=
  fun t ht => (f₂_smooth.derivative t ht).div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem rad₁_smooth : SmoothTime rad₁ :=
  fun t ht => (f₁_smooth.derivative.derivative t ht).neg.div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem rad₂_smooth : SmoothTime rad₂ :=
  fun t ht => (f₂_smooth.derivative.derivative t ht).neg.div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem ang₁_smooth : SmoothTime ang₁ :=
  fun t ht => ((contDiffAt_const.mul (d₁_smooth t ht)).mul (lam₁_smooth t ht)).sub
    ((lam₂_smooth t ht).mul (lam₃_smooth t ht))

theorem ang₂_smooth : SmoothTime ang₂ :=
  fun t ht => ((contDiffAt_const.mul (d₂_smooth t ht)).mul (lam₂_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (lam₁_smooth t ht))

theorem curv₁_smooth : SmoothTime curv₁ :=
  fun t ht => ((contDiffAt_const.mul (d₁_smooth t ht)).mul (rate₁_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (rate₂_smooth t ht))

theorem curv₂_smooth : SmoothTime curv₂ :=
  fun t ht => ((contDiffAt_const.mul (d₂_smooth t ht)).mul (rate₂_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (rate₁_smooth t ht))

theorem curv₃_smooth : SmoothTime curv₃ :=
  fun t ht => ((lam₂_smooth t ht).neg.mul (rate₁_smooth t ht)).sub
    ((lam₁_smooth t ht).mul (rate₂_smooth t ht))

theorem off₁_smooth : SmoothTime off₁ :=
  fun t ht => (curv₃_smooth t ht).sub (curv₁_smooth t ht)

theorem off₂_smooth : SmoothTime off₂ :=
  fun t ht => (curv₃_smooth t ht).sub (curv₂_smooth t ht)

namespace SmoothSpin
variable {u v : ℝ → ℝ → ℝ}

theorem field {F : FieldOnCylinder} (hf : RegularField F) (q : Label) :
    SmoothSpin (fun s t => F t (Hopf.spin s q)) := by
  obtain ⟨G,hG,eG⟩ := hf
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2,Hopf.rotate p.1 q.val)) :=
    contDiff_snd.prodMk ((contDiff_infty.mpr Hopf.rotate_smooth).comp
      (f:=fun p : ℝ × ℝ => (p.1,q.val)) (contDiff_fst.prodMk contDiff_const))
  intro p hp
  apply ((hG (p.2,Hopf.rotate p.1 q.val) hp).comp p hs.contDiffAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact (eG x.2 (Hopf.spin x.1 q) hx).symm

theorem dt (hu : SmoothSpin u) : SmoothSpin (fun s t => deriv (u s) t) := by
  intro p hp
  have hf := (hu p hp).fderiv_right (m:=∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c:=((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact ((hu x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) |>.deriv

theorem ds (hu : SmoothSpin u) : SmoothSpin (fun s t => deriv (fun z => u z t) s) := by
  intro p hp
  have hf := (hu p hp).fderiv_right (m:=∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c:=((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact ((hu x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (l:=Function.uncurry u) x.1 ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) |>.deriv

theorem time {f : ℝ → ℝ} (hf : SmoothTime f) : SmoothSpin (fun _ t => f t) :=
  fun p hp => (hf p.2 hp).comp p contDiffAt_snd

theorem const (a : ℝ) : SmoothSpin (fun _ _ => a) := fun _ _ => contDiffAt_const
theorem add (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t + v s t) :=
  fun p hp => (hu p hp).add (hv p hp)
theorem sub (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t - v s t) :=
  fun p hp => (hu p hp).sub (hv p hp)
theorem mul (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t * v s t) :=
  fun p hp => (hu p hp).mul (hv p hp)
theorem neg (hu : SmoothSpin u) : SmoothSpin (fun s t => -u s t) :=
  fun p hp => (hu p hp).neg
theorem sq (hu : SmoothSpin u) : SmoothSpin (fun s t => (u s t)^2) :=
  fun p hp => (hu p hp).pow 2
theorem div (hu : SmoothSpin u) (hv : SmoothSpin v)
    (hne : ∀ s t, regular t → v s t ≠ 0) : SmoothSpin (fun s t => u s t / v s t) :=
  fun p hp => (hu p hp).div (hv p hp) (hne p.1 p.2 hp)

theorem B {f : ℝ → ℝ} (hu : SmoothSpin u) (hf : SmoothTime f)
    (hp : ∀ {t}, regular t → 0 < f t) : SmoothSpin (spinB f u) :=
  hu.dt.div ((const 2).mul (time hf)) (fun _ _ h => mul_ne_zero two_ne_zero (hp h).ne')

theorem C₁ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinC₁ u v) :=
  (hu.ds.sub ((const 2).mul hv)).div (time f₁_smooth) (fun _ _ h => (f₁_pos h).ne')

theorem C₂ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinC₂ u v) :=
  (hv.ds.add ((const 2).mul hu)).div (time f₂_smooth) (fun _ _ h => (f₂_pos h).ne')

theorem G₁ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinG₁ u v) :=
  (hu.C₁ hv).dt.sub ((hu.B f₁_smooth f₁_pos).ds.sub
    ((time lam₃_smooth).mul (hv.B f₂_smooth f₂_pos)))

theorem G₂ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinG₂ u v) :=
  (hu.C₂ hv).dt.sub ((hv.B f₂_smooth f₂_pos).ds.add
    ((time lam₃_smooth).mul (hu.B f₁_smooth f₁_pos)))

theorem inverse_block {R c A : ℝ → ℝ} (hR : SmoothTime R) (hc : SmoothTime c)
    (hA : SmoothTime A) (hd : ∀ {t}, regular t → 0 < R t * A t - c t ^ 2)
    (hu : SmoothSpin u) (hv : SmoothSpin v) :
    SmoothSpin (fun s t => cost (R t) (c t) (A t) (u s t) (v s t)) := by
  have hr := time hR
  have ha := time hA
  have h := time hc
  have h₁ := ha.mul hu.sq
  have h₂ := (((const 2).mul h).mul hu).mul hv
  have h₃ := hr.mul hv.sq
  exact ((h₁.sub h₂).add h₃).div ((hr.mul ha).sub h.sq) (fun _ _ ht => (hd ht).ne')

theorem Q (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinQ u v) := by
  have hb := hu.B f₁_smooth f₁_pos
  have hc := hv.B f₂_smooth f₂_pos
  exact (((hb.sq.add hc.sq).sub
    (inverse_block rad₁_smooth off₁_smooth ang₁_smooth det₁_pos hb.dt (hu.G₂ hv))).sub
    (inverse_block rad₂_smooth off₂_smooth ang₂_smooth det₂_pos hc.dt (hu.G₁ hv).neg))

theorem continuous_open (hu : SmoothSpin u) :
    Continuous (fun p : First9.OpenTime × ℝ => u p.2 p.1.val) := by
  have h : Continuous (fun p : First9.OpenTime × ℝ => (p.2,p.1.val)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hu (p.2,p.1.val) p.1.property).continuousAt.comp (f:=fun p : First9.OpenTime × ℝ => (p.2,p.1.val)) h.continuousAt

end SmoothSpin
end Twisted.PolarCalculation

namespace Twisted.First9
open PolarCalculation Kernel9

theorem u_smooth (δ : ℝ) (q : Label) : SmoothSpin (u δ q) :=
  SmoothSpin.field ((ki_regular δ).sub li_regular) q

theorem v_smooth (δ : ℝ) (q : Label) : SmoothSpin (v δ q) :=
  SmoothSpin.field ((kj_regular δ).sub lj_regular) q

theorem matched_smooth (δ : ℝ) (q : Label) : SmoothSpin (matchedDensity δ q) :=
  (u_smooth δ q).Q (v_smooth δ q)

theorem density_smooth (q : Label) : SmoothSpin (RealMoments.density q) := by
  have h₁ := ((RegularField.const 2).mul (RegularField.radial W_smooth)).mul
    (RegularField.label y₁_smooth)
  have h₂ := ((RegularField.const (-2)).mul (Gauge9.radial_reflect W_smooth)).mul
    (RegularField.label y₂_smooth)
  exact (SmoothSpin.field h₁ q).Q (SmoothSpin.field h₂ q)

theorem interior (δ : ℝ) (q : Label) : Interior δ q := by
  have h := ((matched_smooth δ q).sub (density_smooth q)).continuous_open
  apply h.congr
  intro p
  rw [loss, if_pos (show 0 < p.1.val ∧ p.1.val < Real.pi from p.1.property)]

theorem width_of_bound {C ε : ℝ} (he : 0 < ε) (hC : 0 < C)
    (hb : ∀ d, 0 < d → d < ε → ∀ p, special p →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss d p t s| ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i :=
  choose_width he hC (fun d _ _ q _ => interior d q) hb

end Twisted.First9
end

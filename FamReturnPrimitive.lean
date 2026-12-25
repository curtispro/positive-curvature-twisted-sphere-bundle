import FamReturn

/-! Section 7, the translated interval formula for an orbit-dependent return.
    Continuity along orbits suffices, including on invariant strata. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Return7
open MeasureTheory Filter Topology

variable {φ : SpinFlow} {τ : Label → ℝ} {ρ F : Label → ℂ}

structure Law (φ : SpinFlow) (τ : Label → ℝ) (ρ : Label → ℂ) : Prop where
  start : ∀ q, φ 0 q = q
  flow : ∀ s t q, φ (s+t) q = φ s (φ t q)
  period : ∀ t q, τ (φ t q) = τ q
  mult : ∀ t q, ρ (φ t q) = ρ q
  nonres : ∀ q, ρ q - 1 ≠ 0

def Mode (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) : Prop :=
  ∀ q, F (φ (τ q) q) = ρ q * F q

def primitive (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) (q : Label) : ℂ :=
  (∫ t in (0:ℝ)..τ q, F (φ t q)) / (ρ q - 1)

def U (φ : SpinFlow) (τ : Label → ℝ) (ρ F : Label → ℂ) : Label → ℂ :=
  primitive φ τ ρ (primitive φ τ ρ F)

theorem Mode.primitive_mode (h : Mode φ τ ρ F) (l : Law φ τ ρ) :
    Mode φ τ ρ (primitive φ τ ρ F) := by
  intro q
  have he (t : ℝ) : F (φ t (φ (τ q) q)) = ρ q * F (φ t q) := by
    rw [← l.flow, add_comm, l.flow]
    simpa only [l.period,l.mult] using h (φ t q)
  simp only [primitive,l.period,l.mult,he,intervalIntegral.integral_const_mul,mul_div_assoc]

def moving (f : ℝ → ℂ) (b s : ℝ) : ℂ :=
  ∫ x in (0 + s)..(b + s), f x

theorem moving_deriv {f : ℝ → ℂ} (hf : Continuous f) (b s : ℝ) :
    HasDerivAt (moving f b) (f (b + s) - f (0 + s)) s := by
  have hend (u : ℝ) :
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..(u + t), f x) (f (u + s)) s :=
    (hf.integral_hasStrictDerivAt 0 (u + s)).hasDerivAt.comp_const_add u s
  have hfun : moving f b =
      fun t => (∫ x in (0 : ℝ)..(b + t), f x) - ∫ x in (0 : ℝ)..(0 + t), f x := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable (μ := volume) 0 (b + t))
      (hf.intervalIntegrable (μ := volume) 0 (0 + t))).symm
  rw [hfun]
  exact (hend b).fun_sub (hend 0)

theorem Mode.derivative (h : Mode φ τ ρ F) (l : Law φ τ ρ) (q : Label)
    (hc : Continuous (fun t => F (φ t q))) (s : ℝ) :
    HasDerivAt (fun t => primitive φ τ ρ F (φ t q)) (F (φ s q)) s := by
  have he : (fun t => primitive φ τ ρ F (φ t q)) =
      fun t => moving (fun u => F (φ u q)) (τ q) t / (ρ q - 1) := by
    funext t
    simp only [primitive,l.period,l.mult,← l.flow,moving]
    rw [intervalIntegral.integral_comp_add_right (fun u => F (φ u q)) t]
  rw [he]
  have hd := (moving_deriv hc (τ q) s).mul_const ((ρ q - 1)⁻¹)
  have hf : F (φ (τ q + s) q) = ρ q * F (φ s q) := by
    rw [l.flow]
    simpa only [l.period,l.mult] using h (φ s q)
  simp only [hf,zero_add,← div_eq_mul_inv] at hd
  rwa [show (ρ q * F (φ s q) - F (φ s q)) / (ρ q - 1) = F (φ s q)
    by apply (div_eq_iff (l.nonres q)).mpr; ring] at hd

theorem Mode.second (h : Mode φ τ ρ F) (l : Law φ τ ρ) (q : Label)
    (hc : Continuous (fun t => F (φ t q))) (s : ℝ) :
    HasDerivAt (fun t => U φ τ ρ F (φ t q)) (primitive φ τ ρ F (φ s q)) s :=
  (h.primitive_mode l).derivative l q (continuous_iff_continuousAt.mpr
    fun t => (h.derivative l q hc t).continuousAt) s

structure Solution (φ : SpinFlow) (f : Label → ℝ) where
  u : Label → ℝ
  v : Label → ℝ
  du : ∀ q s, HasDerivAt (fun t => u (φ t q)) (v (φ s q)) s
  dv : ∀ q s, HasDerivAt (fun t => v (φ t q)) (f (φ s q)) s

def Mode.solve (h : Mode φ τ ρ F) (l : Law φ τ ρ)
    (hc : ∀ q, Continuous (fun t => F (φ t q))) :
    Solution φ (fun q => (F q).re) where
  u q := (U φ τ ρ F q).re
  v q := (primitive φ τ ρ F q).re
  du q s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.second l q (hc q) s)
  dv q s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.derivative l q (hc q) s)

end Twisted.Return7

namespace Twisted.Return7
open MeasureTheory Filter Topology Kernel9
variable {φ : SpinFlow} {f g : Label → ℝ}

/-- Combine inverses after inversion. Neither coefficient has to retain
    longitude weight. -/
def Solution.combine (A : Solution φ f) (B : Solution φ g)
    (a b : Label → ℝ) (ha : ∀ t q, a (φ t q) = a q) (hb : ∀ t q, b (φ t q) = b q) :
    Solution φ (fun q => a q * f q + b q * g q) where
  u q := a q * A.u q + b q * B.u q
  v q := a q * A.v q + b q * B.v q
  du q s := by
    simp only [ha,hb]
    exact ((A.du q s).const_mul (a q)).fun_add ((B.du q s).const_mul (b q))
  dv q s := by
    simp only [ha,hb]
    exact ((A.dv q s).const_mul (a q)).fun_add ((B.dv q s).const_mul (b q))

def Solution.pull (A : Solution φ f) (P : Label → Label)
    (hP : ∀ t q, P (φ t q) = φ t (P q)) : Solution φ (fun q => f (P q)) where
  u q := A.u (P q)
  v q := A.v (P q)
  du q s := by simp only [hP]; exact A.du (P q) s
  dv q s := by simp only [hP]; exact A.dv (P q) s

theorem Solution.along_twice (A : Solution φ f) (h : ∀ q, φ 0 q = q) :
    along φ (along φ A.u) = f := by
  have hA : along φ A.u = A.v := by
    funext q
    simpa only [h] using (A.du q 0).deriv
  rw [hA]
  funext q
  simpa only [h] using (A.dv q 0).deriv

def correction (A : Solution φ f) (B : Solution φ g) (t : ℝ) (q : Label) : ℝ :=
  -secondD bMinus t * A.u q - secondD bPlus t * B.u q

theorem correction_eq (A : Solution φ f) (B : Solution φ g)
    (h : ∀ q, φ 0 q = q) (t : ℝ) (q : Label) :
    along φ (along φ (correction A B t)) q =
      -secondD bMinus t * f q - secondD bPlus t * g q := by
  have he := congrFun ((A.combine B (fun _ => -secondD bMinus t)
    (fun _ => -secondD bPlus t) (fun _ _ => rfl) (fun _ _ => rfl)).along_twice h) q
  unfold correction
  simpa only [Solution.combine,neg_mul,← sub_eq_add_neg] using he

structure Entries (b : Cylinder) (k : Atlas.Tensor)
    (A : Solution b.φ f) (B : Solution b.φ g) : Prop where
  xx : ∀ t q, regular t → b.pull k b.X b.X t q = kXX f g t q
  tx : ∀ t q, regular t → b.pull k b.T b.X t q = 0
  tt : ∀ t q, regular t → b.pull k b.T b.T t q = correction A B t q

theorem Entries.kernel {b : Cylinder} {k : Atlas.Tensor}
    {A : Solution b.φ f} {B : Solution b.φ g} (h : Entries b k A B)
    (t : ℝ) (q : Label) (ht : regular t) : b.lin k t q = 0 := by
  have hx : (fun r => b.pull k b.X b.X r q) =ᶠ[𝓝 t] (fun r => kXX f g r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact h.xx r q hr
  have hmixed : (fun r => along b.φ (b.pull k b.T b.X r) q)
      =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have he : b.pull k b.T b.X r = fun _ => 0 :=
      funext (fun p => h.tx r p hr)
    rw [he]
    exact deriv_const _ _
  have he : b.pull k b.T b.T t = correction A B t :=
    funext (fun p => h.tt t p ht)
  unfold Cylinder.lin
  rw [hmixed.deriv_eq,deriv_const,hx.deriv.deriv_eq,he]
  change 0 - secondD (fun r => kXX f g r q) t / 2 -
    along b.φ (along b.φ (correction A B t)) q / 2 = 0
  rw [kXX_second,correction_eq A B b.start]
  ring

end Twisted.Return7

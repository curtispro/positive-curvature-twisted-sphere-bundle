import FamReturnSolve

/-! Joint smoothness of the actual one-turn inverse, twice iterated.
    A global extension of the reciprocal avoids demanding nonvanishing
    on nonphysical labels. The parameter is included through the round limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Return7
open Level8 MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

def bumpDen (z : ℂ) : ℝ :=
  Complex.normSq z + Real.smoothTransition (1 - Complex.normSq z)

theorem bumpDen_pos (z : ℂ) : 0 < bumpDen z := by
  unfold bumpDen
  by_cases hz : z = 0
  · simp [hz,Real.smoothTransition.one_of_one_le]
  exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz)
    (Real.smoothTransition.nonneg _)

theorem bumpDen_smooth (n : ℕ) : ContDiff ℝ n bumpDen := by
  have hn : ContDiff ℝ n Complex.normSq := by
    rw [show (⇑Complex.normSq) = (fun z => z.re*z.re+z.im*z.im) from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact hn.add ((contDiff_infty.mp Real.smoothTransition.contDiff n).comp (contDiff_const.sub hn))

def safeInv (z : ℂ) : ℂ := conj z * (((bumpDen z)⁻¹ : ℝ) : ℂ)

theorem safeInv_eq {z : ℂ} (h : 1 < ‖z‖) : safeInv z = z⁻¹ := by
  have hz : 1 ≤ Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  rw [safeInv,bumpDen,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz),
    add_zero,Complex.inv_def]

theorem safeInv_smooth (n : ℕ) : ContDiff ℝ n safeInv :=
  Complex.conjCLE.contDiff.mul
    (Complex.ofRealCLM.contDiff.comp ((bumpDen_smooth n).inv fun z => (bumpDen_pos z).ne'))

theorem multiplier_smooth (ℓ n : ℕ) : ContDiff ℝ n (multiplier ℓ) := by
  have h : ContDiff ℝ n (fun x : ℝ => (ℓ:ℝ)*x/2) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp h).mul (contDiff_const (c := Complex.I))).cexp.neg

abbrev E := ℝ × Atlas.X

structure Family where
  flow : ℝ × E → Atlas.X
  period : E → ℝ
  defect : E → ℝ
  smoothFlow : ∀ n : ℕ, ContDiff ℝ n flow
  smoothPeriod : ∀ n : ℕ, ContDiff ℝ n period
  smoothDefect : ∀ n : ℕ, ContDiff ℝ n defect

namespace Family
variable (A : Family)

def integrand (G : E → ℂ) (p : ℝ × E) :=
  A.period p.2 • G (p.2.1,A.flow (p.1 * A.period p.2,p.2))

def inverse (ℓ : ℕ) (G : E → ℂ) (x : E) : ℂ :=
  (∫ t in (0:ℝ)..1, A.integrand G (t,x)) * safeInv (multiplier ℓ (A.defect x) - 1)

def twice (ℓ : ℕ) (G : E → ℂ) := A.inverse ℓ (A.inverse ℓ G)

theorem inverse_smooth (ℓ : ℕ) {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G)
    (n : ℕ) : ContDiff ℝ n (A.inverse ℓ G) := by
  have hi (k : ℕ) : ContDiff ℝ k (A.integrand G) := by
    have ht := (A.smoothPeriod k).comp (f := fun p : ℝ × E => p.2) contDiff_snd
    exact ht.smul ((hG k).comp (contDiff_snd.fst.prodMk ((A.smoothFlow k).comp
      ((contDiff_fst.mul ht).prodMk contDiff_snd))))
  exact (smooth_label_integral 0 1 n hi).mul ((safeInv_smooth n).comp
      (((multiplier_smooth ℓ n).comp (A.smoothDefect n)).sub contDiff_const))

theorem twice_smooth (ℓ : ℕ) {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G)
    (n : ℕ) : ContDiff ℝ n (A.twice ℓ G) :=
  A.inverse_smooth ℓ (A.inverse_smooth ℓ hG) n

variable {φ : SpinFlow} {τ δ : Label → ℝ} {d p : ℝ} {ℓ : ℕ}

structure Slice (p : ℝ) (φ : SpinFlow) (τ δ : Label → ℝ) : Prop where
  flow : ∀ t (q : Label), A.flow (t,p,q.val) = (φ t q).val
  period : ∀ q : Label, A.period (p,q.val) = τ q
  defect : ∀ q : Label, A.defect (p,q.val) = δ q

variable {A}

theorem Slice.inverse_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d) (hl : ℓ ≤ 3)
    {G : E → ℂ} (hG : Continuous G) (q : Label) :
    A.inverse ℓ G (p,q.val) =
    primitive φ τ (fun r => multiplier ℓ (δ r)) (fun r => G (p,r.val)) q := by
  have hc : Continuous (fun t => G (p,A.flow (t,p,q.val))) :=
    hG.comp (continuous_const.prodMk
      ((A.smoothFlow 0).continuous.comp (Continuous.prodMk_left (p,q.val))))
  have he := intervalIntegral.integral_comp_smul_deriv (a:=0) (b:=1)
    (f:=fun s : ℝ => s*τ q) (f':=fun _ => τ q)
    (fun s _ => by simpa using (hasDerivAt_id' s).mul_const (τ q)) continuousOn_const hc
  simp only [Function.comp_def,zero_mul,one_mul,hs.flow] at he
  simp only [inverse,integrand,hs.period,hs.flow,hs.defect,he,primitive,
    safeInv_eq (low_divisor hl h.large (h.bound q)),div_eq_mul_inv]

theorem Slice.twice_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d) (hl : ℓ ≤ 3)
    {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G) (q : Label) :
    A.twice ℓ G (p,q.val) =
    U φ τ (fun r => multiplier ℓ (δ r)) (fun r => G (p,r.val)) q := by
  rw [twice,hs.inverse_eq h hl (A.inverse_smooth ℓ hG 0).continuous]
  simp only [hs.inverse_eq h hl (hG 0).continuous,U]

end Family
end Twisted.Return7

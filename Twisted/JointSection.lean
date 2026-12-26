import Twisted.CurvatureJet

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Joint regularity of sectional curvature on a chart

The point, the two vectors and the family parameter can all move.
The denominator and the determinant are checked at the single point
where smoothness is asserted. The same statements apply at the
endpoints of a compact interval using ordinary two-sided derivatives.
-/

namespace Twisted.Atlas

variable {g h k b : Tensor} {c : Chart}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : E → ℝ} {p u v : E → X} {x : E} {n : ℕ}

theorem Variation.dg_contDiff (hg : Variation g) (c : Chart) (i j r : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => dg g c p i j r) := by
  exact ((hg.smooth c i j (n+1)).fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const (c := e r))

theorem Variation.ddg_contDiff (hg : Variation g) (c : Chart) (i j r t : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => ddg g c p i j r t) := by
  exact ((hg.dg_contDiff c i j r (n+1)).fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const (c := e t))

theorem Variation.christoffel_contDiff (hg : Variation g) (c : Chart) (i j r : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => christoffel g c p i j r) :=
  (((hg.dg_contDiff c j r i n).add (hg.dg_contDiff c i r j n)).sub
    (hg.dg_contDiff c i j r n)).div_const 2

private theorem combine_smooth {f₀ f₁ f₂ : X → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x) :
    ContDiffAt ℝ n (fun y => f₀ (p y) + s y * f₁ (p y) + (s y)^2 * f₂ (p y)) x :=
  ((h₀.contDiffAt.comp x hp).add (hs.mul (h₁.contDiffAt.comp x hp))).add
    ((hs.pow 2).mul (h₂.contDiffAt.comp x hp))

private theorem joint_entry (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x) (c : Chart) (i j : I4) :
    ContDiffAt ℝ n (fun y => family g h k (s y) c (p y) i j) x :=
  combine_smooth (hg.smooth c i j n) (hh.smooth c i j n) (hk.smooth c i j n) hs hp

theorem joint_inverse (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j : I4) :
    ContDiffAt ℝ n (fun y => inverseField (family g h k (s y)) c (p y) i j) x :=
  inverse_contDiffAt (M := fun y => matrixAt (family g h k (s y)) c (p y))
    (joint_entry hg hh hk hs hp c) hd i j

private theorem joint_contract (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j r t : I4) :
    ContDiffAt ℝ n (fun y => contract (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) i j r t) x := by
  have hΓ (a d l : I4) : ContDiffAt ℝ n
      (fun y => christoffel (family g h k (s y)) c (p y) a d l) x := by
    simp only [christoffel_family hg hh hk]
    exact combine_smooth (hg.christoffel_contDiff c a d l n) (hh.christoffel_contDiff c a d l n)
      (hk.christoffel_contDiff c a d l n) hs hp
  unfold contract
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro d _
  exact ((hΓ i j a).mul (joint_inverse hg hh hk hs hp hd a d)).mul (hΓ r t d)

theorem joint_curvature (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j r t : I4) :
    ContDiffAt ℝ n (fun y => curvature (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) i j r t) x := by
  have hdd (a d l m : I4) : ContDiffAt ℝ n
      (fun y => ddg (family g h k (s y)) c (p y) a d l m) x := by
    simp only [ddg_family hg hh hk]
    exact combine_smooth (hg.ddg_contDiff c a d l m n) (hh.ddg_contDiff c a d l m n)
      (hk.ddg_contDiff c a d l m n) hs hp
  exact ((((((hdd j r i t).add (hdd i t j r)).sub (hdd j t i r)).sub
    (hdd i r j t)).div_const 2).add (joint_contract hg hh hk hs hp hd i t j r)).sub
      (joint_contract hg hh hk hs hp hd i r j t)

private theorem joint_eval (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (c : Chart) :
    ContDiffAt ℝ n (fun y => eval (family g h k (s y)) c (p y) (u y) (v y)) x := by
  unfold eval
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((joint_entry hg hh hk hs hp c i j).mul (contDiffAt_pi.mp hu i)).mul
    (contDiffAt_pi.mp hv j)

/-- The two scalar nonvanishing conditions are sufficient even if one
does not have a metric on the whole atlas. -/
theorem sectionalAt_contDiffAt_of_ne (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0)
    (ha : areaSquared (family g h k (s x)) c (p x) (u x) (v x) ≠ 0) :
    ContDiffAt ℝ n (fun y => sectionalAt (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) (u y) (v y)) x := by
  unfold sectionalAt
  apply ContDiffAt.div
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro r _
    apply ContDiffAt.sum
    intro t _
    exact ((((joint_curvature hg hh hk hs hp hd i j r t).mul (contDiffAt_pi.mp hu i)).mul
      (contDiffAt_pi.mp hv j)).mul (contDiffAt_pi.mp hu r)).mul (contDiffAt_pi.mp hv t)
  · exact ((joint_eval hg hh hk hs hp hu hu c).mul (joint_eval hg hh hk hs hp hv hv c)).sub
      ((joint_eval hg hh hk hs hp hu hv c).pow 2)
  · exact ha

/-- Joint regularity for smooth choices of the point, frame and parameter
in any real normed space. The metric is tested only at the specified time. -/
theorem sectionalAt_contDiffAt (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (c : Chart)
    (hm : IsMetric (family g h k (s x)) b)
    (hi : ∃ i j : I4, u x i * v x j ≠ u x j * v x i) :
    ContDiffAt ℝ n (fun y => sectionalAt (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) (u y) (v y)) x := by
  apply sectionalAt_contDiffAt_of_ne hg hh hk hs hp hu hv
  · apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c (p x))
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    exact hm.inverse c (p x) i j
  · exact (hm.gram_pos ⟨c, p x, u x, v x, hi⟩).ne'

/-- Partial differentiation with respect to the last real coordinate
preserves joint regularity, losing one derivative. -/
theorem final_deriv_contDiffAt {m : ℕ} {F : E × ℝ → ℝ} {z : E × ℝ}
    (hF : ContDiffAt ℝ n F z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun w : E × ℝ => deriv (fun t => F (w.1,t)) w.2) z := by
  let f : E × ℝ → ℝ → ℝ := fun w t => F (w.1,t)
  have he : ContDiffAt ℝ n (Function.uncurry f) (z,z.2) :=
    hF.comp (f := fun x : (E × ℝ) × ℝ => (x.1.1,x.2)) (z,z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (he.fderiv (f := f) (g := Prod.snd) (m := m) contDiffAt_snd
    (by exact_mod_cast hm)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- A point and an ordered pair of vectors in one chart. Independence
is required only at the parameter where the jet is being evaluated. -/
def frameSection (g h k : Tensor) (c : Chart) (q : X × X × X) (s : ℝ) : ℝ :=
  sectionalAt (family g h k s) (inverseField (family g h k s)) c q.1 q.2.1 q.2.2

theorem frameSection_joint (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X} {t : ℝ} (hm : IsMetric (family g h k t) b)
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) (n : ℕ) :
    ContDiffAt ℝ n (Function.uncurry (frameSection g h k c)) (q,t) :=
  sectionalAt_contDiffAt hg hh hk (n := n) (x := (q,t)) contDiffAt_snd
    contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd c hm hi

/-- All three coefficients vary smoothly with the frame, including at
s = 0, where the initial curvature may be zero. -/
theorem frameSection_jet_smooth (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X} {t : ℝ} (hm : IsMetric (family g h k t) b)
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) (n : ℕ) :
    ContDiffAt ℝ n (fun r => frameSection g h k c r t) q ∧
    ContDiffAt ℝ n (fun r => deriv (frameSection g h k c r) t) q ∧
    ContDiffAt ℝ n (fun r => deriv (deriv (frameSection g h k c r)) t) q := by
  have h₀ := frameSection_joint hg hh hk c hm hi n
  have h₁ := final_deriv_contDiffAt (m := n) (frameSection_joint hg hh hk c hm hi (n+1)) le_rfl
  have h₂ := final_deriv_contDiffAt (m := n) (final_deriv_contDiffAt (m := n+1)
    (frameSection_joint hg hh hk c hm hi (n+1+1)) le_rfl) le_rfl
  have hq : ContDiffAt ℝ n (fun r : X × X × X => (r,t)) q :=
    contDiffAt_id.prodMk contDiffAt_const
  have restrict {F : (X × X × X) × ℝ → ℝ} (hf : ContDiffAt ℝ n F (q,t)) :
      ContDiffAt ℝ n (fun r => F (r,t)) q :=
    hf.comp (f := fun r => (r,t)) (g := F) q hq
  exact ⟨restrict h₀, restrict h₁, restrict h₂⟩

theorem frameSection_jet_zero (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X}
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) :
    ContinuousAt (fun r => frameSection g h k c r 0) q ∧
    ContinuousAt (fun r => deriv (frameSection g h k c r) 0) q ∧
    ContinuousAt (fun r => deriv (deriv (frameSection g h k c r)) 0) q := by
  have hm : IsMetric (family g h k 0) b := by rw [family_at_zero]; exact hg
  obtain ⟨h₀,h₁,h₂⟩ := frameSection_jet_smooth hg.variation hh hk c hm hi 0
  exact ⟨h₀.continuousAt, h₁.continuousAt, h₂.continuousAt⟩

open Filter Topology

end Twisted.Atlas

/-! An orthonormal basis of a mixed plane may rotate the normal and
tangential directions. The trace of normal projection is sufficient. -/
namespace Twisted.Atlas

def normalTrace (c : Chart) (x : Triple) : ℝ :=
  normalForm c x.1 x.2.1 x.2.1 + normalForm c x.1 x.2.2 x.2.2

theorem core_trace_gain {b : Cylinder} {r : OrbitCoordinates b} (hr : Hopf.RadialCharts r)
    {g inv h band k : Tensor} {C B : ℝ}
    (hg : IsMetric g inv) (hh : Variation h) (hb : Variation band)
    (hk : Variation k) (hf : r.CoreFormula g band k C B)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) (hp : w x.1 = 0)
    (ht : normalTrace c x = 1) :
    secondCoefficient g h k (unitFrame g c x hx) =
      secondCoefficient g h (scaledTensor C band) (unitFrame g c x hx) + B := by
  let f := unitFrame g c x hx
  let k₀ := scaledTensor C band
  have hj : CoreJet g k₀ k c x.1 B := coreJet_of_formula hr hg.variation hb hf c hp
  have he (s : ℝ) :
      sec (family g h k s) (inverseField (family g h k s)) f -
      sec (family g h k₀ s) (inverseField (family g h k₀ s)) f =
      s ^ 2 * B / gram (family g h k₀ s) f := by
    unfold sec
    rw [hj.gram_family (f := f) h s, ← sub_div,
      hj.numerator_family_sub (f := f) hg.variation hh (hb.scaled C) hk s]
    have hvu := (hg.eval_symm c x.1 x.2.2 x.2.1).trans hx.2.2.2
    unfold normalTrace at ht
    simp only [f, unitFrame, hx.2.1, hx.2.2.1, hx.2.2.2, hvu,
      mul_zero, zero_mul, mul_one, one_mul, sub_zero, ht]
  have hh' := (CoreJet.sec_family_jet_of_change (f := f) hg hh (hb.scaled C) hk he
    (gram_unitFrame g c x hx)).2
  change deriv (deriv (sectionalFamily g h k f)) 0 / 2 =
    deriv (deriv (sectionalFamily g h (scaledTensor C band) f)) 0 / 2 + B
  rw [hh']
  poly_close

/-! Compact families of sectional curvature lines in the four closed charts.
The frame vectors are fixed along each line. Their orthonormality is imposed
only at time zero for the background metric. -/

open Filter Topology

def frameDomain (g : Tensor) : Set (Chart × Triple) :=
  {y | y.2 ∈ unitFrames g y.1}

variable {g inv h k : Tensor}

theorem isCompact_frameDomain (hg : IsMetric g inv) : IsCompact (frameDomain g) := by
  have he : frameDomain g = ⋃ c : Chart, (fun x => (c,x)) '' unitFrames g c := by
    ext ⟨c,x⟩
    simp [frameDomain]
  rw [he]
  exact isCompact_iUnion fun c => (hg.compact_unitFrames c).image (Continuous.prodMk_right c)

/-- Combine chartwise continuity statements on sets that vary with the chart.
In a neighborhood of each parameter the chart index is constant. -/
private theorem chartContinuousOn {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {chart : Y → Chart} {point : Y → E} (hc : Continuous chart) (hp : Continuous point)
    (D : Chart → Set E) (f : Chart → E → ℝ) (h : ∀ c, ContinuousOn (f c) (D c)) :
    ContinuousOn (fun y => f (chart y) (point y)) {y | point y ∈ D (chart y)} := by
  intro y hy
  let S := {x | point x ∈ D (chart x)}
  have hfix : ∀ᶠ x in 𝓝[S] y, chart x = chart y :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {chart y}).mem_nhds (Set.mem_singleton _)))
  have ht : Tendsto point (𝓝[S] y) (𝓝[D (chart y)] (point y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp.continuousAt.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [hfix, self_mem_nhdsWithin] with x hx hxs
    rw [← hx]
    exact hxs
  apply ((h (chart y) (point y) hy).tendsto.comp ht).congr'
  filter_upwards [hfix] with x hx
  simp only [Function.comp_apply, hx]

private theorem chartTimes {R : ℝ} (D : Chart → Set Triple) (f : Chart → Triple × ℝ → ℝ)
    (h : ∀ c, ContinuousOn (f c) (D c ×ˢ Set.Icc 0 R)) :
    ContinuousOn (fun z : (Chart × Triple) × ℝ => f z.1.1 (z.1.2,z.2))
      ({y : Chart × Triple | y.2 ∈ D y.1} ×ˢ Set.Icc 0 R) :=
  chartContinuousOn (continuous_fst.comp continuous_fst)
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    (fun c => D c ×ˢ Set.Icc 0 R) f h

private def chartLines {R : ℝ} (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hm : ∀ t ∈ Set.Icc 0 R, IsMetric (family g h k t) (inverseField (family g h k t)))
    (c : Chart) : Motion.CompactLines Triple R :=
  Motion.CompactLines.ofJoint (hg.compact_unitFrames c)
    (Function.uncurry (frameSection g h k c)) (by
      intro z hz
      exact frameSection_joint hg.variation hh hk c (hm z.2 hz.2)
        (unitFrames_independent hz.1) 3)

private def allLines {R : ℝ} (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hm : ∀ t ∈ Set.Icc 0 R, IsMetric (family g h k t) (inverseField (family g h k t))) :
    Motion.CompactLines (Chart × Triple) R where
  domain := frameDomain g
  compact := isCompact_frameDomain hg
  line := fun y => frameSection g h k y.1 y.2
  smooth := fun y hy => (chartLines hg hh hk hm y.1).smooth y.2 hy
  first := chartTimes (unitFrames g) (fun c z => deriv (frameSection g h k c z.1) z.2)
    (fun c => (chartLines hg hh hk hm c).first)
  third := chartTimes (unitFrames g)
    (fun c z => deriv (deriv (deriv (frameSection g h k c z.1))) z.2)
    (fun c => (chartLines hg hh hk hm c).third)

/-- One interval of regularity and a single compact parameter space for all
fixed background frames, with continuous constant and quadratic coefficients. -/
theorem IsMetric.fixedFrames (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k) :
    ∃ R : ℝ, 0 < R ∧ ∃ A : Motion.CompactLines (Chart × Triple) R,
      A.domain = frameDomain g ∧
      (∀ c x (hx : x ∈ unitFrames g c),
        A.line (c,x) = sectionalFamily g h k (unitFrame g c x hx)) ∧
      ContinuousOn (fun y => A.line y 0) A.domain ∧
      ContinuousOn (fun y => deriv (deriv (A.line y)) 0 / 2) A.domain := by
  obtain ⟨r,hr,hm⟩ := hg.open_family hh hk
  have hI (t : ℝ) (ht : t ∈ Set.Icc 0 (r/2)) :
      IsMetric (family g h k t) (inverseField (family g h k t)) :=
    hm t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (half_lt_self hr))
  refine ⟨r/2, half_pos hr, allLines hg hh hk hI, rfl, fun c x hx => rfl, ?_, ?_⟩
  · exact chartContinuousOn continuous_fst continuous_snd (unitFrames g)
      (fun c x => frameSection g h k c x 0)
      (fun c x hx => (frameSection_jet_zero hg hh hk c
        (q := x) (unitFrames_independent hx)).1.continuousWithinAt)
  · exact (chartContinuousOn continuous_fst continuous_snd (unitFrames g)
      (fun c x => deriv (deriv (frameSection g h k c x)) 0)
      (fun c x hx => (frameSection_jet_zero hg hh hk c
        (q := x) (unitFrames_independent hx)).2.2.continuousWithinAt)).div_const 2

end Twisted.Atlas

/-!
# The Abel transformation and its square

The inverse square root is zero on nonpositive inputs.  This convention
extends the triangular integrand by zero in the missing half of the square.
It also makes the values on the singular diagonal immaterial.  Integrability
is proved before applying Fubini.  The coefficient can take values in a
real Banach space, including the complex numbers.
-/

namespace Twisted.Abel
open MeasureTheory Filter Set

def root (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

theorem root_nonneg (x : ℝ) : 0 ≤ root x := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem root_zero {x : ℝ} (h : x ≤ 0) : root x = 0 := by
  rw [root, Real.sqrt_eq_zero_of_nonpos h, inv_zero]

def density (t : ℝ) : ℝ := root t * root (1 - t)

theorem density_nonneg (t : ℝ) : 0 ≤ density t :=
  mul_nonneg (root_nonneg _) (root_nonneg _)

theorem density_derivative (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.arcsin (2*x-1)) (density t) t := by
  have h1 : 2*t-1 ≠ -1 := by linarith [ht.1]
  have h2 : 2*t-1 ≠ 1 := by linarith [ht.2]
  have hl : HasDerivAt (fun x : ℝ => 2*x-1) 2 t := by
    simpa using (((hasDerivAt_id' t).const_mul (2:ℝ)).sub_const 1)
  apply ((Real.hasDerivAt_arcsin h1 h2).comp t hl).congr_deriv
  rw [show 1-(2*t-1)^2 = 2^2 * (t*(1-t)) by poly_close, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul ht.1.le]
  simp only [density, root, one_div, mul_inv]
  poly_close

theorem density_integrable : IntervalIntegrable density volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) density_derivative
    (fun t _ => density_nonneg t)

theorem density_mass : (∫ t in (0:ℝ)..1, density t) = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop) density_derivative density_integrable]
  norm_num [Real.arcsin_one, Real.arcsin_neg_one]

def weight (u s v : ℝ) : ℝ := root (s-u) * root (v-s)

theorem weight_nonneg (u s v : ℝ) : 0 ≤ weight u s v :=
  mul_nonneg (root_nonneg _) (root_nonneg _)

theorem weight_affine {u v : ℝ} (h : u < v) (t : ℝ) :
    (v-u) * weight u (u + (v-u)*t) v = density t := by
  have hp := sub_pos.mpr h
  have he : (v-u) * ((Real.sqrt (v-u))⁻¹ * (Real.sqrt (v-u))⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  unfold weight density root
  rw [show u+(v-u)*t-u = (v-u)*t by poly_close, show v-(u+(v-u)*t) = (v-u)*(1-t) by poly_close,
    Real.sqrt_mul hp.le, Real.sqrt_mul hp.le, mul_inv, mul_inv]
  linear_combination (Real.sqrt t)⁻¹ * (Real.sqrt (1-t))⁻¹ * he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_substitution {u v : ℝ} (h : u < v) (F : ℝ → E) :
    (∫ s in u..v, weight u s v • F s) =
      ∫ t in (0:ℝ)..1, density t • F (u+(v-u)*t) := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => weight u s v • F s) (v-u) u
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, ← intervalIntegral.integral_smul] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smul_smul, weight_affine h]

theorem weight_mass {u v : ℝ} (h : u < v) :
    (∫ s in u..v, weight u s v) = Real.pi := by
  simpa only [smul_eq_mul, mul_one, density_mass] using
    weight_substitution h (fun _ => (1:ℝ))

/-- The zero extension allows the single fixed upper bound b in Fubini. -/
theorem weight_extend {u v b : ℝ} (h : u < v) (hv : v ≤ b) (F : ℝ → E) :
    (∫ s in Ioo u b, weight u s v • F s) = ∫ s in u..v, weight u s v • F s := by
  have hz (s : ℝ) (hs : s ∉ Ioo u v) : weight u s v • F s = 0 := by
    rcases le_or_gt s u with ha | ha
    · rw [weight, root_zero (sub_nonpos.mpr ha), zero_mul, zero_smul]
    have hl : v ≤ s := le_of_not_gt (fun h' => hs ⟨ha,h'⟩)
    rw [weight, root_zero (sub_nonpos.mpr hl), mul_zero, zero_smul]
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ioo u b)) hz
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hv)] at he
  rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo, he]

theorem weight_on_square {u b v : ℝ} (hv : v ∈ Ioo u b) :
    (∫ s in Ioo u b, weight u s v) = Real.pi := by
  simpa only [smul_eq_mul, mul_one, weight_mass hv.1] using
    weight_extend hv.1 hv.2.le (fun _ => (1:ℝ))

/-- Absolute integrability follows by slicing in the order with constant
inner mass. This uses no interchange of integrals. -/
theorem weight_integrable (u b : ℝ) :
    Integrable (fun z : ℝ × ℝ => weight u z.1 z.2)
      ((volume.restrict (Ioo u b)).prod (volume.restrict (Ioo u b))) := by
  have hm : Measurable (fun z : ℝ × ℝ => weight u z.1 z.2) :=
    ((measurable_fst.sub measurable_const).sqrt.inv).mul
      ((measurable_snd.sub measurable_fst).sqrt.inv)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    by_contra hn
    exact Real.pi_ne_zero ((weight_on_square hv).symm.trans (integral_undef hn))
  · have hπ : IntegrableOn (fun _ : ℝ => Real.pi) (Ioo u b) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    apply Integrable.congr hπ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp only [Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact (weight_on_square hv).symm

def triangle (u b : ℝ) : Set (ℝ × ℝ) := {z | u ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b}

theorem triangle_compact (u b : ℝ) : IsCompact (triangle u b) := by
  have he : triangle u b = (Icc u b ×ˢ Icc u b) ∩ {z : ℝ × ℝ | z.1 ≤ z.2} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.1,h.2.1.trans h.2.2⟩,⟨h.1.trans h.2.1,h.2.2⟩⟩,h.2.1⟩,
      fun h => ⟨h.1.1.1,h.2,h.1.2.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

/-- Only continuity on the closed triangle is used. Outside it, clipping
the second coordinate gives a measurable representative on the square. -/
theorem weighted_integrable {u b : ℝ} {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle u b)) :
    Integrable (fun z : ℝ × ℝ => weight u z.1 z.2 • F z)
      ((volume.restrict (Ioo u b)).prod (volume.restrict (Ioo u b))) := by
  let clip : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, max z.1 z.2)
  have hc : Continuous clip := continuous_fst.prodMk (continuous_fst.max continuous_snd)
  have hm : MapsTo clip (Ioo u b ×ˢ Ioo u b) (triangle u b) :=
    fun _ h => ⟨h.1.1.le, le_max_left _ _, max_le h.1.2.le h.2.2.le⟩
  have he : (fun z : ℝ × ℝ => weight u z.1 z.2 • F z) =
      (fun z : ℝ × ℝ => weight u z.1 z.2 • (F ∘ clip) z) := by
    funext z
    rcases le_total z.1 z.2 with h | h
    · simp [clip, max_eq_right h]
    · simp [weight, root_zero (sub_nonpos.mpr h)]
  obtain ⟨C,hC⟩ := (triangle_compact u b).exists_bound_of_continuousOn hF
  have hw := weight_integrable u b
  rw [he, Measure.prod_restrict]
  rw [Measure.prod_restrict] at hw
  apply (hw.mul_const C).mono'
  · exact hw.aestronglyMeasurable.smul
      ((hF.comp hc.continuousOn hm).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hC _ (hm hz)) (weight_nonneg _ _ _)

def transform (b : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  ∫ v in u..b, root (v-u) • f v

theorem transform_extend {u s b : ℝ} (hs : s ∈ Icc u b) (f : ℝ → E) :
    (∫ v in Ioo u b, root (v-s) • f v) = transform b f s := by
  have h := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ioo u b)) (s := Ioi s) (f := fun v => root (v-s) • f v)
    (fun v hv => by dsimp only; rw [root_zero (sub_nonpos.mpr (not_lt.mp hv)), zero_smul])
  have he : Ioi s ∩ Ioo u b = Ioo s b := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans_lt h.1,h.2⟩⟩
  rw [Measure.restrict_restrict measurableSet_Ioi, he] at h
  rw [transform, intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo, h]

def row (b : ℝ) (F : ℝ × ℝ → E) (s : ℝ) : E :=
  transform b (fun v => F (s,v)) s

def column (u : ℝ) (F : ℝ × ℝ → E) (v : ℝ) : E :=
  ∫ t in (0:ℝ)..1, density t • F (u+(v-u)*t,v)

theorem row_eq {u s b : ℝ} (hs : s ∈ Ioo u b) (F : ℝ × ℝ → E) :
    (∫ v in Ioo u b, weight u s v • F (s,v)) = root (s-u) • row b F s := by
  simp only [weight, mul_smul, integral_smul]
  exact congrArg (fun x => root (s-u) • x)
    (transform_extend (Ioo_subset_Icc_self hs) (fun v => F (s,v)))

theorem column_eq {u v b : ℝ} (hv : v ∈ Ioo u b) (F : ℝ × ℝ → E) :
    (∫ s in Ioo u b, weight u s v • F (s,v)) = column u F v :=
  (weight_extend hv.1 hv.2.le (fun s => F (s,v))).trans
    (weight_substitution hv.1 (fun s => F (s,v)))

/-- Reversal of order and the affine change of variable on each slice. -/
theorem reverse_order {u b : ℝ} (h : u ≤ b) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle u b)) :
    transform b (row b F) u = ∫ v in u..b, column u F v := by
  simp only [transform, intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  have he := integral_integral_swap
    (f := fun s v => weight u s v • F (s,v)) (weighted_integrable hF)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (row_eq hs F).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact column_eq hv F

variable [CompleteSpace E]

def kernel (k : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := column u k v

theorem kernel_diagonal (k : ℝ × ℝ → ℝ) (u : ℝ) :
    kernel k u u = Real.pi * k (u,u) := by
  simp only [kernel, column, sub_self, zero_mul, add_zero, smul_eq_mul,
    intervalIntegral.integral_mul_const, density_mass]

/-- The composed equation for a continuous scalar kernel and a possibly
complex-valued coefficient, with no assumptions outside the triangle. -/
theorem weighted_transform {u b : ℝ} (h : u ≤ b) {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (triangle u b)) {c : ℝ → E} (hc : ContinuousOn c (Icc u b)) :
    transform b (fun s => transform b (fun v => k (s,v) • c v) s) u =
      ∫ v in u..b, kernel k u v • c v := by
  let F : ℝ × ℝ → E := fun z => k z • c z.2
  have hF : ContinuousOn F (triangle u b) :=
    hk.smul (hc.comp continuous_snd.continuousOn (fun _ hz => ⟨hz.1.trans hz.2.1,hz.2.2⟩))
  refine (reverse_order h hF).trans ?_
  apply intervalIntegral.integral_congr
  intro v _
  simp only [F, kernel, column, ← mul_smul, smul_eq_mul, intervalIntegral.integral_smul_const]

/-- A²f(u) = π times the integral of f from u to b. -/
theorem square {u b : ℝ} (h : u ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Icc u b)) :
    transform b (transform b f) u = Real.pi • ∫ v in u..b, f v := by
  have he := weighted_transform h (k := fun _ => (1:ℝ)) continuousOn_const hf
  have hk (v : ℝ) : kernel (fun _ => 1) u v = Real.pi := by
    simp only [kernel, column, smul_eq_mul, mul_one, density_mass]
  simpa only [one_smul, hk, intervalIntegral.integral_smul] using he

omit [CompleteSpace E] in
theorem transform_congr {u b : ℝ} (h : u ≤ b) {f g : ℝ → E}
    (e : EqOn f g (Icc u b)) : transform b f u = transform b g u := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact fun x hx => congrArg (fun v => root (x-u) • v) (e hx)

theorem integral_derivative {a x b : ℝ} (hx : x ∈ Ioo a b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    HasDerivAt (fun u => ∫ v in u..b, f v) (-f x) x := by
  apply intervalIntegral.integral_hasDerivAt_left
  · exact (hf.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc hx.2.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx
  · exact hf.continuousAt (Icc_mem_nhds hx.1 hx.2)

/-- Injectivity on a nondegenerate closed interval, including the end values. -/
theorem injective {a b : ℝ} (h : a < b) {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (e : EqOn (transform b f) (transform b g) (Icc a b)) : EqOn f g (Icc a b) := by
  have he : EqOn (fun u => ∫ v in u..b, f v) (fun u => ∫ v in u..b, g v) (Icc a b) := by
    intro u hu
    have hs : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
    have ht := transform_congr hu.2 (e.mono hs)
    rw [square hu.2 (hf.mono hs), square hu.2 (hg.mono hs)] at ht
    exact smul_right_injective E Real.pi_ne_zero ht
  have hi : EqOn f g (Ioo a b) := by
    intro x hx
    have hd := integral_derivative hx hf
    have hd' := integral_derivative hx hg
    exact neg_injective (hd.unique (hd'.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2))))
  exact hi.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo h.ne])

theorem root_integrable : IntervalIntegrable root volume 0 1 := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => 2 * Real.sqrt x) (root t) t := by
    apply ((Real.hasDerivAt_sqrt ht.1.ne').const_mul (2:ℝ)).congr_deriv
    simp only [root, div_eq_mul_inv, mul_inv]
    ring
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) hd (fun t _ => root_nonneg t)

/-- Removing the variable endpoint makes the remaining singular factor
independent of the parameter. The zero-length case is included. -/
theorem transform_substitution {u b : ℝ} (h : u ≤ b) (f : ℝ → E) :
    transform b f u =
      Real.sqrt (b-u) • ∫ t in (0:ℝ)..1, root t • f (u+(b-u)*t) := by
  rcases h.eq_or_lt with rfl | h
  · simp [transform]
  have h' := sub_pos.mpr h
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun v => root (v-u) • f v) (b-u) u
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, ← intervalIntegral.integral_smul] at he
  rw [transform, ← he, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  have hs : (b-u) * (Real.sqrt (b-u))⁻¹ = Real.sqrt (b-u) := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr h').ne', Real.mul_self_sqrt h'.le]
  simp only [smul_smul, root, add_sub_cancel_left, Real.sqrt_mul h'.le, mul_inv, ← mul_assoc, hs]

omit [CompleteSpace E] in
theorem continuous_weighted {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (hs : IsCompact S) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {F : X × ℝ → E} (hF : ContinuousOn F (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..1, w t • F (x,t)) S := by
  obtain ⟨M,hM⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hw
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_of_dominated (F := fun x : S => fun t => w t • F (x.val,t))
    (bound := fun t => ‖w t‖ * M)
  · intro x
    have hc : ContinuousOn (fun t => F (x.val,t)) (Ioc 0 1) :=
      hF.comp (Continuous.prodMk_right x.val).continuousOn
        (fun _ ht => ⟨x.property,Ioc_subset_Icc_self ht⟩)
    exact hi.aestronglyMeasurable.smul (hc.aestronglyMeasurable measurableSet_Ioc)
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨x.property,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · exact (Integrable.norm hi).mul_const M
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact continuous_const.smul
      (hF.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun x => ⟨x.property,Ioc_subset_Icc_self ht⟩))

theorem affine_mem {x y t : ℝ} (h : x ≤ y) (ht : t ∈ Icc (0:ℝ) 1) :
    x+(y-x)*t ∈ Icc x y := by
  have hz := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hz ht.1),
    by linarith only [mul_le_of_le_one_right hz ht.2]⟩

theorem row_continuous {a b : ℝ} {F : ℝ × ℝ → E} (hF : ContinuousOn F (triangle a b)) :
    ContinuousOn (row b F) (Icc a b) := by
  let G : ℝ × ℝ → E := fun z => F (z.1,z.1+(b-z.1)*z.2)
  have hg : ContinuousOn G (Icc a b ×ˢ Icc 0 1) := by
    apply hF.comp (f := fun z : ℝ × ℝ => (z.1,z.1+(b-z.1)*z.2)) (by fun_prop)
    exact fun _ hz => ⟨hz.1.1,affine_mem hz.1.2 hz.2⟩
  have hc : ContinuousOn (fun x => Real.sqrt (b-x)) (Icc a b) := by fun_prop
  apply (hc.smul (continuous_weighted isCompact_Icc root_integrable hg)).congr
  intro x hx
  exact transform_substitution hx.2 (fun t => F (x,t))

theorem transform_continuous {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (transform b f) (Icc a b) :=
  row_continuous (F := fun z => f z.2)
    (hf.comp continuous_snd.continuousOn (fun _ hz => ⟨hz.1.trans hz.2.1,hz.2.2⟩))

/-! ## Existence and uniqueness for the resulting Volterra equation

An exponential change of the unknown makes the integral operator a strict
contraction on the original closed interval.  There is no smallness
condition on the size of the continuous kernel.
-/

omit [CompleteSpace E] in
theorem triangle_integral_continuous {a b : ℝ} {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle a b)) :
    ContinuousOn (fun x => ∫ y in x..b, F (x,y)) (Icc a b) := by
  let G : ℝ × ℝ → E := fun z => F (z.1,z.1+(b-z.1)*z.2)
  have hg : ContinuousOn G (Icc a b ×ˢ Icc 0 1) := by
    apply hF.comp (f := fun z : ℝ × ℝ => (z.1,z.1+(b-z.1)*z.2)) (by fun_prop)
    exact fun _ hz => ⟨hz.1.1,affine_mem hz.1.2 hz.2⟩
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hc : ContinuousOn (fun x => b-x) (Icc a b) := by fun_prop
  apply (hc.smul (continuous_weighted isCompact_Icc hi hg)).congr
  intro x _
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun v => F (x,v)) (b-x) x
  simpa only [G, one_smul, mul_zero, add_zero, mul_one, add_sub_cancel] using he.symm

theorem exp_integral_le {L : ℝ} (hL : 0 < L) (t b : ℝ) :
    (∫ y in t..b, Real.exp (L*(t-y))) ≤ L⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun y => Real.exp (L*y)) t,
    intervalIntegral.integral_comp_mul_left Real.exp hL.ne', integral_exp,
    sub_self, mul_zero, Real.exp_zero, smul_eq_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hL.le)
    (sub_le_self _ (Real.exp_pos _).le)

def damp (L : ℝ) (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (L * (p.1 - p.2)) * K p

omit [CompleteSpace E] in
theorem damp_continuous {a b : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (triangle a b)) (L : ℝ) :
    ContinuousOn (damp L K) (triangle a b) :=
  ContinuousOn.mul (by fun_prop) hK

def equation (a b : ℝ) (K : ℝ × ℝ → ℝ) (g f : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, f t = g t + ∫ y in t..b, K (t,y) • f y

namespace Volterra
variable {a b : ℝ} {K : ℝ × ℝ → ℝ} {g : ℝ → E}

omit [CompleteSpace E] in
theorem damped_field (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (L : ℝ) (x : C(Icc a b,E)) :
    ContinuousOn (fun p : ℝ × ℝ => damp L K p • x (projIcc a b h p.2)) (triangle a b) :=
  (damp_continuous hK L).smul
    (x.continuous.comp (continuous_projIcc.comp continuous_snd)).continuousOn

def operator (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) (L : ℝ) (x : C(Icc a b,E)) : C(Icc a b,E) :=
  ⟨fun t => Real.exp (L*t.val) • g t.val +
      ∫ y in t.val..b, damp L K (t.val,y) • x (projIcc a b h y),
    continuousOn_iff_continuous_restrict.mp
      ((((continuous_const.mul continuous_id').rexp).continuousOn.smul hg).add
        (triangle_integral_continuous (damped_field h hK L x)))⟩

omit [CompleteSpace E] in
omit [NormedSpace ℝ E] in
theorem slice_integrable {t : ℝ} (ht : t ∈ Icc a b) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle a b)) :
    IntervalIntegrable (fun y => F (t,y)) volume t b :=
  (hF.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hy => ⟨ht.1,hy⟩)).intervalIntegrable_of_Icc ht.2

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
theorem operator_lipschitz (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hb : ∀ z ∈ triangle a b, ‖K z‖ ≤ M) (x y : C(Icc a b,E)) :
    dist (operator h hK hg L x) (operator h hK hg L y) ≤ (M / L) * dist x y := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let A := fun (z : C(Icc a b,E)) (v : ℝ) => damp L K (t.val,v) • z (projIcc a b h v)
  have hi (z : C(Icc a b,E)) : IntervalIntegrable (A z) volume t.val b :=
    slice_integrable t.property (damped_field h hK L z)
  change dist (Real.exp (L*t.val) • g t.val + ∫ v in t.val..b, A x v)
    (Real.exp (L*t.val) • g t.val + ∫ v in t.val..b, A y v) ≤ _
  rw [dist_add_left, dist_eq_norm_sub, ← intervalIntegral.integral_sub (hi x) (hi y)]
  refine (intervalIntegral.norm_integral_le_integral_norm t.property.2).trans ?_
  have hc : Continuous (fun v : ℝ => Real.exp (L*(t.val-v)) * (M * dist x y)) := by fun_prop
  refine (intervalIntegral.integral_mono_on t.property.2 ((hi x).sub (hi y)).norm
    (hc.intervalIntegrable _ _) ?_).trans ?_
  · intro v hv
    dsimp only [A]
    rw [← smul_sub, norm_smul, damp, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← dist_eq_norm_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _ ⟨t.property.1,hv⟩)
      (ContinuousMap.dist_apply_le_dist _) dist_nonneg hM) (Real.exp_pos _).le
  · rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (exp_integral_le hL t.val b)
      (mul_nonneg hM dist_nonneg)).trans (by rw [div_eq_mul_inv]; exact le_of_eq (by poly_close))

omit [CompleteSpace E] in
theorem fixed_iff (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) (L : ℝ) (x : C(Icc a b,E)) (f : ℝ → E)
    (he : ∀ t (ht : t ∈ Icc a b), x ⟨t,ht⟩ = Real.exp (L*t) • f t) :
    Function.IsFixedPt (operator h hK hg L) x ↔ equation a b K g f := by
  have ho (t : Icc a b) : operator h hK hg L x t =
      Real.exp (L*t.val) • (g t.val + ∫ v in t.val..b, K (t.val,v) • f v) := by
    rw [smul_add, ← intervalIntegral.integral_smul]
    change Real.exp (L*t.val) • g t.val +
      (∫ y in t.val..b, damp L K (t.val,y) • x (projIcc a b h y)) = _
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.2]
    intro y hy
    have hy' : y ∈ Icc a b := ⟨t.property.1.trans hy.1, hy.2⟩
    simp only [projIcc_of_mem h hy', he, damp, smul_smul]
    rw [mul_right_comm, ← Real.exp_add, show L*(t.val-y)+L*y = L*t.val by poly_close]
  constructor
  · intro hv t ht
    have hv' : operator h hK hg L x ⟨t,ht⟩ = x ⟨t,ht⟩ :=
      congrArg (fun y : C(Icc a b,E) => y ⟨t,ht⟩) hv
    rw [ho, he] at hv'
    exact smul_right_injective E (Real.exp_ne_zero _) hv'.symm
  · intro hv
    apply ContinuousMap.ext
    intro t
    rw [ho, he t.val t.property, ← hv t.val t.property]

theorem exists_unique (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) :
    ∃ f : ℝ → E, ContinuousOn f (Icc a b) ∧ equation a b K g f ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc a b) → equation a b K g y → EqOn y f (Icc a b) := by
  obtain ⟨M,hM⟩ := (triangle_compact a b).exists_bound_of_continuousOn hK
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM (a,a) ⟨le_rfl,le_rfl,h⟩)
  let L := M + 1
  have hL : 0 < L := by unfold L; positivity
  let κ : NNReal := ⟨M/L, div_nonneg h0 hL.le⟩
  have hc : ContractingWith κ (operator h hK hg L) := by
    refine ⟨NNReal.coe_lt_coe.mp ?_, LipschitzWith.of_dist_le_mul
      (operator_lipschitz h hK hg hL h0 hM)⟩
    exact (div_lt_one hL).mpr (lt_add_one M)
  let x := ContractingWith.fixedPoint _ hc
  let f := fun t : ℝ => Real.exp (-(L*t)) • x (projIcc a b h t)
  have hf : Continuous f := by
    exact Continuous.smul (by fun_prop) (x.continuous.comp continuous_projIcc)
  have he (t : ℝ) (ht : t ∈ Icc a b) : x ⟨t,ht⟩ = Real.exp (L*t) • f t := by
    unfold f
    rw [projIcc_of_mem h ht, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨f,hf.continuousOn,(fixed_iff h hK hg L x f he).mp hc.fixedPoint_isFixedPt,?_⟩
  intro y hy hy' t ht
  let z : C(Icc a b,E) := ⟨fun t => Real.exp (L*t.val) • y t.val,
    Continuous.smul (by fun_prop) (continuousOn_iff_continuous_restrict.mp hy)⟩
  have hz : z = x := hc.fixedPoint_unique
    ((fixed_iff h hK hg L z y (fun _ _ => rfl)).mpr hy')
  apply smul_right_injective E (Real.exp_ne_zero (L*t))
  exact (congrArg (fun w : C(Icc a b,E) => w ⟨t,ht⟩) hz).trans (he t ht)

end Volterra

omit [CompleteSpace E] in
/-- Rectangular Fubini applied to the zero extension of a continuous
function on the closed triangle. -/
theorem triangle_swap {u b : ℝ} (h : u ≤ b) {F : ℝ × ℝ → E}
    (hf : ContinuousOn F (triangle u b)) :
    (∫ x in u..b, ∫ y in x..b, F (x,y)) = ∫ y in u..b, ∫ x in u..y, F (x,y) := by
  let T := triangle u b
  have hi : Integrable (T.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff (triangle_compact _ _).measurableSet).mpr
      (hf.integrableOn_compact (triangle_compact u b))
  have hs := integral_integral_swap (f := fun x y => T.indicator F (x,y)) hi
  have hl (x : ℝ) : (∫ y, T.indicator F (x,y)) =
      (Icc u b).indicator (fun x => ∫ y in x..b, F (x,y)) x := by
    by_cases hx : x ∈ Icc u b
    · rw [indicator_of_mem hx, intervalIntegral.integral_of_le hx.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by simp [T,triangle,indicator,hx.1])
    · rw [indicator_of_notMem hx]
      have he (y : ℝ) : (x,y) ∉ T := fun hy => hx ⟨hy.1,hy.2.1.trans hy.2.2⟩
      simp only [indicator_of_notMem (he _), integral_zero]
  have hr (y : ℝ) : (∫ x, T.indicator F (x,y)) =
      (Icc u b).indicator (fun y => ∫ x in u..y, F (x,y)) y := by
    by_cases hy : y ∈ Icc u b
    · rw [indicator_of_mem hy, intervalIntegral.integral_of_le hy.1,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simp [T,triangle,indicator,hy.2])
    · rw [indicator_of_notMem hy]
      have he (x : ℝ) : (x,y) ∉ T := fun hx => hy ⟨hx.1.trans hx.2.1,hx.2.2⟩
      simp only [indicator_of_notMem (he _), integral_zero]
  simp only [hl,hr,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc] at hs
  simpa only [intervalIntegral.integral_of_le h] using hs

/-- Commutation with an ordinary primitive follows by computing the
third iterate in the two possible orders. -/
theorem transform_primitive {a b : ℝ} {f g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (he : ∀ t ∈ Icc a b, f t = ∫ v in t..b, g v) {u : ℝ} (hu : u ∈ Icc a b) :
    transform b f u = ∫ v in u..b, transform b g v := by
  have hs : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hi : EqOn (transform b (transform b g)) (fun t => Real.pi • f t) (Icc u b) := by
    intro t ht
    dsimp only
    rw [square ht.2 (hg.mono (Icc_subset_Icc (hs ht).1 le_rfl)), he t (hs ht)]
  have hh := transform_congr hu.2 hi
  rw [square hu.2 ((transform_continuous hg).mono hs)] at hh
  have hsmul : transform b (fun t => Real.pi • f t) u = Real.pi • transform b f u := by
    rw [transform, transform, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v _
    exact smul_comm _ _ _
  rw [hsmul] at hh
  exact smul_right_injective E Real.pi_ne_zero hh.symm

end Twisted.Abel

/-! The constant is fixed before filling, the neighborhood afterwards. -/
namespace Twisted.Atlas
open Filter Topology

def quadraticAt (g h k : Tensor) (c : Chart) (x : Triple) : ℝ :=
  deriv (deriv (frameSection g h k c x)) 0 / 2

variable {g inv h k : Tensor}

theorem quadraticAt_continuous (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) :
    ContinuousAt (quadraticAt g h k c) x :=
  (frameSection_jet_zero hg hh hk c (q := x) (unitFrames_independent hx)).2.2.div_const 2

theorem uniform_quadratic (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k) :
    ∃ D : ℝ, ∀ c x, x ∈ unitFrames g c → |quadraticAt g h k c x| ≤ D := by
  have he (c : Chart) : ∃ D : ℝ, ∀ x ∈ unitFrames g c, ‖quadraticAt g h k c x‖ ≤ D :=
    (hg.compact_unitFrames c).exists_bound_of_continuousOn
      (fun _ hx => (quadraticAt_continuous hg hh hk hx).continuousWithinAt)
  choose m hm using he
  obtain ⟨D,hD⟩ := (Set.finite_range m).bddAbove
  refine ⟨D,fun c x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hm c x hx).trans (hD (Set.mem_range_self c))

def CoreNeighborhood (g h k : Tensor) (L : ℝ) : Prop :=
  ∀ c x, x ∈ unitFrames g c → w x.1 = 0 → normalTrace c x = 1 →
    ∀ᶠ y in 𝓝 x, L + 2 ≤ quadraticAt g h k c y

theorem choose_core_constant (hg : IsMetric g inv) (hh : Variation h)
    {band : Tensor} (hb : Variation band) (C L C₁ : ℝ) :
    ∃ B : ℝ, C₁ + 1 ≤ B ∧
      ∀ {b : Cylinder} {r : OrbitCoordinates b}, Hopf.RadialCharts r →
      ∀ k : Tensor, Variation k → r.CoreFormula g band k C B → CoreNeighborhood g h k L := by
  obtain ⟨D,hD⟩ := uniform_quadratic hg hh (hb.scaled C)
  refine ⟨max (C₁+1) (D+L+3), le_max_left _ _, ?_⟩
  intro b r hr k hk hf c x hx hp ht
  have he : quadraticAt g h k c x =
      quadraticAt g h (scaledTensor C band) c x + max (C₁+1) (D+L+3) :=
    core_trace_gain hr hg hh hb hk hf hx hp ht
  have hl : L+2 < quadraticAt g h k c x := by
    rw [he]
    linarith only [(abs_le.mp (hD c x hx)).1, le_max_right (C₁+1) (D+L+3)]
  filter_upwards [(quadraticAt_continuous hg hh hk hx).eventually (lt_mem_nhds hl)] with y hy
  exact hy.le

end Twisted.Atlas

/-! The initial sectional value. -/
namespace Twisted.Motion
open Atlas

theorem initial_eq (g h k : Tensor) (c : Chart) (x : Triple) :
    frameSection g h k c x 0 = frameSection g h 0 c x 0 := by
  simp only [frameSection, family_at_zero]

/- Separate the part requiring graph coordinates from the cores by a
positive radius, after the coefficient of the correction is known. -/

/-!
# Uniform remainder from bounded orthonormal frames

The Taylor cover is required only on the unit frames of the background
over the four closed coordinate balls. Covariance is used at the single
metric parameter under test. Thus no smooth dependence of the selected
chart or normalized frame on that parameter is needed.
-/

def ChartCovariance : Prop :=
  ∀ (m h : Atlas.Tensor), Atlas.IsMetric m h → ∀ f : Atlas.Frame,
    ∃ f' : Atlas.Frame, f'.point ∈ Metric.closedBall (0:Atlas.X) 1 ∧
      Atlas.SamePoint f'.chart f'.point f.chart f.point ∧
      Atlas.sec m h f' = Atlas.sec m h f

variable {d : Data} {k inv : Atlas.Tensor} {a : FieldOnCylinder} {L B : ℝ}

/-- Chart covariance and Gram-Schmidt transfer the value of the tested
sectional curvature to one of the bounded unit frames. -/
theorem ChartCovariance.unitRepresentative (cov : ChartCovariance)
    (hg : Atlas.IsMetric d.g inv) (hh : Atlas.Variation d.h₁) (hk : Atlas.Variation k)
    {s : ℝ} (hm : Atlas.IsMetric (Atlas.family d.g d.h₁ k s)
      (Atlas.inverseField (Atlas.family d.g d.h₁ k s))) (f : Atlas.Frame) :
    ∃ c x, ∃ hx : x ∈ Atlas.unitFrames d.g c,
      Atlas.SamePoint c x.1 f.chart f.point ∧
      familySectional d k s (Atlas.unitFrame d.g c x hx) = familySectional d k s f := by
  obtain ⟨f',hp,hpt,he⟩ := cov _ _ hm f
  obtain ⟨x,hx,hp',hline⟩ := hg.normalize_frame_family f' hp
  refine ⟨f'.chart,x,hx,?_,?_⟩
  · rw [hp']
    exact hpt
  · exact (congrFun (hline d.h₁ k hh hk) s).symm.trans he

end Twisted.Motion

/-! Directional forms for the curvature calculation in a single chart. -/
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas

-- Cache the standard nested operator-space instances locally to this namespace.
scoped instance coordNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordNorm2 : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordSpace2 : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

def firstD (g : Tensor) (c : Chart) (p a b w : X) : ℝ :=
  fderiv ℝ (coordinateForm g c) p w a b

def secondD (g : Tensor) (c : Chart) (p a b w z : X) : ℝ :=
  fderiv ℝ (fderiv ℝ (coordinateForm g c)) p z w a b

def mixedGamma (g : Tensor) (c : Chart) (p i j a : X) : ℝ :=
  (firstD g c p j a i + firstD g c p i a j - firstD g c p i j a) / 2

def raiseVec (h : Tensor) (c : Chart) (p : X) (F : X → ℝ) : X :=
  fun i => ∑ j : I4, h c p i j * F (e j)

def gammaVec (g h : Tensor) (c : Chart) (p i j : X) : X :=
  raiseVec h c p (mixedGamma g c p i j)

def gammaPair (g h : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  mixedGamma g c p i j (gammaVec g h c p k l)

def curvLin (g : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  (secondD g c p j k i l + secondD g c p i l j k -
   secondD g c p j l i k - secondD g c p i k j l) / 2

def curvQuad (g h : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  gammaPair g h c p i l j k - gammaPair g h c p i k j l

end Twisted.Atlas

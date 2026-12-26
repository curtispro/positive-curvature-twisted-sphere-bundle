import Twisted.HopfCoords

noncomputable section
set_option autoImplicit false

/-! Smooth squared depth in the two types of fiber charts. The argument
works for any change of the angular gluing that leaves the radius fixed. -/
namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff

def fiberSquare (c : Chart) (p : X) : ℝ :=
  if c.2 then Complex.normSq (w p) / (1 + Complex.normSq (z p))
  else (1 + Complex.normSq (z p)) * Complex.normSq (w p)

theorem fiberSquare_nonneg (c : Chart) (p : X) : 0 ≤ fiberSquare c p := by
  have hz := Complex.normSq_nonneg (z p)
  have hw := Complex.normSq_nonneg (w p)
  unfold fiberSquare
  split <;> positivity

theorem fiberSquare_smooth (c : Chart) : ContDiff ℝ ∞ (fiberSquare c) := by
  have ha := normSq_smooth.comp z_smooth
  have hb := normSq_smooth.comp w_smooth
  have hh : ∀ y : X, (1:ℝ) + Complex.normSq (z y) ≠ 0 := fun y =>
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
  rcases c with ⟨u,_|_⟩
  · exact (contDiff_const.add ha).mul hb
  · exact hb.div (contDiff_const.add ha) hh

def chartDepth (c : Chart) (p : X) : ℝ := 2 * Real.arctan (Real.sqrt (fiberSquare c p))

theorem chartDepth_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    chartDepth c p = if c.2 then Real.pi - time c p else time c p := by
  have h := (radius_pos c hw).le
  rcases c with ⟨u,_|_⟩
  · simp only [chartDepth, fiberSquare, Bool.false_eq_true, if_false,
      ← radius_sq_finite u p, Real.sqrt_sq h, time]
  · simp only [chartDepth, fiberSquare, if_true, ← radius_inv_sq_recip u p,
      Real.sqrt_sq (inv_nonneg.mpr h), time_recip hw]

theorem chartDepth_zero (c : Chart) {p : X} (hw : w p = 0) :
    chartDepth c p = 0 := by simp [chartDepth, fiberSquare, hw]

theorem chartDepth_small (c : Chart) {p : X} (hw : w p = 0) :
    ∀ᶠ y in 𝓝 p, chartDepth c y < Real.pi / 2 := by
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  exact hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; exact Real.pi_div_two_pos))

/-- These equalities refer only to the radial coordinate. They allow an
arbitrary smooth change of the angular labels and their derivatives. -/
structure RadialCharts {b : Cylinder} (r : OrbitCoordinates b) : Prop where
  none : ∀ {c p}, r.read c p = Option.none ↔ w p = 0
  radial : ∀ {c p}, w p ≠ 0 → r.radialTime c p = time c p

theorem RadialCharts.depth_eq {b : Cylinder} {r : OrbitCoordinates b}
    (h : RadialCharts r) {c : Chart} {p : X} (hp : r.read c p = Option.none) :
    ∀ᶠ y in 𝓝 p, r.depth c y = chartDepth c y := by
  filter_upwards [chartDepth_small c (h.none.mp hp)] with y hy
  by_cases hw : w y = 0
  · simp [OrbitCoordinates.depth, OrbitCoordinates.radialTime, h.none.mpr hw,
      chartDepth_zero c hw, Real.pi_pos.le]
  rw [chartDepth_eq c hw] at hy ⊢
  unfold OrbitCoordinates.depth
  rw [h.radial hw]
  split at hy <;> rename_i hi
  · rw [if_pos hi, min_eq_right (by linarith)]
  · rw [if_neg hi, min_eq_left (by linarith)]

theorem RadialCharts.core {b : Cylinder} {r : OrbitCoordinates b}
    (h : RadialCharts r) : r.CoreCharts := by
  intro c p hp n
  have hf : ContDiffAt ℝ n (fiberSquare c) p :=
    (contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt
  apply (contDiffAt_atanSquare hf (Eventually.of_forall (fiberSquare_nonneg c))).congr_of_eventuallyEq
  filter_upwards [h.depth_eq hp] with y hy
  exact congrArg (fun x : ℝ => x^2) hy

end Twisted.Hopf

/-! ## SmoothLift -/
namespace Twisted.OrbitCoordinates
open Atlas Filter
open scoped Topology
variable {b : Cylinder} (r : OrbitCoordinates b)

theorem near_core (h : r.CoreCharts) (c : Chart) (p : X) (hp : r.read c p = none)
    {u : ℝ} (hu : 0 < u) : ∀ᶠ y in 𝓝 p, |r.depth c y| < u := by
  have h₀ : r.depth c p = 0 := by simp [depth, radialTime, hp, Real.pi_pos.le]
  have ha := (h c p hp 1).continuousAt
  have hb : (fun y => (r.depth c y)^2) p < u^2 := by
    dsimp
    rw [h₀, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_pos hu
  filter_upwards [ha.eventually (gt_mem_nhds hb)] with y hy
  change (r.depth c y)^2 < u^2 at hy
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hy hu.le)

theorem square_zero (h : r.CoreCharts) (g : Tensor) (U : OrbitPoint → X)
    {v : FieldOnCylinder} (hv : InteriorSupport v) (c : Chart) (p : X)
    (hp : r.read c p = none) : ∀ᶠ y in 𝓝 p, ∀ i j, r.square g U v c y i j = 0 := by
  obtain ⟨u,hu,he⟩ := hv
  filter_upwards [r.near_core h c p hp hu] with y hy
  intro i j
  cases hr : r.read c y with
  | none => simp [square, hr]
  | some a =>
    have hm := (abs_lt.mp hy).2
    simp only [depth, radialTime, hr, min_lt_iff] at hm
    have hv' := he a.t a.q (hm.imp_right (by intro h'; linarith))
    simp only [square, hr, hv', zero_mul]

theorem smooth_potential (h : r.CoreCharts) (ho : r.RegularCharts)
    (B : ℝ) {u : ℝ} (hu : 0 < u) (hs : 2*u < Real.pi) (c : Chart) (n : ℕ) :
    ContDiff ℝ n (fun y => Conformal.potential B hu (r.radialTime c y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : r.read c p = none
  · have hd : ContDiffAt ℝ n (fun y => -B * (r.depth c y)^2 / 2) p :=
      (contDiffAt_const.mul (h c p hp n)).div_const _
    apply hd.congr_of_eventuallyEq
    filter_upwards [r.near_core h c p hp (half_pos hu)] with y hy
    unfold depth at hy ⊢
    rcases le_total (r.radialTime c y) (Real.pi-r.radialTime c y) with hl | hl
    · rw [min_eq_left hl] at hy ⊢
      exact Conformal.potential_left B hu hs hy
    · rw [min_eq_right hl] at hy ⊢
      rw [abs_sub_comm] at hy
      exact Conformal.potential_right B hu hs hy
  obtain ⟨a,hr,ha⟩ := ho c p hp
  apply ((Conformal.potential_smooth B hu n).contDiffAt.comp p (ha n).1).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [Function.comp_apply, radialTime, hy]

theorem smooth_dual {g : Tensor} (hg : Variation g) {n : ℕ} {p : X} {U : X → X}
    (hu : ContDiffAt ℝ n U p) (c : Chart) (j : I4) :
    ContDiffAt ℝ n (fun y => dualRow g c y (U y) j) p := by
  unfold dualRow
  apply ContDiffAt.sum
  intro i _
  have hei : ContDiff ℝ n (fun z : X => z i) := by fun_prop
  exact (hg.smooth c i j n).contDiffAt.mul (hei.contDiffAt.comp p hu)

theorem square_smooth (h : r.CoreCharts) (ho : r.RegularCharts) {g : Tensor}
    (hg : Variation g) (U : OrbitPoint → X) (hU : U = OrbitPoint.T ∨ U = OrbitPoint.X)
    {v : FieldOnCylinder} (hv : SmoothField v) (hs : InteriorSupport v)
    (c : Chart) (i j : I4) (n : ℕ) :
    ContDiff ℝ n (fun y => r.square g U v c y i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : r.read c p = none
  · have hz : ContDiffAt ℝ n (fun _ : X => (0:ℝ)) p := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [r.square_zero h g U hs c p hp] with y hy
    exact hy i j
  obtain ⟨a,hr,ha⟩ := ho c p hp
  obtain ⟨f,hf,he⟩ := hv
  have hu : ContDiffAt ℝ n (fun y => U (a y)) p := by
    rcases hU with rfl | rfl
    · exact (ha n).2.2.1
    · exact (ha n).2.2.2
  have h₁ := (hf n).contDiffAt.comp p ((ha n).1.prodMk (ha n).2.1)
  apply ((h₁.mul (smooth_dual hg hu c i)).mul (smooth_dual hg hu c j)).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [square, hy, Function.comp_apply, he]

theorem square_symm (g : Tensor) (U : OrbitPoint → X) (v : FieldOnCylinder)
    (c : Chart) (p : X) (i j : I4) :
    r.square g U v c p i j = r.square g U v c p j i := by
  cases hr : r.read c p <;> simp only [square, hr]
  ring

/-- This identity holds on a neighborhood of each core point. Thus the
entire germ used in the curvature computation is independent of the filling. -/
def CoreFormula (r : OrbitCoordinates b) (g band k : Tensor) (scale B : ℝ) : Prop :=
  ∀ c p, r.read c p = none → ∀ᶠ y in 𝓝 p, ∀ i j,
    k c y i j = scale * band c y i j - B * (r.depth c y)^2 * g c y i j

theorem extend_second {d : Data} (s : OrbitCoordinates d.b)
    (h : s.CoreCharts) (ho : s.RegularCharts) (hg : Variation d.g) (hk : Variation d.kBand)
    {T B u : ℝ} {v : FieldOnCylinder} (hu : 0 < u) (hs : 2*u < Real.pi)
    (hf : d.F = Conformal.potential B hu)
    (ht : SmoothField (timeCorrection d T)) (ht' : InteriorSupport (timeCorrection d T))
    (hv : SmoothField (d.radialPrimitive T v)) (hv' : InteriorSupport (d.radialPrimitive T v)) :
    Variation (second d (s.lift d.g) T v) ∧
    s.CoreFormula d.g d.kBand (second d (s.lift d.g) T v) d.scale B := by
  refine ⟨⟨?_,?_,s.second_compatible hg.transition hk.transition T v⟩,?_⟩
  · intro c i j n
    have hp : ContDiff ℝ n (fun y => d.F (s.radialTime c y)) := by
      rw [hf]
      exact s.smooth_potential h ho B hu hs c n
    exact (((contDiff_const.mul (hk.smooth c i j n)).add
      (contDiff_const.mul (hp.mul (hg.smooth c i j n)))).add
      (s.square_smooth h ho hg _ (.inl rfl) ht ht' c i j n)).add
      (s.square_smooth h ho hg _ (.inr rfl) hv hv' c i j n)
  · intro c p i j
    simp only [second, lift]
    rw [hk.symmetry c p i j, hg.symmetry c p i j, s.square_symm _ _ _ c p i j,
      s.square_symm _ OrbitPoint.X _ c p i j]
  · intro c p hp
    filter_upwards [s.square_zero h d.g OrbitPoint.T ht' c p hp,
      s.square_zero h d.g OrbitPoint.X hv' c p hp,
      s.near_core h c p hp (half_pos hu)] with y hy hz hw
    intro i j
    simp only [second, lift, hy i j, hz i j, hf, add_zero]
    unfold depth at hw ⊢
    rcases le_total (s.radialTime c y) (Real.pi-s.radialTime c y) with hl | hl
    · rw [min_eq_left hl] at hw ⊢
      rw [Conformal.potential_left B hu hs hw]
      poly_close
    · rw [min_eq_right hl] at hw ⊢
      rw [abs_sub_comm] at hw
      rw [Conformal.potential_right B hu hs hw]
      poly_close

end Twisted.OrbitCoordinates

/-! The normal form at a core of the first Hirzebruch surface. -/
namespace Twisted.Atlas

def fiberScale (c : Chart) (p : X) : ℝ :=
  if c.2 then 4 / (1 + Complex.normSq (z p)) else 4 * (1 + Complex.normSq (z p))

def normalForm (c : Chart) (p u v : X) : ℝ :=
  fiberScale c p * (u 2 * v 2 + u 3 * v 3)

structure CoreJet (g k₀ k : Tensor) (c : Chart) (p : X) (B : ℝ) : Prop where
  value : ∀ i j, k c p i j = k₀ c p i j
  first : ∀ i j a, dg k c p i j a = dg k₀ c p i j a
  second : ∀ i j a b, ddg k c p i j a b = ddg k₀ c p i j a b -
    2 * B * normalForm c p (e a) (e b) * g c p i j

/-! Computation of the full coordinate two-jet of the actual correction.
The smooth factor multiplying the normal quadratic form has value one
after the arctangent is divided by its argument. -/
open Filter Hopf
open scoped Topology ContDiff

private def fiberNorm (p : X) : ℝ := p 2 * p 2 + p 3 * p 3

private theorem fiberNorm_smooth : ContDiff ℝ ∞ fiberNorm := by
  unfold fiberNorm
  fun_prop

private theorem diff_of_smooth {f : X → ℝ} (h : ContDiff ℝ ∞ f) :
    Differentiable ℝ f := h.differentiable (by simp)

private theorem diff_partial {f : X → ℝ} (h : ContDiff ℝ ∞ f) (i : I4) :
    Differentiable ℝ (partialD i f) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_infty.mp h 2).fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  exact hd.clm_apply (differentiable_const _)

private theorem pd_mul {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a : I4) (p : X) :
    partialD a (fun y => f y * g y) p =
      f p * partialD a g p + g p * partialD a f p := by
  unfold partialD
  rw [fderiv_fun_mul (hf p) (hg p)]
  rfl

private theorem pd_sub {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a : I4) (p : X) :
    partialD a (fun y => f y - g y) p =
      partialD a f p - partialD a g p := by
  unfold partialD
  rw [fderiv_fun_sub (hf p) (hg p)]
  rfl

private theorem pd_add {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a : I4) (p : X) :
    partialD a (fun y => f y + g y) p =
      partialD a f p + partialD a g p := by
  unfold partialD
  rw [fderiv_fun_add (hf p) (hg p)]
  rfl

private theorem pd_apply (a i : I4) (p : X) : partialD a (fun y => y i) p = e a i := by
  let L : X →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ L p (e a) = _
  rw [L.fderiv]
  rfl

private theorem pd_fiberNorm (a : I4) :
    partialD a fiberNorm = fun p => 2 * e a 2 * p 2 + 2 * e a 3 * p 3 := by
  funext p
  have h (i : I4) : Differentiable ℝ (fun y : X => y i) := by fun_prop
  unfold fiberNorm
  rw [pd_add ((h 2).fun_mul (h 2)) ((h 3).fun_mul (h 3)), pd_mul (h 2) (h 2), pd_mul (h 3) (h 3)]
  simp only [pd_apply]
  ring

private theorem pp_fiberNorm (a b : I4) (p : X) :
    partialD b (partialD a fiberNorm) p =
      2 * (e a 2 * e b 2 + e a 3 * e b 3) := by
  rw [pd_fiberNorm]
  have h (i : I4) : Differentiable ℝ (fun y : X => y i) := by fun_prop
  have he (i : I4) : Differentiable ℝ (fun y : X => 2 * e a i * y i) := by fun_prop
  rw [pd_add (he 2) (he 3)]
  unfold partialD
  rw [fderiv_const_mul (h 2 p), fderiv_const_mul (h 3 p)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hh (i : I4) : fderiv ℝ (fun y : X => y i) p (e b) = e b i := pd_apply b i p
  rw [hh, hh]
  poly_close

private theorem product_jet {p : X} (hp : w p = 0) {f u v : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : f =ᶠ[𝓝 p] fun y => u y - fiberNorm y * v y) (a b : I4) :
    f p = u p ∧ partialD a f p = partialD a u p ∧
      partialD b (partialD a f) p = partialD b (partialD a u) p -
        2 * (e a 2 * e b 2 + e a 3 * e b 3) * v p := by
  have h₂ : p 2 = 0 := congrArg Complex.re hp
  have h₃ : p 3 = 0 := congrArg Complex.im hp
  have hz : fiberNorm p = 0 := by simp [fiberNorm,h₂,h₃]
  have hd (j : I4) : partialD j fiberNorm p = 0 := by simp [pd_fiberNorm,h₂,h₃]
  have hn := diff_of_smooth fiberNorm_smooth
  have hv' := diff_of_smooth hv
  have hf : partialD a f =ᶠ[𝓝 p] fun y => partialD a u y -
      (fiberNorm y * partialD a v y + v y * partialD a fiberNorm y) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ f y (e a) = _
    rw [hy]
    exact (pd_sub (diff_of_smooth hu) (hn.fun_mul hv') a y).trans
      (by rw [pd_mul hn hv'])
  refine ⟨he.eq_of_nhds.trans (by simp [hz]), hf.eq_of_nhds.trans (by simp [hz,hd]), ?_⟩
  let l := hn.fun_mul (diff_partial hv a)
  let r := hv'.fun_mul (diff_partial fiberNorm_smooth a)
  change fderiv ℝ (partialD a f) p (e b) = _
  rw [hf.fderiv_eq]
  refine (pd_sub (diff_partial hu a) (l.fun_add r) b p).trans ?_
  rw [pd_add l r, pd_mul hn (diff_partial hv a), pd_mul hv' (diff_partial fiberNorm_smooth a),
    hz, hd, hd, pp_fiberNorm]
  poly_close

theorem fiberScale_smooth (c : Chart) : ContDiff ℝ ∞ (fiberScale c) := by
  have ha := normSq_smooth.comp z_smooth
  rcases c with ⟨u,_|_⟩
  · exact contDiff_const.mul (contDiff_const.add ha)
  · exact contDiff_const.div (contDiff_const.add ha)
      (fun y => (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne')

private def prefactor (c : Chart) (p : X) : ℝ :=
  fiberScale c p * (atanFactor (fiberSquare c p))^2

private theorem prefactor_smooth (c : Chart) : ContDiff ℝ ∞ (prefactor c) :=
  (fiberScale_smooth c).mul (((contDiff_infty.mpr atanFactor_smooth).comp
    (fiberSquare_smooth c)).pow 2)

private theorem prefactor_at_core (c : Chart) {p : X} (hw : w p = 0) :
    prefactor c p = fiberScale c p := by simp [prefactor, fiberSquare, hw, atanFactor_zero]

private theorem chartDepth_squared (c : Chart) (p : X) :
    (chartDepth c p)^2 = fiberNorm p * prefactor c p := by
  rw [chartDepth, atanSquare_eq (fiberSquare_nonneg c p), prefactor]
  have he : Complex.normSq (w p) = fiberNorm p := Complex.normSq_apply _
  unfold fiberSquare fiberScale
  rw [he]
  split <;> poly_close

/-- The computed two-jet, in all four charts and for every entry. -/
theorem coreJet_of_formula {b : Cylinder} {r : OrbitCoordinates b}
    (hr : RadialCharts r) {g band k : Tensor} (hg : Variation g) (hb : Variation band)
    {C B : ℝ} (hf : r.CoreFormula g band k C B) (c : Chart) {p : X} (hp : w p = 0) :
    CoreJet g (fun d y i j => C * band d y i j) k c p B := by
  have hn : r.read c p = none := hr.none.mpr hp
  let V (i j : I4) (y : X) := B * prefactor c y * g c y i j
  let U (i j : I4) (y : X) := C * band c y i j
  have hu (i j : I4) : ContDiff ℝ ∞ (U i j) :=
    contDiff_const.mul (contDiff_infty.mpr (hb.smooth c i j))
  have hv (i j : I4) : ContDiff ℝ ∞ (V i j) :=
    (contDiff_const.mul (prefactor_smooth c)).mul (contDiff_infty.mpr (hg.smooth c i j))
  have he (i j : I4) :
      (fun y => k c y i j) =ᶠ[𝓝 p] fun y => U i j y - fiberNorm y * V i j y := by
    filter_upwards [hr.depth_eq hn, hf c p hn] with y hy h
    dsimp only [U, V]
    rw [h i j, hy, chartDepth_squared]
    poly_close
  have hj (i j : I4) := product_jet hp (hu i j) (hv i j) (he i j)
  refine ⟨fun i j => (hj i j 0 0).1, fun i j a => (hj i j a 0).2.1, ?_⟩
  intro i j a d
  refine (hj i j a d).2.2.trans ?_
  dsimp only [V, U, ddg, dg, normalForm]
  rw [prefactor_at_core c hp]
  poly_close

end Twisted.Atlas

/-!
# Angular relabeling in the two disk bundles

At each regular time the gluing may be any equivalence of the sphere of
labels. Recover the original label by applying its inverse at the recovered
time. The core calculation is independent of angular derivatives.
-/

namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff

/-- The representatives may be in any chart of the atlas. -/
structure AngularCharts (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop where
  represents : ∀ t q, regular t →
    SamePoint (b.chart t q) (b.point t q)
      (chart (A t q)) (point (Real.tan (t / 2)) (A t q))

namespace AngularCharts
variable {b : Cylinder} {A : ℝ → Label ≃ Label}

def inverseLabel (A : ℝ → Label ≃ Label) (c : Chart) (p : X) (hw : w p ≠ 0) : Label :=
  (A (time c p)).symm (label c p hw)

theorem recover (h : AngularCharts b A) {c : Chart} {p : X} {t : ℝ} {q : Label}
    (ht : regular t) (hw : w p ≠ 0) (hp : SamePoint (b.chart t q) (b.point t q) c p) :
    time c p = t ∧ inverseLabel A c p hw = q := by
  obtain ⟨ht',hq⟩ := Hopf.recover ht hw ((h.represents t q ht).symm.trans hp)
  refine ⟨ht', ?_⟩
  rw [inverseLabel, ht', hq, Equiv.symm_apply_apply]

theorem nonzero (h : AngularCharts b A) {c : Chart} {p : X} {t : ℝ} {q : Label}
    (ht : regular t) (hp : SamePoint (b.chart t q) (b.point t q) c p) : w p ≠ 0 :=
  nonzero_of_samePoint ht ((h.represents t q ht).symm.trans hp)

theorem injective (h : AngularCharts b A) : b.RegularInjective := by
  intro s t u v hs ht hp
  have hw := h.nonzero hs hp
  obtain ⟨hs',hu⟩ := h.recover hs hw hp
  obtain ⟨ht',hv⟩ := h.recover ht hw (SamePoint.refl _ _)
  exact ⟨hs'.symm.trans ht', hu.symm.trans hv⟩

theorem cover (h : AngularCharts b A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    OrbitCoordinates.liesOver b c p (time c p, inverseLabel A c p hw) := by
  have ht := time_regular c hw
  refine ⟨ht, (h.represents _ _ ht).trans ?_⟩
  simp only [inverseLabel, Equiv.apply_symm_apply]
  exact Hopf.cover c hw

theorem read_known (h : AngularCharts b A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    (OrbitCoordinates.of_injective h.injective).read c p =
      some (OrbitCoordinates.inChart b c (time c p, inverseLabel A c p hw)) :=
  OrbitCoordinates.readAt_known h.injective (h.cover c hw)

theorem radialCharts (h : AngularCharts b A) :
    RadialCharts (OrbitCoordinates.of_injective h.injective) := by
  constructor
  · intro c p
    constructor
    · intro he
      by_contra hw
      rw [h.read_known c hw] at he
      contradiction
    · intro hw
      have he : ¬∃ a, OrbitCoordinates.liesOver b c p a := by
        rintro ⟨a,ht,hp⟩
        exact h.nonzero ht hp hw
      change OrbitCoordinates.readAt b c p = none
      rw [OrbitCoordinates.readAt, dif_neg he]
  · intro c p hw
    rw [OrbitCoordinates.radialTime, h.read_known c hw]
    rfl

theorem coreCharts (h : AngularCharts b A) :
    (OrbitCoordinates.of_injective h.injective).CoreCharts :=
  h.radialCharts.core

/-- Evaluate a vector field on the label sphere, extending it by zero for
the sole purpose of taking derivatives within that sphere. -/
def onSphere (f : ℝ → Label → X) (x : ℝ × X) : X :=
  if h : LabelExtension.square x.2 = 1 then f x.1 ⟨x.2, h⟩ else 0

theorem onSphere_eq (f : ℝ → Label → X) (t : ℝ) (q : Label) :
    onSphere f (t,q.val) = f t q := by
  unfold onSphere
  rw [dif_pos (show LabelExtension.square (t,q.val).2 = 1 from q.property)]

def inverseValue (A : ℝ → Label ≃ Label) : ℝ × X → X :=
  onSphere fun t q => ((A t).symm q).val

def SmoothInverse (A : ℝ → Label ≃ Label) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (inverseValue A) LabelExtension.regularLabels

/-- The field components in a fixed chart are defined over all regular
times and labels that fall in this chart. The chosen cylinder chart may
switch inside this domain. -/
def frameDomain (b : Cylinder) (c : Chart) : Set (ℝ × X) :=
  {x | ∃ q : Label, x.2 = q.val ∧ regular x.1 ∧
    overlap (b.chart x.1 q) c (b.point x.1 q)}

def field (b : Cylinder) (c : Chart) (F : OrbitPoint → X) : ℝ × X → X :=
  onSphere fun t q => F (OrbitCoordinates.inChart b c (t,q))

def SmoothFrame (b : Cylinder) : Prop :=
  ∀ (c : Chart) (n : ℕ), ContDiffOn ℝ n (field b c OrbitPoint.T) (frameDomain b c) ∧
    ContDiffOn ℝ n (field b c OrbitPoint.X) (frameDomain b c)

private theorem compose_on {n : ℕ} {f : X → ℝ × X} {g : ℝ × X → X}
    {p : X} {s : Set (ℝ × X)} (hg : ContDiffOn ℝ n g s)
    (hf : ContDiffAt ℝ n f p) (hs : ∀ᶠ y in 𝓝 p, f y ∈ s) :
    ContDiffAt ℝ n (g ∘ f) p :=
  ((hg _ hs.self_of_nhds).comp p hf.contDiffWithinAt
    (Set.mapsTo_preimage f s)).contDiffAt hs

theorem inverseValue_eq (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    inverseValue A (ambientCoords c p) = (inverseLabel A c p hw).val :=
  onSphere_eq (fun t q => ((A t).symm q).val) (time c p) (label c p hw)

theorem inverseValue_smooth (ha : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0)
    (n : ℕ) : ContDiffAt ℝ n (inverseValue A ∘ ambientCoords c) p := by
  apply compose_on (ha n) (contDiffAt_infty.mp (coord_smooth c hw) n)
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  exact ⟨time_regular c hy, labelValue_unit c hy⟩

/-- The inverse angular change acts only on the recovered label. The
actual tangent vectors are transported by the full chart derivative. -/
theorem regularCharts (h : AngularCharts b A) (ha : SmoothInverse A) (hf : SmoothFrame b) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts := by
  intro c p hp
  have hw : w p ≠ 0 := mt h.radialCharts.none.mpr hp
  let q : X → Label := fun y =>
    if hy : w y ≠ 0 then inverseLabel A c y hy else inverseLabel A c p hw
  have h₀ := w_smooth.continuous.continuousAt.eventually_ne hw
  have hq : ∀ᶠ y in 𝓝 p, OrbitCoordinates.liesOver b c y (time c y, q y) := by
    filter_upwards [h₀] with y hy
    simp only [q,dif_pos hy]
    exact h.cover c hy
  let f : X → ℝ × X := fun y => (time c y, (q y).val)
  have hs : ∀ᶠ y in 𝓝 p, f y ∈ frameDomain b c := by
    filter_upwards [hq] with y hy
    exact ⟨q y,rfl, hy.1, (samePoint_iff_change.mp hy.2).1⟩
  refine ⟨fun y => OrbitCoordinates.inChart b c (time c y, q y), ?_, ?_⟩
  · exact hq.mono fun _ hy => OrbitCoordinates.readAt_known h.injective hy
  · intro n
    have ht := contDiffAt_infty.mp (time_smooth c hw) n
    have hv : ContDiffAt ℝ n (fun y => (q y).val) p := by
      apply (inverseValue_smooth ha c hw n).congr_of_eventuallyEq
      filter_upwards [h₀] with y hy
      simp only [q, dif_pos hy, Function.comp_apply, inverseValue_eq A c hy]
    have hfield (F : OrbitPoint → X) (hF : ContDiffOn ℝ n (field b c F) (frameDomain b c)) :
        ContDiffAt ℝ n (fun y => F (OrbitCoordinates.inChart b c (time c y, q y))) p := by
      have hd := compose_on hF (f := f) (ht.prodMk hv) hs
      simpa only [Function.comp_def, f, field, onSphere_eq] using hd
    exact ⟨ht, hv, hfield _ (hf c n).1, hfield _ (hf c n).2⟩

/-! ## Recovering frame smoothness directly from the geometric velocities -/

def forwardValue (A : ℝ → Label ≃ Label) : ℝ × X → X :=
  onSphere fun t q => (A t q).val

def SmoothForward (A : ℝ → Label ≃ Label) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (forwardValue A) LabelExtension.regularLabels

/-- Radial projection in the label variables allows ordinary ambient
differentiation of the map in a fixed chart. -/
def forwardExt (A : ℝ → Label ≃ Label) := forwardValue A ∘ LabelExtension.project

theorem forwardExt_eq (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :
    forwardExt A (t,q.val) = (A t q).val := by
  rw [forwardExt, Function.comp_apply, LabelExtension.project_eq, forwardValue, onSphere_eq]

theorem forwardExt_smooth (ha : SmoothForward A) {t : ℝ} (ht : regular t) (q : Label) :
    ContDiffAt ℝ ∞ (forwardExt A) (t,q.val) := by
  apply contDiffAt_infty.mpr
  intro n
  have hp : 0 < LabelExtension.square (t,q.val).2 := by
    rw [show LabelExtension.square (t,q.val).2 = 1 from q.property]
    exact one_pos
  exact ((ha n _ (LabelExtension.project_mem ht hp)).comp (t,q.val)
    (LabelExtension.project_smooth n (t,q.val) hp).contDiffWithinAt
    (Set.mapsTo_preimage _ _)).contDiffAt (LabelExtension.project_nhds ht hp)

def fixedMap (A : ℝ → Label ≃ Label) (c : Chart) (x : ℝ × X) : X :=
  parameter c (x.1, forwardExt A x)

theorem fixedMap_eq (A : ℝ → Label ≃ Label) (c : Chart) (t : ℝ) (q : Label) :
    fixedMap A c (t,q.val) = parameter c (t,(A t q).val) := by rw [fixedMap, forwardExt_eq]

theorem fixedMap_rep (h : AngularCharts b A) {c : Chart} {t : ℝ} {q : Label}
    (ht : regular t) (ho : overlap (b.chart t q) c (b.point t q)) :
    fixedMap A c (t,q.val) = chartChange (b.chart t q) c (b.point t q) ∧
    primary c.1 (A t q).val ≠ 0 := by
  let p := chartChange (b.chart t q) c (b.point t q)
  have hw : w p ≠ 0 := h.nonzero ht ho.samePoint
  obtain ⟨hr,hq⟩ := Hopf.recover ht hw ((h.represents t q ht).symm.trans ho.samePoint)
  have he : ambientCoords c p = (t,(A t q).val) := Prod.ext hr (congrArg Subtype.val hq)
  rw [fixedMap_eq, ← he, ← hq]
  exact ⟨parameter_ambientCoords c hw, primary_ne c hw⟩

theorem fixedMap_smooth (h : AngularCharts b A) (ha : SmoothForward A)
    {c : Chart} {x : ℝ × X} (hx : x ∈ frameDomain b c) : ContDiffAt ℝ ∞ (fixedMap A c) x := by
  rcases x with ⟨t,y⟩
  obtain ⟨q,hq,ht,ho⟩ := hx
  change y = q.val at hq
  subst y
  have hn : primary c.1 (forwardExt A (t,q.val)) ≠ 0 := by
    rw [forwardExt_eq]
    exact (h.fixedMap_rep ht ho).2
  exact (parameter_smooth c (x := (t,forwardExt A (t,q.val))) ht hn).comp (t,q.val)
    (contDiffAt_fst.prodMk (forwardExt_smooth ha ht q))

/-- Velocities in a fixed chart are the derivatives of the paths obtained
by changing time and by applying the given flow to the original label. -/
def Velocities (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop :=
  ∀ (c : Chart) (t : ℝ) (q : Label), regular t → overlap (b.chart t q) c (b.point t q) →
    HasDerivAt (fun u => parameter c (u,(A u q).val))
      (OrbitCoordinates.inChart b c (t,q)).T t ∧
    HasDerivAt (fun u => parameter c (t,(A t (b.φ u q)).val))
      (OrbitCoordinates.inChart b c (t,q)).X 0

private theorem field_smooth_of_eq (h : AngularCharts b A) (ha : SmoothForward A)
    {c : Chart} {F : OrbitPoint → X} {v : ℝ × X → ℝ × X} (hv : ContDiff ℝ ∞ v)
    (he : ∀ t q, regular t → overlap (b.chart t q) c (b.point t q) →
      F (OrbitCoordinates.inChart b c (t,q)) = fderiv ℝ (fixedMap A c) (t,q.val) (v (t,q.val)))
    (n : ℕ) : ContDiffOn ℝ n (field b c F) (frameDomain b c) := by
  intro x hx
  have hd : ContDiffAt ℝ n (fderiv ℝ (fixedMap A c)) x :=
    (h.fixedMap_smooth ha hx).fderiv_right
      (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) + 1 ≤ ⊤))
  apply (hd.clm_apply (contDiff_infty.mp hv n).contDiffAt).contDiffWithinAt.congr_of_mem _ hx
  rintro ⟨t,y⟩ ⟨q,hq,ht,ho⟩
  change y = q.val at hq
  subst y
  rw [field, onSphere_eq]
  exact he t q ht ho

theorem smoothFrame (h : AngularCharts b A) (ha : SmoothForward A) (hv : Velocities b A) :
    SmoothFrame b := by
  obtain ⟨Φ,hΦ,hflow⟩ := b.smoothFlow
  have hs := contDiff_infty.mpr hΦ
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hs.fderiv_right (by simp)
  let v : ℝ × X → ℝ × X := fun x => (0, fderiv ℝ Φ (0,x.2) (1,0))
  have hv' : ContDiff ℝ ∞ v := contDiff_const.prodMk
    ((hd.comp (contDiff_const.prodMk contDiff_snd)).clm_apply contDiff_const)
  intro c n
  constructor
  · refine h.field_smooth_of_eq ha (v := fun _ => (1,0)) contDiff_const ?_ n
    intro t q ht ho
    have hx : (t,q.val) ∈ frameDomain b c := ⟨q,rfl,ht,ho⟩
    have hm := (h.fixedMap_smooth ha hx).differentiableAt (by simp)
    have hr := hm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
    have he : (fun u => parameter c (u,(A u q).val)) =ᶠ[𝓝 t]
        fixedMap A c ∘ (fun u => (u,q.val)) :=
      Eventually.of_forall fun u => (fixedMap_eq A c u q).symm
    exact (hv c t q ht ho).1.unique (hr.congr_of_eventuallyEq he)
  · refine h.field_smooth_of_eq ha hv' ?_ n
    intro t q ht ho
    have hx : (t,q.val) ∈ frameDomain b c := ⟨q,rfl,ht,ho⟩
    have hm : DifferentiableAt ℝ (fixedMap A c) (t,(b.φ 0 q).val) := by
      rw [b.start]
      exact (h.fixedMap_smooth ha hx).differentiableAt (by simp)
    have hdΦ := ((hs.differentiable (by simp)) (0,q.val)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q.val))
    have hp : HasDerivAt (fun s => (b.φ s q).val) (fderiv ℝ Φ (0,q.val) (1,0)) 0 :=
      hdΦ.congr_of_eventuallyEq (Eventually.of_forall fun u => (hflow u q).symm)
    have hr := hm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk hp)
    have he : (fun u => parameter c (t,(A t (b.φ u q)).val)) =ᶠ[𝓝 0]
        fixedMap A c ∘ (fun u => (t,(b.φ u q).val)) :=
      Eventually.of_forall fun u => (fixedMap_eq A c t (b.φ u q)).symm
    simpa only [v, b.start] using (hv c t q ht ho).2.unique (hr.congr_of_eventuallyEq he)

theorem regular_of_velocities (h : AngularCharts b A) (ha : SmoothForward A)
    (hi : SmoothInverse A) (hv : Velocities b A) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts :=
  h.regularCharts hi (h.smoothFrame ha hv)

/-- For geometric velocities it suffices to check the derivatives in the
chosen chart, held fixed as the path varies. This avoids differentiating
the discontinuous choice of chart. -/
def ChosenVelocities (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop :=
  ∀ t q, regular t →
    HasDerivAt (fun u => parameter (b.chart t q) (u,(A u q).val)) (b.T t q) t ∧
    HasDerivAt (fun u => parameter (b.chart t q) (t,(A t (b.φ u q)).val)) (b.X t q) 0

theorem parameter_rep {c : Chart} {t : ℝ} {q : Label}
    (ht : regular t) (hn : primary c.1 q.val ≠ 0) :
    SamePoint (chart q) (point (Real.tan (t / 2)) q) c (parameter c (t,q.val)) := by
  rcases c with ⟨u,v⟩
  have h : SamePoint (chart q) (point (Real.tan (t / 2)) q)
      (u,false) (parameter (u,false) (t,q.val)) := by
    cases u
    · exact first hn _
    · exact second hn _
  cases v
  · exact h
  · have hf := h.trans (.fiber u false _ (nonzero_of_samePoint ht h))
    simpa only [parameter, changeFiber, pack_z, pack_w, Bool.false_eq_true, if_true, if_false]
      using hf

private theorem parameter_change_along (ha : SmoothForward A)
    {c d : Chart} {τ : ℝ → ℝ} {σ : ℝ → Label} {s : ℝ}
    (hs : ContinuousAt (fun u => (τ u, (σ u).val)) s) (ht : regular (τ s))
    (hc : primary c.1 (A (τ s) (σ s)).val ≠ 0)
    (hd : primary d.1 (A (τ s) (σ s)).val ≠ 0) :
    (fun u => parameter d (τ u,(A (τ u) (σ u)).val)) =ᶠ[𝓝 s]
      chartChange c d ∘ (fun u => parameter c (τ u,(A (τ u) (σ u)).val)) := by
  have hv : ContinuousAt (fun u => (A (τ u) (σ u)).val) s := by
    simpa only [Function.comp_def, forwardExt_eq] using
      ((forwardExt_smooth ha ht (σ s)).continuousAt.comp (f := fun u => (τ u, (σ u).val)) hs)
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp hv).eventually_ne hc
  have h₂ := ((primary_smooth d.1).continuous.continuousAt.comp hv).eventually_ne hd
  filter_upwards [hs.fst.eventually (Ioo_mem_nhds ht.1 ht.2), h₁, h₂] with u hu hcu hdu
  have h₃ := parameter_rep (t := τ u) (q := A (τ u) (σ u)) (c := c) hu hcu
  have h₄ := parameter_rep (t := τ u) (q := A (τ u) (σ u)) (c := d) hu hdu
  exact (samePoint_iff_change.mp (h₃.symm.trans h₄)).2.symm

theorem velocities (h : AngularCharts b A) (ha : SmoothForward A)
    (hv : ChosenVelocities b A) : Velocities b A := by
  intro c t q ht ho
  obtain ⟨hr,hs⟩ := hv t q ht
  obtain ⟨he,hn⟩ := h.fixedMap_rep ht (overlap_refl (b.chart t q) (b.point t q))
  rw [fixedMap_eq, chartChange_refl, id_eq] at he
  have hn' := (h.fixedMap_rep ht ho).2
  have hd := (chartChange_differentiable ho).hasFDerivAt
  rw [← he] at hd
  constructor
  · have hc : ContinuousAt (fun u : ℝ => (u,q.val)) t := continuousAt_id.prodMk continuousAt_const
    have hx := parameter_change_along ha (τ := id) (σ := fun _ => q)
      (c := b.chart t q) (d := c) hc ht hn hn'
    simpa only [he, OrbitCoordinates.inChart, OrbitPoint.move] using
      (hd.comp_hasDerivAt t hr).congr_of_eventuallyEq hx
  · have hc : ContinuousAt (fun u : ℝ => (t,(b.φ u q).val)) 0 :=
      continuousAt_const.prodMk
        (continuous_subtype_val.comp (b.continuousFlow.comp
          (continuous_id.prodMk continuous_const))).continuousAt
    have hx := parameter_change_along ha (τ := fun _ => t) (σ := fun u => b.φ u q)
      (c := b.chart t q) (d := c) hc ht (by simp only [b.start]; exact hn) (by simp only [b.start]; exact hn')
    have hd' : HasFDerivAt (chartChange (b.chart t q) c)
        (fderiv ℝ (chartChange (b.chart t q) c) (b.point t q))
        (parameter (b.chart t q) (t,(A t (b.φ 0 q)).val)) := by
      rw [b.start, he]
      exact (chartChange_differentiable ho).hasFDerivAt
    exact (hd'.comp_hasDerivAt 0 hs).congr_of_eventuallyEq hx

theorem regular_of_chosen (h : AngularCharts b A) (ha : SmoothForward A)
    (hi : SmoothInverse A) (hv : ChosenVelocities b A) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts :=
  h.regular_of_velocities ha hi (h.velocities ha hv)

/-! ## The recovered time and label as smooth ambient functions -/

def inverseMap (A : ℝ → Label ≃ Label) (c : Chart) (p : X) : ℝ × X :=
  (time c p, inverseValue A (ambientCoords c p))

theorem inverseMap_eq (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    inverseMap A c p = (time c p, (inverseLabel A c p hw).val) :=
  Prod.ext rfl (inverseValue_eq A c hw)

theorem inverseMap_recover (h : AngularCharts b A) {t : ℝ} {q : Label} {c : Chart} {p : X}
    (ht : regular t) (hp : SamePoint (b.chart t q) (b.point t q) c p) :
    inverseMap A c p = (t,q.val) := by
  have hw := h.nonzero ht hp
  obtain ⟨he,hq⟩ := h.recover ht hw hp
  rw [inverseMap_eq A c hw,hq,he]

theorem inverseMap_smooth (hi : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (inverseMap A c) p :=
  (time_smooth c hw).prodMk (contDiffAt_infty.mpr (inverseValue_smooth hi c hw))

theorem inverseMap_change {c d : Chart} {p q : X} (hp : SamePoint c p d q)
    (A : ℝ → Label ≃ Label) : inverseMap A c p = inverseMap A d q := by
  simp only [inverseMap, ambientCoords, time_eq hp, labelValue_eq hp]

theorem inverseMap_fderiv_change (hi : SmoothInverse A)
    {c d : Chart} {p : X} (hw : w p ≠ 0) (ho : overlap c d p) (v : X) :
    fderiv ℝ (inverseMap A d) (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
      fderiv ℝ (inverseMap A c) p v := by
  have he : inverseMap A d ∘ chartChange c d =ᶠ[𝓝 p] inverseMap A c := by
    filter_upwards [(overlap_isOpen c d).eventually_mem ho] with y hy
    exact (inverseMap_change (overlap.samePoint hy) A).symm
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hf := inverseMap_smooth hi d ((regular_iff ho.samePoint).mp hw)
  rw [fderiv_comp p (hf.differentiableAt (by simp)) (chartChange_differentiable ho)] at hd
  exact congrArg (fun L : X →L[ℝ] ℝ × X => L v) hd

theorem fixedMap_inverse (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    fixedMap A c (inverseMap A c p) = p := by
  rw [inverseMap_eq A c hw, fixedMap_eq, inverseLabel, Equiv.apply_symm_apply]
  exact parameter_ambientCoords c hw

theorem inverseMap_fderiv_injective (h : AngularCharts b A)
    (ha : SmoothForward A) (hi : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.Injective (fderiv ℝ (inverseMap A c) p) := by
  have hx : inverseMap A c p ∈ frameDomain b c := by
    rw [inverseMap_eq A c hw]
    exact ⟨inverseLabel A c p hw,rfl,time_regular c hw,
      (samePoint_iff_change.mp (h.cover c hw).2).1⟩
  have he : fixedMap A c ∘ inverseMap A c =ᶠ[𝓝 p] id :=
    (w_smooth.continuous.continuousAt.eventually_ne hw).mono
      fun _ hy => fixedMap_inverse A c hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((h.fixedMap_smooth ha hx).differentiableAt (by simp))
    ((inverseMap_smooth hi c hw).differentiableAt (by simp)), fderiv_id] at hd
  have hl : Function.LeftInverse (fderiv ℝ (fixedMap A c) (inverseMap A c p))
      (fderiv ℝ (inverseMap A c) p) :=
    fun v => congrArg (fun L : X →L[ℝ] X => L v) hd
  exact hl.injective

end AngularCharts
end Twisted.Hopf

/-!
# Taylor control along a rescaled line

F is the curvature on a normalized line in the metric and plane parameters.
The speed is s on a fixed plane or r+s on a graph. The differentiability
and third derivative bounds below concern F itself.
-/

namespace Twisted.Motion
open Filter Topology

private theorem deriv₂ {F : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 3 F x) :
    ContDiffAt ℝ 2 (deriv F) x :=
  (h.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

private theorem deriv₁ {F : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (deriv F) x :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

theorem scaledThirdOrder {F : ℝ → ℝ} {w a b c C : ℝ} (hw : 0 ≤ w)
    (h0 : F 0 = a) (h1 : deriv F 0 * w = b)
    (h2 : deriv (deriv F) 0 * w^2 = 2*c)
    (hd : ∀ x ∈ Set.Icc 0 w, ContDiffAt ℝ 3 F x)
    (hc : ∀ x ∈ Set.Icc 0 w, |deriv (deriv (deriv F)) x| ≤ C) :
    ThirdOrder (fun t => F (t*w) - a - t*b - t^2*c) (C*w^3) := by
  let R := fun t : ℝ => F (t*w) - a - t*b - t^2*c
  have nearby (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      ∀ᶠ u in 𝓝 t, ContDiffAt ℝ 3 F (u*w) :=
    (show ContinuousAt (fun u : ℝ => u*w) t by fun_prop).tendsto.eventually
      (ht.eventually (by simp))
  have D (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt R (deriv F (t*w)*w - b - 2*t*c) t := by
    have hi := hasDerivAt_id' t
    convert ((((ht.differentiableAt (by norm_num)).hasDerivAt.comp t (hi.mul_const w)).sub_const a).sub
      (hi.mul_const b)).sub ((hi.pow 2).mul_const c) using 1
    simp
  have D' (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt (deriv R) (deriv (deriv F) (t*w)*w^2 - 2*c) t := by
    have hi := hasDerivAt_id' t
    apply HasDerivAt.congr_of_eventuallyEq (f := fun u => deriv F (u*w)*w - b - 2*u*c)
    · have hf := ((deriv₂ ht).differentiableAt (by norm_num)).hasDerivAt
      convert (((hf.comp t (hi.mul_const w)).mul_const w).sub_const b).sub
        ((hi.const_mul 2).mul_const c) using 1
      poly_close
    · filter_upwards [nearby t ht] with u hu
      exact (D u hu).deriv
  have D'' (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt (deriv (deriv R)) (deriv (deriv (deriv F)) (t*w)*w^3) t := by
    have hi := hasDerivAt_id' t
    apply HasDerivAt.congr_of_eventuallyEq (f := fun u => deriv (deriv F) (u*w)*w^2 - 2*c)
    · have hf := ((deriv₁ (deriv₂ ht)).differentiableAt le_rfl).hasDerivAt
      convert ((hf.comp t (hi.mul_const w)).mul_const (w^2)).sub_const (2*c) using 1
      poly_close
    · filter_upwards [nearby t ht] with u hu
      exact (D' u hu).deriv
  have sub (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : t*w ∈ Set.Icc 0 w :=
    ⟨mul_nonneg ht.1 hw, mul_le_of_le_one_left hw ht.2⟩
  have hz : ContDiffAt ℝ 3 F (0*w) := hd _ (sub 0 ⟨le_rfl,zero_le_one⟩)
  change ThirdOrder R _
  refine ⟨by simp [R,h0], ?_, ?_, fun t ht => (D t (hd _ (sub t ht))).differentiableAt,
    fun t ht => (D' t (hd _ (sub t ht))).differentiableAt,
    fun t ht => (D'' t (hd _ (sub t ht))).differentiableAt, ?_⟩
  · rw [(D 0 hz).deriv]
    simp [h1]
  · rw [(D' 0 hz).deriv]
    simp [h2]
  · intro t ht
    rw [(D'' t (hd _ (sub t ht))).deriv, abs_mul, abs_of_nonneg (pow_nonneg hw 3)]
    exact mul_le_mul_of_nonneg_right (hc _ (sub t ht)) (pow_nonneg hw _)

theorem far_of_line {K : ℝ → ℝ} {ρ δ C : ℝ} (h0 : δ ≤ K 0)
    (hd : ∀ x ∈ Set.Ico 0 ρ, DifferentiableAt ℝ K x)
    (hc : ∀ x ∈ Set.Ico 0 ρ, |deriv K x| ≤ C) :
    Far K ρ δ C := by
  refine ⟨h0,?_⟩
  intro s hs hsρ t ht
  have h : t*s ∈ Set.Ico 0 ρ := ⟨mul_nonneg ht.1 hs.le,
    (mul_le_of_le_one_left hs.le ht.2).trans_lt hsρ⟩
  have hh : HasDerivAt (fun u => K (u*s)) (deriv K (t*s)*s) t := by
    simpa only [one_mul] using (hd (t*s) h).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const s)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (hc (t*s) h) hs.le

/-!
# Uniform Taylor estimates for a cover by compact families of lines

The parameter spaces of fixed frames and normalized graph directions may
be different. The frame indices need no topology. Only the compact parameter
sets carry the joint continuity requirements. A representative may even
change from one point on a line to another if it agrees on a neighborhood.
-/

/-- Joint continuity is required only on the indicated compact product.
The real line derivatives at both endpoints are two-sided derivatives. -/
structure CompactLines (P : Type*) [TopologicalSpace P] (R : ℝ) where
  domain : Set P
  compact : IsCompact domain
  line : P → ℝ → ℝ
  smooth : ∀ p ∈ domain, ∀ x ∈ Set.Icc 0 R, ContDiffAt ℝ 3 (line p) x
  first : ContinuousOn (fun z : P × ℝ => deriv (line z.1) z.2)
    (domain ×ˢ Set.Icc 0 R)
  third : ContinuousOn (fun z : P × ℝ => deriv (deriv (deriv (line z.1))) z.2)
    (domain ×ˢ Set.Icc 0 R)

variable {P Y I : Type*} [TopologicalSpace P] [TopologicalSpace Y] {R : ℝ}

namespace CompactLines

def Represents (A : CompactLines P R) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 R, ∃ p ∈ A.domain, u =ᶠ[𝓝 x] A.line p

theorem represents_of_eq {A : CompactLines P R} {u : ℝ → ℝ} {p : P}
    (hp : p ∈ A.domain) (he : u = A.line p) : A.Represents u :=
  fun _ _ => ⟨p, hp, Filter.Eventually.of_forall (congrFun he)⟩

/-- This accommodates an arbitrary indexing type with no compactness
or measurability imposed on its map into the parameter space. -/
def Bounds (A : CompactLines P R) (C : ℝ) : Prop :=
  ∀ {u : ℝ → ℝ}, A.Represents u → ∀ x ∈ Set.Icc 0 R,
    ContDiffAt ℝ 3 u x ∧ |deriv u x| ≤ C ∧ |deriv (deriv (deriv u)) x| ≤ C

theorem uniform (A : CompactLines P R) : ∃ C : ℝ, 0 < C ∧ A.Bounds C := by
  have hK := A.compact.prod (isCompact_Icc (a:=(0:ℝ)) (b:=R))
  obtain ⟨b,hb⟩ := hK.bddAbove_image A.first.abs
  obtain ⟨c,hc⟩ := hK.bddAbove_image A.third.abs
  refine ⟨max 1 (max b c), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu x hx
  obtain ⟨p,hp,he⟩ := hu x hx
  refine ⟨(A.smooth p hp x hx).congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he.deriv_eq]
    exact le_trans (hb ⟨(p,x),⟨hp,hx⟩,rfl⟩)
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [he.deriv.deriv.deriv_eq]
    exact le_trans (hc ⟨(p,x),⟨hp,hx⟩,rfl⟩)
      ((le_max_right _ _).trans (le_max_right _ _))

theorem Bounds.far {A : CompactLines P R} {C δ ρ : ℝ} {u : ℝ → ℝ}
    (h : A.Bounds C) (hu : A.Represents u) (hr : ρ ≤ R) (h₀ : δ ≤ u 0) :
    Far u ρ δ C := by
  have sub : Set.Ico 0 ρ ⊆ Set.Icc 0 R := fun _ hx => ⟨hx.1,hx.2.le.trans hr⟩
  exact far_of_line h₀
    (fun x hx => (h hu x (sub hx)).1.differentiableAt (by norm_num))
    (fun x hx => (h hu x (sub hx)).2.1)

end CompactLines

/-- If the two near-flat alternatives hold in a neighborhood of every
nonpositive parameter, compactness gives a positive margin for all
remaining indices. The tag map can choose one of several charts. -/
theorem compactMargin {D : Set P} {value : P → ℝ} (hD : IsCompact D)
    (hc : ContinuousOn value D) (tag : I → P) (ht : ∀ i, tag i ∈ D)
    (good : I → Prop)
    (hnear : ∀ p ∈ D, value p ≤ 0 →
      ∀ᶠ y in 𝓝 p, ∀ i, tag i = y → good i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ value (tag i) ∨ good i := by
  let U := {p : P | ∀ᶠ y in 𝓝 p, ∀ i, tag i = y → good i}
  have ho : IsOpen U := isOpen_setOf_eventually_nhds
  have hk := hD.inter_right ho.isClosed_compl
  have pos (p : P) (hp : p ∈ D ∩ Uᶜ) : 0 < value p :=
    lt_of_not_ge fun h => hp.2 (hnear p hp.1 h)
  have inside (i : I) (hi : tag i ∈ U) : good i := by
    change ∀ᶠ y in 𝓝 (tag i), ∀ j, tag j = y → good j at hi
    exact hi.self_of_nhds i rfl
  by_cases hn : (D ∩ Uᶜ).Nonempty
  · obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn hn (hc.mono Set.inter_subset_left)
    refine ⟨value p,pos p hp,?_⟩
    intro i
    by_cases hi : tag i ∈ U
    · exact Or.inr (inside i hi)
    · exact Or.inl (hm (show tag i ∈ D ∩ Uᶜ from ⟨ht i,hi⟩))
  · refine ⟨1,zero_lt_one,fun i => Or.inr (inside i ?_)⟩
    exact by_contra fun hi => hn ⟨tag i,ht i,hi⟩

/-- Sectional curvature in the atlas, with the inverse computed from
the proposed quadratic metric family. -/
def familySectional (d : Data) (k : Atlas.Tensor) (s : ℝ) : Atlas.Frame → ℝ :=
  Atlas.sec (Atlas.family d.g d.h₁ k s) (Atlas.inverseField (Atlas.family d.g d.h₁ k s))

namespace CompactLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timeDeriv (F : E × ℝ → ℝ) (z : E × ℝ) :=
  deriv (fun x => F (z.1,x)) z.2

private theorem timeDeriv_smooth {m n : ℕ} {F : E × ℝ → ℝ} {z : E × ℝ}
    (hf : ContDiffAt ℝ n F z) (hmn : m+1 ≤ n) :
    ContDiffAt ℝ m (timeDeriv F) z := by
  have hh : ContDiffAt ℝ m (fun t => fderiv ℝ F t (0,1)) z :=
    (hf.fderiv_right (by exact_mod_cast hmn)).clm_apply contDiffAt_const
  apply hh.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with t ht
  have hn : 1 ≤ n := by omega
  have hd := (ht.differentiableAt (by exact_mod_cast hn)).hasFDerivAt
  exact (hd.comp_hasDerivAt t.2
    ((hasDerivAt_const t.2 t.1).prodMk (hasDerivAt_id' t.2))).deriv

/-- Joint C³ regularity at each point of the compact product suffices.
The chain rule identifies time derivatives with Fréchet derivatives on
the constant vector (0,1), yielding the two continuity fields. -/
def ofJoint {D : Set E} (hD : IsCompact D) (F : E × ℝ → ℝ)
    (hf : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 F z) : CompactLines E R where
  domain := D
  compact := hD
  line := fun p x => F (p,x)
  smooth := by
    intro p hp x hx
    have hp' : ContDiffAt ℝ 3 (fun t : ℝ => (p,t)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hf (p,x) ⟨hp,hx⟩).comp x hp'
  first := by
    intro z hz
    exact (timeDeriv_smooth (m:=2) (n:=3) (hf z hz) le_rfl).continuousAt.continuousWithinAt
  third := by
    intro z hz
    have h₁ := timeDeriv_smooth (m:=2) (n:=3) (hf z hz) le_rfl
    have h₂ := timeDeriv_smooth (m:=1) h₁ le_rfl
    exact (timeDeriv_smooth (m:=0) h₂ le_rfl).continuousAt.continuousWithinAt

end CompactLines

end Twisted.Motion

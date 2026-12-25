import Twisted.CoreJet

/-! Computation of the full coordinate two-jet of the actual correction.
The smooth factor multiplying the normal quadratic form has value one
after the arctangent is divided by its argument. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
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
  ring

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
  ring

theorem fiberScale_pos (c : Chart) (p : X) : 0 < fiberScale c p := by
  have hz := Complex.normSq_nonneg (z p)
  unfold fiberScale
  split <;> positivity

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
    prefactor c p = fiberScale c p := by
  simp [prefactor, fiberSquare, hw, atanFactor_zero]

private theorem chartDepth_squared (c : Chart) (p : X) :
    (chartDepth c p)^2 = fiberNorm p * prefactor c p := by
  rw [chartDepth, atanSquare_eq (fiberSquare_nonneg c p), prefactor]
  have he : Complex.normSq (w p) = fiberNorm p := Complex.normSq_apply _
  unfold fiberSquare fiberScale
  rw [he]
  split <;> ring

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
    ring
  have hj (i j : I4) := product_jet hp (hu i j) (hv i j) (he i j)
  refine ⟨fun i j => (hj i j 0 0).1, fun i j a => (hj i j a 0).2.1, ?_⟩
  intro i j a d
  refine (hj i j a d).2.2.trans ?_
  dsimp only [V, U, ddg, dg, normalForm]
  rw [prefactor_at_core c hp]
  ring

end Twisted.Atlas
end

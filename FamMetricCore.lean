import FamMetricBackground
/-! At either core the metric, connection and curvature are unchanged by
flattening. This calculation uses ordinary coordinate derivatives in the
actual four charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

variable {ε a : ℝ}

private theorem σ₂_phase (q : E) (a b x y : ℝ) :
    σ₂ (a • q + b • End8.generatorI q) (x • q + y • End8.generatorI q) = 0 := by
  simp [σ₂,End8.generatorI]
  ring

private theorem σ₂_path {s t : ℝ → E} {u v : E} (hs : HasDerivAt s u 0)
    (ht : HasDerivAt t v 0) : HasDerivAt (fun x => σ₂ (s x) (t x))
      (σ₂ u (t 0) + σ₂ (s 0) v) 0 := by
  have hf := hasDerivAt_pi.mp hs
  have hg := hasDerivAt_pi.mp ht
  convert (((((hf 2).neg.fun_mul (hg 0)).sub ((hf 3).fun_mul (hg 1))).add
    ((hf 0).fun_mul (hg 2))).add ((hf 1).fun_mul (hg 3))) using 1
  simp [σ₂]
  ring

theorem oneForm_zero (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    oneForm c u p = 0 := by simp [oneForm,B_zero c hw,σ₂]

theorem oneForm_pd (c : Chart) {p : E} (hw : w p = 0) (u : E) (i : I4) :
    partialD i (oneForm c u) p = 0 := by
  let γ : ℝ → E := fun t => p + t • Atlas.e i
  have hg : HasDerivAt γ (Atlas.e i) 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const (Atlas.e i)).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have h := B_smooth c
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ (B c) p u) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))
  have hu := ((h.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hv := ((hd.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hU := (((oneForm_smooth c u).differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have he := hU.unique (σ₂_path hu hv)
  simp only [h0,B_zero c hw,B_deriv_zero c hw] at he
  rw [partialD,he]
  have hz (v : E) : σ₂ 0 v = 0 := by simp [σ₂]
  rw [hz,add_zero]
  have hs (z' : ℂ) : sectionValue c (pack (z p) z') = sectionValue c p := by
    unfold sectionValue sectionLabel
    change labelValue _ (End8.Core.base (pack (z p) z')) = labelValue _ (End8.Core.base p)
    simp [End8.Core.base,pack_z]
  rw [B,B,hs,hs]
  exact σ₂_phase _ _ _ _ _

private theorem pd_diff {f : E → ℝ} (h : ContDiff ℝ ∞ f) (i : I4) :
    Differentiable ℝ (partialD i f) :=
  ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const _)

private theorem pd_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : E) :
    partialD i (fun y => f y * g y) p =
      f p * partialD i g p + g p * partialD i f p := by
  unfold partialD
  rw [fderiv_fun_mul (hf p) (hg p)]
  rfl

private theorem pd_add {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : E) :
    partialD i (fun y => f y + g y) p = partialD i f p + partialD i g p := by
  unfold partialD
  rw [fderiv_fun_add (hf p) (hg p)]
  rfl

private theorem jet_product {p : E} {f g u v : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu₀ : u p = 0) (hv₀ : v p = 0) (hv₁ : ∀ i, partialD i v p = 0)
    (he : f =ᶠ[𝓝 p] fun x => g x + u x * v x) (i j : I4) :
    f p = g p ∧ partialD i f p = partialD i g p ∧
      partialD j (partialD i f) p = partialD j (partialD i g) p := by
  have du := hu.differentiable (by simp)
  have dv := hv.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have hf : partialD i f =ᶠ[𝓝 p] fun x =>
      partialD i g x + (u x * partialD i v x + v x * partialD i u x) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
    change fderiv ℝ f x (Atlas.e i) = _
    rw [hx]
    exact (pd_add dg (du.fun_mul dv) i x).trans (by rw [pd_mul du dv])
  refine ⟨he.eq_of_nhds.trans (by simp [hu₀]), hf.eq_of_nhds.trans (by simp [hu₀,hv₀]), ?_⟩
  let l := du.fun_mul (pd_diff hv i)
  let r := dv.fun_mul (pd_diff hu i)
  change fderiv ℝ (partialD i f) p (Atlas.e j) = _
  rw [hf.fderiv_eq]
  refine (pd_add (pd_diff hg i) (l.fun_add r) j p).trans ?_
  rw [pd_add l r,pd_mul du (pd_diff hv i),pd_mul dv (pd_diff hu i),hu₀,hv₀,hv₁,hv₁]
  ring


theorem core_jet_add (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    {g : Atlas.Tensor} (hg : Atlas.Variation g) (c : Chart) {p : E} (hw : w p = 0) :
    (g + addition ε a) c p = g c p ∧ dg (g + addition ε a) c p = dg g c p ∧
    ddg (g + addition ε a) c p = ddg g c p := by
  let factor : E → ℝ := fun y => (1 - FamCollar.χ ε a (chartDepth c y)) / denom (fiberSquare c y)
  have hy := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun p => denom (fiberSquare c p)) := by unfold denom; fun_prop
  have hf : ContDiff ℝ ∞ factor :=
    (contDiff_const.sub (χ_depth_smooth hε ha c)).div hd
      (fun y => (denom_pos (fiberSquare_nonneg c y)).ne')
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  have hh (i j k l : I4) :
      (g + addition ε a) c p i j = g c p i j ∧
      dg (g + addition ε a) c p i j k = dg g c p i j k ∧
      ddg (g + addition ε a) c p i j k l = ddg g c p i j k l := by
    apply jet_product (g := fun x => g c x i j) (f := fun x => (g + addition ε a) c x i j)
      (u := fun x => factor x * oneForm c (Pi.single i 1) x)
      (v := oneForm c (Pi.single j 1)) (contDiff_infty.mpr (hg.smooth c i j))
      (hf.mul (oneForm_smooth c _)) (oneForm_smooth c _) (by simp [oneForm_zero c hw])
      (oneForm_zero c hw _) (oneForm_pd c hw _) _ k l
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (a := chartDepth c p) (b := 1) (by rw [chartDepth_zero c hw]; norm_num))]
      with x h
    simp only [Pi.add_apply,addCartesian_eq hε ha ha' c h i j]
    rfl
  exact ⟨funext fun i => funext fun j => (hh i j 0 0).1,
    funext fun i => funext fun j => funext fun k => (hh i j k 0).2.1,
    funext fun i => funext fun j => funext fun k => funext fun l => (hh i j k l).2.2⟩

theorem core_sec_add (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    {g : Atlas.Tensor} (hg : Atlas.Variation g) (f : Atlas.Frame) (hw : w f.point = 0) :
    Atlas.sec (g + addition ε a) (inverseField (g + addition ε a)) f =
      Atlas.sec g (inverseField g) f := by
  obtain ⟨he,h₁,h₂⟩ := core_jet_add hε ha ha' hg f.chart hw
  have hi : inverseField (g + addition ε a) f.chart f.point = inverseField g f.chart f.point := by
    unfold inverseField matrixAt
    rw [he]
  have hk : Atlas.curvature (g + addition ε a) (inverseField (g + addition ε a)) f.chart f.point =
      Atlas.curvature g (inverseField g) f.chart f.point := by
    funext i j k l
    simp only [Atlas.curvature,contract,christoffel,h₂,h₁,hi]
  simp only [Atlas.sec,numerator,hk,gram,eval,he]

theorem core_sec (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (f : Atlas.Frame) (hw : w f.point = 0) :
    Atlas.sec (flattened ε a) (inverseField (flattened ε a)) f =
      Atlas.sec extended (inverseField extended) f :=
  core_sec_add hε ha ha' variation f hw

theorem core_sec_family (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    {h k : Atlas.Tensor} (hh : Atlas.Variation h) (hk : Atlas.Variation k) (s : ℝ)
    (f : Atlas.Frame) (hw : w f.point = 0) :
    Atlas.sec (Atlas.family (flattened ε a) h k s)
        (inverseField (Atlas.family (flattened ε a) h k s)) f =
      Atlas.sec (Atlas.family extended h k s) (inverseField (Atlas.family extended h k s)) f := by
  have he : Atlas.family (flattened ε a) h k s =
      Atlas.family extended h k s + addition ε a := by
    funext c p i j
    simp only [Atlas.family,flattened,Pi.add_apply]
    ring
  rw [he]
  exact core_sec_add hε ha ha' (variation.family_tensor hh hk s) f hw

end Twisted.RoundAtlas
end




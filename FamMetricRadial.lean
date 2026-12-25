import GeoConclusion
import StepCore
/-! Smooth unnormalized spinor in each of the four charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

def B (c : Chart) (p : E) : E :=
  (fiber c p).re • sectionValue c p + (fiber c p).im • End8.generatorI (sectionValue c p)

theorem B_smooth (c : Chart) : ContDiff ℝ ∞ (B c) := by
  have hg : ContDiff ℝ ∞ End8.generatorI := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [End8.generatorI] <;> fun_prop
  exact ((Complex.reCLM.contDiff.comp (fiber_smooth c)).smul (section_smooth c)).add
    ((Complex.imCLM.contDiff.comp (fiber_smooth c)).smul (hg.comp (section_smooth c)))

theorem B_zero (c : Chart) {p : E} (hw : w p = 0) : B c p = 0 := by
  simp [B, fiber, hw]

def r (c : Chart) (p : E) := Real.sqrt (fiberSquare c p)

theorem B_eq (c : Chart) (p : E) : B c p = r c p • labelValue c p := by
  by_cases hw : w p = 0
  · simp [B_zero c hw,r,fiberSquare,hw]
  rw [B,← fiber_eq c hw,label_split]
  simp [r,smul_add,mul_smul,Complex.mul_re,Complex.mul_im]

theorem r_sq (c : Chart) (p : E) : r c p ^ 2 = fiberSquare c p :=
  Real.sq_sqrt (fiberSquare_nonneg c p)

theorem B_norm (c : Chart) (p : E) : σ₀ (B c p) (B c p) = fiberSquare c p := by
  by_cases hw : w p = 0
  · simp [B_zero c hw,σ₀,fiberSquare,hw]
  rw [B_eq]
  calc
    _ = r c p ^ 2 * σ₀ (labelValue c p) (labelValue c p) := by simp [σ₀]; ring
    _ = _ := by rw [r_sq,show σ₀ (labelValue c p) (labelValue c p) = 1 from
      σ₀_unit (label c p hw),mul_one]

private theorem section_same (c : Chart) (p : E) (a : ℂ) :
    sectionValue c (pack (z p) a) = sectionValue c p := by
  unfold sectionValue sectionLabel
  change labelValue _ (End8.Core.base (pack (z p) a)) = labelValue _ (End8.Core.base p)
  simp [End8.Core.base,pack_z]

private theorem D_same (c : Chart) (p : E) (a : ℂ) :
    End8.Core.D c (pack (z p) a) = End8.Core.D c p := by simp [End8.Core.D,End8.Core.base,pack_z]

private theorem B_scale (c : Chart) (p : E) (a : ℂ) (t : ℝ) (h : w p = t*a) :
    B c p = t • B c (pack (z p) a) := by
  have hf : fiber c p = t * fiber c (pack (z p) a) := by
    simp only [fiber,h,D_same,pack_w,map_mul,Complex.conj_ofReal]
    split <;> ring
  rw [B,hf,B,section_same]
  simp [smul_add,mul_smul,Complex.mul_re,Complex.mul_im]

theorem B_deriv_zero (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    fderiv ℝ (B c) p u = B c (pack (z p) (w u)) := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hB := ((B_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  let f : ℝ → E := fun t => pack (z (γ t)) (w u)
  have hdf : DifferentiableAt ℝ f 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [f,γ,pack,z]
  have hC := ((B_smooth c).differentiable (by simp) (f 0)).comp 0 hdf
  have hh := hB.unique (((hasDerivAt_id' (0:ℝ)).fun_smul hC.hasDerivAt).congr_of_eventuallyEq (by
    apply Eventually.of_forall
    intro t
    apply B_scale c (γ t) (w u) t
    have h2 : p 2 = 0 := congrArg Complex.re hw
    have h3 : p 3 = 0 := congrArg Complex.im hw
    apply Complex.ext <;> simp [γ,w,h2,h3]))
  simpa [f,h0] using hh

theorem r_diff (c : Chart) {p : E} (hw : w p ≠ 0) : DifferentiableAt ℝ (r c) p := by
  have hh : 0 < fiberSquare c p := by
    have h := Complex.normSq_pos.mpr hw
    have h' := Complex.normSq_nonneg (z p)
    unfold fiberSquare
    split <;> positivity
  exact ((fiberSquare_smooth c).differentiable (by simp) p).sqrt hh.ne'

theorem radial_derivatives (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let V := fderiv ℝ (ambientCoords c) p u
    let dr := fderiv ℝ (r c) p u
    fderiv ℝ (B c) p u = r c p • V.2 + dr • labelValue c p ∧
    V.1 ^ 2 = (2 * (1 / (1 + r c p ^ 2) * dr)) ^ 2 := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs : HasDerivAt (fun s => labelValue c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have ht : HasDerivAt (fun s => time c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have hr := (r_diff c hn).hasFDerivAt.comp_hasDerivAt 0 hg
  have hB := ((B_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hθ : HasDerivAt (fun t => chartDepth c (γ t))
      (2 * (1 / (1 + r c (γ 0) ^ 2) * fderiv ℝ (r c) (γ 0) u)) 0 :=
    hr.arctan.const_mul 2
  have hh : (fun t => chartDepth c (γ t)) =ᶠ[𝓝 0] (fun t =>
      if c.2 then Real.pi - time c (γ t) else time c (γ t)) := by
    filter_upwards [hg.continuousAt.eventually
      (w_smooth.continuous.continuousAt.eventually_ne hn)] with t h
    exact chartDepth_eq c h
  constructor
  · have he := hB.unique ((hr.fun_smul hs).congr_of_eventuallyEq
      (Eventually.of_forall fun t => B_eq c (γ t)))
    simpa only [Function.comp_apply,h0] using he
  · have hd := hθ.congr_of_eventuallyEq hh.symm
    rw [h0] at ht hd
    by_cases hb : c.2 = true
    · simp only [if_pos hb] at hd
      rw [hd.unique (ht.const_sub Real.pi),neg_sq]
    · simp only [if_neg hb] at hd
      rw [hd.unique ht]

end Twisted.RoundAtlas
end

import Twisted.Standard
import Twisted.Manifold
import Twisted.Gram

/-!
# From compatible coefficients to a smooth Riemannian metric

The preferred chart at a point gives a concrete representation of its tangent
space in Mathlib. The change of representation in the tangent bundle is the
derivative of a chart change, so the two generator identities suffice for
smoothness of the corresponding section of the bundle of bilinear forms.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
open Set Topology Filter Bundle
open scoped ContDiff Manifold
attribute [local instance] surface_smooth

def coordinateForm (g : Tensor) (c : Chart) (p : X) : X →L[ℝ] X →L[ℝ] ℝ :=
  ∑ i : I4, ∑ j : I4, g c p i j •
    ((ContinuousLinearMap.proj i : X →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj j : X →L[ℝ] ℝ))

theorem coordinateForm_eval (g : Tensor) (c : Chart) (p u v : X) :
    coordinateForm g c p u v = eval g c p u v := by
  simp [coordinateForm, eval, ContinuousLinearMap.sum_apply, mul_assoc]

theorem IsMetric.coordinateForm_smooth {g h : Tensor} (hg : IsMetric g h) (c : Chart) :
    ContDiff ℝ ∞ (coordinateForm g c) := by
  unfold coordinateForm
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_infty.mpr (hg.smooth c i j)).smul contDiff_const

/-- Positivity gives a lower bound on the unit sphere of the model norm.
The resulting boundedness is required by Mathlib for the topology on each fiber. -/
private theorem bounded_inner_unit (B : X →L[ℝ] X →L[ℝ] ℝ)
    (h : ∀ x, x ≠ 0 → 0 < B x x) :
    Bornology.IsVonNBounded ℝ {x : X | B x x < 1} := by
  have hn : (Metric.sphere (0 : X) 1).Nonempty := by
    exact ⟨1, by simp⟩
  have hc : Continuous (fun x : X => B x x) := B.continuous.clm_apply continuous_id
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hn hc.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hp := h u hu0
  rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall (0 : X)]
  refine ⟨Real.sqrt (1 / B u u), ?_⟩
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
  by_cases h0 : v = 0
  · subst v
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hn' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hvs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hn'
  have hm : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hvs
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hm
  rw [le_div_iff₀ hp]
  calc
    _ ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = B v v := by field_simp
    _ ≤ 1 := le_of_lt hv

abbrev Tang := TangentSpace (M := Surface) 𝓘(ℝ,X)

def chosenInner (g : Tensor) (x : Surface) : Tang x →L[ℝ] Tang x →L[ℝ] ℝ :=
  coordinateForm g x.out.1 x.out.2

theorem chart_symmL (a x : Surface) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt X Tang a).symmL ℝ x =
      (fderiv ℝ (chartChange a.out.1 x.out.1) (patch a.out.1 x) : X →L[ℝ] X) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (patch x.out.1 ∘ (patch a.out.1).symm)
    (range (id : X → X)) (patch a.out.1 x) = _
  rw [range_id, fderivWithin_univ, patch_symm]
  have he : param a.out.1 (patch a.out.1 x) = x := by
    rw [← patch_symm]
    exact (patch a.out.1).left_inv hx
  have ho : overlap a.out.1 x.out.1 (patch a.out.1 x) :=
    (patch_overlap _ _ _).mp (by rw [he]; exact mem_chart_source X x)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(overlap_isOpen _ _).mem_nhds ho] with p hp
  exact patch_change hp

theorem Compatible.chart_inner {g : Tensor} (hg : Compatible g)
    (a x : Surface) (hx : x ∈ (chartAt X a).source) (v w : X) :
    chosenInner g x ((trivializationAt X Tang a).symmL ℝ x v)
        ((trivializationAt X Tang a).symmL ℝ x w) =
      coordinateForm g a.out.1 (patch a.out.1 x) v w := by
  have he : param a.out.1 (patch a.out.1 x) = x := by
    rw [← patch_symm]
    exact (patch a.out.1).left_inv hx
  have hp : param x.out.1 x.out.2 = x := x.out_eq
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (param_eq.mp (he.trans hp.symm))
  unfold chosenInner
  erw [chart_symmL a x hx, coordinateForm_eval, coordinateForm_eval, hg.on_overlap ho, hc]
  rfl

abbrev Forms := fun x : Surface => Tang x →L[ℝ] Tang x →L[ℝ] ℝ
abbrev ModelForms := X →L[ℝ] X →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
theorem Compatible.chart_section {g : Tensor} (hg : Compatible g)
    (a x : Surface) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt ModelForms Forms a (TotalSpace.mk' ModelForms (E := Forms) x
      (chosenInner g x))).2 = coordinateForm g a.out.1 (patch a.out.1 x) := by
  have hb : x ∈ (trivializationAt X Tang a).baseSet := hx
  ext v w
  change ContinuousLinearMap.inCoordinates X Tang (X →L[ℝ] ℝ)
    (fun x => Tang x →L[ℝ] Bundle.Trivial Surface ℝ x) a x a x (chosenInner g x) v w = _
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simpa using hg.chart_inner a x hx v w

set_option maxHeartbeats 800000 in
theorem IsMetric.chosenInner_smooth {g h : Tensor} (hg : IsMetric g h) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ, ModelForms)) ∞
      (fun x => TotalSpace.mk' ModelForms (E := Forms) x (chosenInner g x)) := by
  intro a
  rw [contMDiffAt_section]
  have hchart : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch a.out.1) a :=
    contMDiffAt_extChartAt
  have hlocal := (hg.coordinateForm_smooth a.out.1).contMDiff.contMDiffAt.comp a hchart
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt X a).open_source.mem_nhds (mem_chart_source X a)] with x hx
  exact hg.transition.chart_section a x hx

/-- A metric in coordinates yields an actual Mathlib smooth Riemannian metric
on the tangent bundle of the quotient. -/
def IsMetric.smoothMetric {g h : Tensor} (hg : IsMetric g h) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X Tang where
  inner := chosenInner g
  symm x v w := by
    unfold chosenInner
    erw [coordinateForm_eval, coordinateForm_eval, hg.eval_symm]
  pos x v hv := by
    unfold chosenInner
    erw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  isVonNBounded x := by
    apply bounded_inner_unit (coordinateForm g x.out.1 x.out.2)
    intro v hv
    rw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  contMDiff := hg.chosenInner_smooth

theorem param_contMDiff (c : Chart) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (param c) := by
  intro p
  rw [← patch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)
  · change p ∈ ((param_embedding c).toOpenPartialHomeomorph (param c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem param_derivative (c : Chart) (p : X) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p =
      (fderiv ℝ (chartChange c (param c p).out.1) p : X →L[ℝ] X) := by
  have hd : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p :=
    (param_contMDiff c p).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd]
  change fderivWithin ℝ (patch (param c p).out.1 ∘ param c)
    (range (id : X → X)) p = _
  rw [range_id, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have h : overlap c (param c p).out.1 p :=
    (patch_overlap _ _ _).mp (mem_chart_source X (param c p))
  filter_upwards [(overlap_isOpen _ _).mem_nhds h] with q hq
  exact patch_change hq

/-- Pullback of the intrinsic metric by every chart parameterization gives
exactly the original tensor evaluated on arbitrary real tangent vectors. -/
theorem IsMetric.smoothMetric_pullback {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) :
    hg.smoothMetric.inner (param c p)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p u)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p v) = eval g c p u v := by
  have hp : param (param c p).out.1 (param c p).out.2 = param c p := (param c p).out_eq
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (param_eq.mp hp.symm)
  unfold IsMetric.smoothMetric chosenInner
  dsimp only
  erw [param_derivative, coordinateForm_eval, hg.transition.on_overlap ho, hc]
  rfl

theorem metric_of_standard_coefficients {g : Tensor}
    (hs : ∀ c i j, ContDiff ℝ ∞ (fun p : X => g c p i j))
    (hc : Compatible g) (hp : ∀ c p, (matrixAt g c p).PosDef) :
    IsMetric g (inverseField g) := by
  refine ⟨fun c i j => contDiff_infty.mp (hs c i j), ?_, ?_, hc, ?_⟩
  · intro c p i j
    have he := (hp c p).isHermitian.apply j i
    rw [star_trivial] at he
    exact he
  · intro c p u hu
    have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
        eval g c p u u := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      unfold eval
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      change u i * (g c p i j * u j) = g c p i j * u i * u j
      ring
    rw [← he]
    exact (hp c p).2 u hu
  · intro c p i j
    have hi := Matrix.mul_nonsing_inv (matrixAt g c p)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hp c p).isUnit)
    have hij := congrArg (fun A : Matrix I4 I4 ℝ => A i j) hi
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    exact hij

abbrev SmoothMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X Tang

/-- Read the tensor back by differentiating the parameterizations, without a
choice of representative of a tangent vector. -/
def metricCoeffs (G : SmoothMetric) : Tensor :=
  fun c p i j => G.inner (param c p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p (e i))
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p (e j))

theorem IsMetric.coeffs_eq {g h : Tensor} (hg : IsMetric g h) :
    metricCoeffs hg.smoothMetric = g := by
  funext c p i j
  rw [metricCoeffs, hg.smoothMetric_pullback]
  simp [eval, e, mul_ite]

/-- The target gives an intrinsic smooth metric. The positivity conclusion
still uses the coordinate curvature formula, now on the coefficients
recovered from that very metric. -/
theorem StandardTarget.intrinsic (ht : StandardTarget) :
    ∃ G : SmoothMetric, ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u,v] →
      0 < areaSquared (metricCoeffs G) c p u v ∧
      0 < sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c p u v := by
  obtain ⟨g,hs,hc,hp,hpos⟩ := ht
  have hg := metric_of_standard_coefficients hs hc hp
  refine ⟨hg.smoothMetric, ?_⟩
  rw [hg.coeffs_eq]
  exact hpos

end Twisted.Atlas
end

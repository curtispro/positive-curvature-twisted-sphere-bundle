import IncidenceBlowDown
import Twisted.Intrinsic

/-!
# A smooth metric on the projective incidence submanifold
Use the actual Mathlib tangent bundle for the projective ratio charts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.Metric
open Twisted.Atlas Set Topology Filter Bundle
open scoped ContDiff Manifold
attribute [local instance] blowUp_smooth

def pref (x : BlowUp) : Chart := (affine_cover x).choose

def pos (x : BlowUp) : X := projectivePatch (pref x) x

theorem present (x : BlowUp) : affine (pref x) (pos x) = x := by
  unfold pos
  rw [← projectivePatch_symm]
  exact (projectivePatch (pref x)).left_inv (mem_chart_source X x)

theorem incoming {c : Chart} {p : X} {x : BlowUp} (he : affine c p = x) :
    overlap c (pref x) p := by
  apply domain_overlap
  rw [he, ← projectivePatch_source]
  exact mem_chart_source X x

theorem outgoing {c : Chart} {p : X} {x : BlowUp} (he : affine c p = x) :
    chartChange c (pref x) p = pos x := by
  rw [← projectivePatch_change (incoming he),he]
  rfl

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

abbrev PTang := TangentSpace (M := BlowUp) 𝓘(ℝ,X)

def PchosenInner (g : Tensor) (x : BlowUp) : PTang x →L[ℝ] PTang x →L[ℝ] ℝ :=
  coordinateForm g (pref x) (pos x)

theorem chart_symmL (a x : BlowUp) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt X PTang a).symmL ℝ x =
      (fderiv ℝ (chartChange (pref a) (pref x)) (projectivePatch (pref a) x) : X →L[ℝ] X) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (projectivePatch (pref x) ∘ (projectivePatch (pref a)).symm)
    (range (id : X → X)) (projectivePatch (pref a) x) = _
  rw [range_id, fderivWithin_univ, projectivePatch_symm]
  have he : affine (pref a) (projectivePatch (pref a) x) = x := by
    rw [← projectivePatch_symm]
    exact (projectivePatch (pref a)).left_inv hx
  have ho := incoming he
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(overlap_isOpen _ _).mem_nhds ho] with p hp
  exact projectivePatch_change hp

theorem chart_inner {g : Tensor} (hg : Compatible g)
    (a x : BlowUp) (hx : x ∈ (chartAt X a).source) (v w : X) :
    PchosenInner g x ((trivializationAt X PTang a).symmL ℝ x v)
        ((trivializationAt X PTang a).symmL ℝ x w) =
      coordinateForm g (pref a) (projectivePatch (pref a) x) v w := by
  have he : affine (pref a) (projectivePatch (pref a) x) = x := by
    rw [← projectivePatch_symm]
    exact (projectivePatch (pref a)).left_inv hx
  unfold PchosenInner
  erw [chart_symmL a x hx, coordinateForm_eval, coordinateForm_eval,
    hg.on_overlap (incoming he), outgoing he]
  rfl

abbrev PForms := fun x : BlowUp => PTang x →L[ℝ] PTang x →L[ℝ] ℝ
abbrev PModelForms := X →L[ℝ] X →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
theorem chart_section {g : Tensor} (hg : Compatible g)
    (a x : BlowUp) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt PModelForms PForms a (TotalSpace.mk' PModelForms (E := PForms) x
      (PchosenInner g x))).2 = coordinateForm g (pref a) (projectivePatch (pref a) x) := by
  have hb : x ∈ (trivializationAt X PTang a).baseSet := hx
  ext v w
  change ContinuousLinearMap.inCoordinates X PTang (X →L[ℝ] ℝ)
    (fun x => PTang x →L[ℝ] Bundle.Trivial BlowUp ℝ x) a x a x (PchosenInner g x) v w = _
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simpa using chart_inner hg a x hx v w

set_option maxHeartbeats 800000 in
theorem chosenInner_smooth {g h : Tensor} (hg : IsMetric g h) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ, PModelForms)) ∞
      (fun x => TotalSpace.mk' PModelForms (E := PForms) x (PchosenInner g x)) := by
  intro a
  rw [contMDiffAt_section]
  have hchart : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (projectivePatch (pref a)) a :=
    contMDiffAt_extChartAt
  have hlocal := (hg.coordinateForm_smooth (pref a)).contMDiff.contMDiffAt.comp a hchart
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt X a).open_source.mem_nhds (mem_chart_source X a)] with x hx
  exact chart_section hg.transition a x hx

/-- A metric in coordinates yields an actual Mathlib smooth Riemannian metric
on the tangent bundle of the quotient. -/
def smoothMetric {g h : Tensor} (hg : IsMetric g h) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X PTang where
  inner := PchosenInner g
  symm x v w := by
    unfold PchosenInner
    erw [coordinateForm_eval, coordinateForm_eval, hg.eval_symm]
  pos x v hv := by
    unfold PchosenInner
    erw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  isVonNBounded x := by
    apply bounded_inner_unit (coordinateForm g (pref x) (pos x))
    intro v hv
    rw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  contMDiff := chosenInner_smooth hg

theorem affine_derivative (c : Chart) (p : X) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p =
      (fderiv ℝ (chartChange c (pref (affine c p))) p : X →L[ℝ] X) := by
  have hd : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p :=
    (affine_smooth c p).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd]
  change fderivWithin ℝ (projectivePatch (pref (affine c p)) ∘ affine c)
    (range (id : X → X)) p = _
  rw [range_id, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have h := incoming (c:=c) (p:=p) (x:=affine c p) rfl
  filter_upwards [(overlap_isOpen _ _).mem_nhds h] with q hq
  exact projectivePatch_change hq

/-- Pullback of the intrinsic metric by every chart parameterization gives
exactly the original tensor evaluated on arbitrary real tangent vectors. -/
theorem smoothMetric_pullback {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) :
    (smoothMetric hg).inner (affine c p)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p u)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p v) = eval g c p u v := by
  have he : affine c p = affine c p := rfl
  unfold smoothMetric PchosenInner
  dsimp only
  erw [affine_derivative, coordinateForm_eval, hg.transition.on_overlap (incoming he),
    outgoing he]
  rfl

abbrev PSmoothMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X PTang

/-- Read the tensor back by differentiating the parameterizations, without a
choice of representative of a tangent vector. -/
def PmetricCoeffs (G : PSmoothMetric) : Tensor :=
  fun c p i j => G.inner (affine c p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p (e i))
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p (e j))

theorem coeffs_eq {g h : Tensor} (hg : IsMetric g h) :
    PmetricCoeffs (smoothMetric hg) = g := by
  funext c p i j
  rw [PmetricCoeffs, smoothMetric_pullback hg]
  simp [eval, e, mul_ite]

end Twisted.Incidence.Metric
end

import SumMetric
import SumRadialJacobian
import SumInversionOrientation
import BlowUpPositive

/-!
# Positive sectional curvature on the radial connected sum
The metric and its coefficient field below are defined on the sum. The chart
maps come from the explicit diffeomorphism. The tangent curvature is computed
from the new metric, by the Levi-Civita commutator in those charts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth

open Bundle
attribute [local instance] sum_smooth surface_smooth
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 3000000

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


theorem pull_pos (G : SmoothMetric) (x : ConnectedSum) (v : STang x) (hv : v ≠ 0) :
    0 < pullInner G x v v :=
  G.pos _ _ ((differential x).map_ne_zero_iff.mpr hv)

def pullMetric (G : SmoothMetric) : SumMetric where
  inner := pullInner G
  symm x v w := G.symm _ (differential x v) (differential x w)
  pos := pull_pos G
  isVonNBounded x := bounded_inner_unit (pullInner G x) (pull_pos G x)
  contMDiff := pullInner_smooth G

def fromChart (c : Chart) : X → ConnectedSum := twistedDiffeomorph.symm ∘ param c

theorem fromChart_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (fromChart c) :=
  twistedDiffeomorph.symm.contMDiff.comp (param_contMDiff c)

def sumCoeffs (G : SumMetric) : Tensor := fun c p i j =>
  G.inner (fromChart c p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (fromChart c) p (e i))
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (fromChart c) p (e j))

def readback (G : SmoothMetric) (f : X → Surface) (p : X) (u v : X) : ℝ :=
  G.inner (f p) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) f p u) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) f p v)

theorem sumCoeffs_pull (G : SmoothMetric) : sumCoeffs (pullMetric G) = metricCoeffs G := by
  funext c p i j
  have he : (⇑twistedDiffeomorph) ∘ fromChart c = param c := by
    funext q
    simp [fromChart]
  change _ = readback G (param c) p (e i) (e j)
  rw [← he,readback,mfderiv_comp p (twistedDiffeomorph.contMDiff.mdifferentiable (by simp) _)
    ((fromChart_smooth c).mdifferentiable (by simp) p)]
  rfl

def sumRiemann (G : SumMetric) (x : ConnectedSum) (u v w : STang x) : STang x :=
  let y := twistedDiffeomorph x
  let L := (differential x).trans (tangentCoordinates (x:=y) (c:=y.out.1) (mem_chart_source X y))
  let g := sumCoeffs G
  L.symm (LC.commutator (gammaVec g (inverseField g) y.out.1) (patch y.out.1 y) (L u) (L v) (L w))

theorem sumRiemann_pull (G : SmoothMetric) (x : ConnectedSum) (u v w : STang x) :
    differential x (sumRiemann (pullMetric G) x u v w) =
    tangentRiemann G (twistedDiffeomorph x) (differential x u) (differential x v) (differential x w) := by
  dsimp only [sumRiemann]
  rw [sumCoeffs_pull]
  exact (differential x).apply_symm_apply _

theorem positiveSectionalCurvature :
    ∃ (G : SumMetric) (m : ℝ), 0 < m ∧
      IsMetric (sumCoeffs G) (inverseField (sumCoeffs G)) ∧
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (sumCoeffs G) c A) ∧
      ∀ (x : ConnectedSum) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (sumRiemann G x u v v) ∧
        m ≤ G.inner x u (sumRiemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) := by
  obtain ⟨G,m,hm,hg,h⟩ := Twisted.positiveSectionalCurvature_riemann
  refine ⟨pullMetric G,m,hm,?_,?_,?_⟩
  · rw [sumCoeffs_pull]; exact hg
  · rw [sumCoeffs_pull]
    exact fun c => ⟨_, LC.canonical hg c, fun _ ha => LC.unique hg ha⟩
  intro x u v hi
  have he : (differential x).toLinearEquiv.toLinearMap ∘ ![u,v] =
      ![differential x u,differential x v] := by
    funext i
    fin_cases i <;> rfl
  have hd : LinearIndependent ℝ ![differential x u,differential x v] := by
    rw [← he]
    exact hi.map' _ (LinearMap.ker_eq_bot.mpr (differential x).injective)
  have hid (a b : STang x) : (pullMetric G).inner x a b =
      G.inner (twistedDiffeomorph x) (differential x a) (differential x b) := rfl
  simp only [hid, sumRiemann_pull]
  exact h (twistedDiffeomorph x) _ _ hd

end Twisted.Incidence.SumModel
end

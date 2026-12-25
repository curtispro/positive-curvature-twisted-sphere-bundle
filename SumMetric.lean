import SumAtlas
import TangentConnection

/-! The pullback of a smooth metric along the explicit diffeomorphism
is a smooth metric on the connected sum's own tangent bundle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth

open Bundle
attribute [local instance] sum_smooth surface_smooth

abbrev STang := TangentSpace (M:=ConnectedSum) 𝓘(ℝ,X)
abbrev SForms := fun x : ConnectedSum => STang x →L[ℝ] STang x →L[ℝ] ℝ
abbrev SumMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X STang

def differential (x : ConnectedSum) : STang x ≃L[ℝ] Tang (twistedDiffeomorph x) :=
  twistedDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x

def pullInner (G : SmoothMetric) (x : ConnectedSum) : SForms x :=
  let B : ModelForms := G.inner (twistedDiffeomorph x)
  let D : X →L[ℝ] X := (differential x).toContinuousLinearMap
  let R : ModelForms := B.bilinearComp D D
  R

theorem pullInner_apply (G : SmoothMetric) (x : ConnectedSum) (u v : STang x) :
    pullInner G x u v = G.inner (twistedDiffeomorph x) (differential x u) (differential x v) := rfl

theorem pullInner_chart (G : SmoothMetric) (a x : ConnectedSum)
    (hx : x ∈ (trivializationAt X STang a).baseSet)
    (hy : twistedDiffeomorph x ∈ (trivializationAt X Tang (twistedDiffeomorph a)).baseSet) :
    let D := inTangentCoordinates 𝓘(ℝ,X) 𝓘(ℝ,X) id twistedDiffeomorph
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) twistedDiffeomorph) a x
    (trivializationAt ModelForms SForms a (TotalSpace.mk' ModelForms (E:=SForms) x
      (pullInner G x))).2 =
    (trivializationAt ModelForms Forms (twistedDiffeomorph a)
      (TotalSpace.mk' ModelForms (E:=Forms) (twistedDiffeomorph x)
        (G.inner (twistedDiffeomorph x)))).2.bilinearComp D D := by
  dsimp only
  ext u v
  rw [ContinuousLinearMap.bilinearComp_apply]
  change ContinuousLinearMap.inCoordinates X STang (X →L[ℝ] ℝ)
    (fun y => STang y →L[ℝ] Bundle.Trivial ConnectedSum ℝ y) a x a x (pullInner G x) u v =
    ContinuousLinearMap.inCoordinates X Tang (X →L[ℝ] ℝ)
    (fun y => Tang y →L[ℝ] Bundle.Trivial Surface ℝ y) (twistedDiffeomorph a) (twistedDiffeomorph x)
    (twistedDiffeomorph a) (twistedDiffeomorph x) (G.inner (twistedDiffeomorph x)) _ _
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _), inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  have hi (w : Tang (twistedDiffeomorph x)) :
      (trivializationAt X Tang (twistedDiffeomorph a)).symm (twistedDiffeomorph x)
      ((trivializationAt X Tang (twistedDiffeomorph a)).continuousLinearMapAt ℝ (twistedDiffeomorph x) w) = w :=
    Trivialization.symmL_continuousLinearMapAt (R:=ℝ) _ hy w
  simp only [inTangentCoordinates,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,hi]
  rfl

theorem swap_smooth {A : ConnectedSum → ModelForms} {a : ConnectedSum}
    (h : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ModelForms) ∞ A a) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ModelForms) ∞ (fun x => (A x).flip) a :=
  (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp a h

theorem pullInner_smooth (G : SmoothMetric) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ModelForms)) ∞
      (fun x => TotalSpace.mk' ModelForms (E:=SForms) x (pullInner G x)) := by
  intro a
  rw [contMDiffAt_section]
  have h := G.contMDiff (twistedDiffeomorph a)
  rw [contMDiffAt_section] at h
  have hf := twistedDiffeomorph.contMDiff a
  have hd := hf.mfderiv_const (m:=∞) (by simp)
  have ht := swap_smooth ((swap_smooth ((h.comp a hf).clm_comp hd)).clm_comp hd)
  apply ht.congr_of_eventuallyEq
  filter_upwards [(trivializationAt X STang a).open_baseSet.mem_nhds (mem_baseSet_trivializationAt X STang a),
    hf.continuousAt.preimage_mem_nhds ((trivializationAt X Tang (twistedDiffeomorph a)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt X Tang (twistedDiffeomorph a)))] with x hx hy
  exact pullInner_chart G a x hx hy

end Twisted.Incidence.SumModel
end

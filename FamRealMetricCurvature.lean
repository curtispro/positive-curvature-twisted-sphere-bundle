import FamRealMetricRaised

/-! Equality of the Koszul curvature packet and the atlas curvature
    in the pushed, noncommuting spin frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff

variable {g h : Atlas.Tensor}

theorem second_swap (hg : IsMetric g h) (c : Chart) (x a b i j : X) :
    secondD g c x a b i j = secondD g c x a b j i :=
  congrArg (fun f : X →L[ℝ] X →L[ℝ] ℝ => f a b)
    (((contDiff_infty.mp (hg.coordinateForm_smooth c) 2).contDiffAt (x:=x)).isSymmSndFDerivAt
      (by norm_num) j i)

theorem dChrist_diff (hg : IsMetric g h) (c : Chart) (x i j k l : X) :
    dChrist g c x j l k i - dChrist g c x i l k j = curvLin g c x i j k l := by
  simp only [dChrist,curvLin,second_swap hg]
  ring

theorem gamma_metric (hg : IsMetric g h) (c : Chart) (x i a b : X) :
    mixedGamma g c x i a b + mixedGamma g c x i b a = firstD g c x a b i := by
  simp only [mixedGamma,firstD_swap hg]
  ring

namespace Link
variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label} {m : Form}
    (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
    (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
include L ht hx

include hd in
theorem lower_bracket (i j k l : Idx) :
    (∑ r, structureCoeff i j r * Geo.Koszul.lower ht q m (raised ht q m r l) k) =
      mixedGamma g c (F z) (d i (d j F) z) (d l F z) (d k F z) -
      mixedGamma g c (F z) (d j (d i F) z) (d l F z) (d k F z) +
      (coordinateForm g c (F z) (d i (d j (d l F)) z) (d k F z) -
        coordinateForm g c (F z) (d j (d i (d l F)) z) (d k F z)) := by
  have hf := smooth L.forward ht hx
  have hu (a b : X) : mixedGamma g c (F z) a (d l F z) (d k F z) -
      mixedGamma g c (F z) b (d l F z) (d k F z) =
      mixedGamma g c (F z) (a-b) (d l F z) (d k F z) := by
    simp only [mixedGamma,firstD,map_sub,ContinuousLinearMap.sub_apply]
    ring
  rw [hu,bracket hf]
  have hm (a b : X) : coordinateForm g c (F z) a (d k F z) -
      coordinateForm g c (F z) b (d k F z) = coordinateForm g c (F z) (a-b) (d k F z) := by
    rw [map_sub];rfl
  rw [hm,bracket (d_smooth hf l)]
  simp only [lower_raised ht q hd,L.lower ht hx,lowerField,mixedGamma,firstD,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

include hs hd in
theorem curvature (i j k l : Idx) :
    Geo.Koszul.curvature ht q m i j k l =
      curvLin g c (F z) (d i F z) (d j F z) (d k F z) (d l F z) +
      curvQuad g (inverseField g) c (F z) (d i F z) (d j F z) (d k F z) (d l F z) := by
  rw [← firstCurvature_eq ht q hd,firstCurvature,L.derivative ht hx,L.derivative ht hx,
    L.lower_bracket ht hx hd,L.pair_eq ht hx hs hd,L.pair_eq ht hx hs hd,
    curvQuad,← dChrist_diff L.metric]
  have h₁ := gamma_metric L.metric c (F z) (d i F z) (d j (d l F) z) (d k F z)
  have h₂ := gamma_metric L.metric c (F z) (d j F z) (d i (d l F) z) (d k F z)
  have h₃ := gammaPair_flip L.metric c (F z) (d j F z) (d l F z) (d i F z) (d k F z)
  linear_combination h₂ - h₁ - h₃

end Link
end Twisted.PacketChart
end

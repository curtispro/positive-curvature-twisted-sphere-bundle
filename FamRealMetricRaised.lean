import FamRealMetricLink

/-! Identification of each contraction of first-kind symbols via the
    actual inverse metric. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff

def assemble (F : Domain → X) (z : Domain) (v : PointVec) :=
  ∑ i, v i • d i F z

def cov (g : Atlas.Tensor) (c : Chart) (F : Domain → X) (i j : Idx) (z : Domain) :=
  gammaVec g (inverseField g) c (F z) (d i F z) (d j F z) + d i (d j F) z

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}
  {g : Atlas.Tensor} {m : Form}

namespace Link
variable (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
variable (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
include L ht hx

theorem lower_eq (v : PointVec) (k : Idx) :
    Geo.Koszul.lower ht q m v k = coordinateForm g c (F z) (d k F z) (assemble F z v) := by
  simp only [Geo.Koszul.lower,atMat,Matrix.mulVec,dotProduct,Matrix.of_apply,assemble,
    map_sum,map_smul,smul_eq_mul,L.eq _ ht _ hx,mul_comm]

theorem metricPair_eq (u v : PointVec) :
    metricPair ht q m u v = coordinateForm g c (F z) (assemble F z u) (assemble F z v) := by
  rw [form_symm L.metric]
  conv_rhs => lhs; rw [assemble]
  simp only [metricPair,dotProduct, L.lower_eq ht hx,map_sum,map_smul,smul_eq_mul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,mul_comm]

include hs hd in
theorem raised_eq (i j : Idx) :
    assemble F z (raised ht q m i j) = cov g c F i j z := by
  apply L.metric.eq_of_pairings c (F z)
  intro u
  obtain ⟨v,rfl⟩ := hs u
  conv_lhs => lhs; rw [assemble]
  conv_rhs => lhs; rw [assemble]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← L.lower_eq ht hx,lower_raised ht q hd,L.lower ht hx,cov,map_add,
    gammaVec_pair L.metric,lowerField,form_symm L.metric _ _ (d k F z)]

include hs hd in
theorem pair_eq (i j k l : Idx) :
    metricPair ht q m (raised ht q m i j) (raised ht q m k l) =
      gammaPair g (inverseField g) c (F z) (d i F z) (d j F z) (d k F z) (d l F z) +
      mixedGamma g c (F z) (d i F z) (d j F z) (d k (d l F) z) +
      mixedGamma g c (F z) (d k F z) (d l F z) (d i (d j F) z) +
      coordinateForm g c (F z) (d i (d j F) z) (d k (d l F) z) := by
  rw [L.metricPair_eq ht hx,L.raised_eq ht hx hs hd,L.raised_eq ht hx hs hd]
  simp only [cov,map_add,ContinuousLinearMap.add_apply,gammaVec_pair L.metric,
    form_symm L.metric c (F z),gammaPair]
  have hflip := gammaPair_flip L.metric c (F z) (d i F z) (d j F z) (d k F z) (d l F z)
  unfold gammaPair at hflip
  rw [hflip]
  ring

end Link
end Twisted.PacketChart
end

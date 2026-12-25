import FamPassDefiniteAtlas

/-! The component map is a basis change in the actual chart, including
the two regular collars. Its inverse gives the four graph columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def axisMap (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) : PointVec →ₗ[ℝ] Atlas.X where
  toFun := axisSum e n t q
  map_add' x y := by simp only [axisSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [axisSum,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

include ht in
theorem axis_bijective : Function.Bijective (axisMap e n t q) := by
  have hi : Function.Injective (axisMap e n t q) := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hne
    apply axisSum_nonzero e n ht q hne
    change axisMap e n t q (x-y) = 0
    rw [map_sub,h,sub_self]
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

include ht in
theorem coLinear_chart (ε r : ℕ → ℝ) (x : PointVec) :
    coLinear (chosenAxes Y ε r t (n,q)) x =
      Metric10.regBasis ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n)
        (e.A n) ((e.chart n).chart t q) ((e.chart n).point t q) (axisSum e n t q x) := by
  have hc := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hh : Hopf.AngularCharts.inverseMap (e.A n) ((e.chart n).chart t q)
      ((e.chart n).point t q) = (t,q.val) := hc.inverseMap_recover (q:=q) ht (.refl _ _)
  let L := Metric10.coform ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) (t,q.val)
  simp only [Metric10.regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,hh]
  change coLinear (fun i => L (frameVelocity q i)) x =
    L (Glide.pull (e.A n) t q (axisSum e n t q x))
  rw [coLinear_sum,pull_axisSum e n ht q]

include e ht he hr in
theorem chosen_bijective (ho : 0 < Metric10.orient
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)) :
    Function.Bijective (coLinear (chosenAxes Y ε r t (n,q))) := by
  have hi : Function.Injective (coLinear (chosenAxes Y ε r t (n,q))) := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hne
    have hp := (e.background_metric n (he n) (hr n)).definite ((e.chart n).chart t q)
      ((e.chart n).point t q) _ (axisSum_nonzero e n ht q hne)
    rw [← packet_atlas e he hr n ht q,packet_metric Y he hr n ht q ho,map_sub,h,sub_self] at hp
    simp [PureTrace.dot] at hp
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

end Twisted.Pass
end

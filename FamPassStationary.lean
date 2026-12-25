import FamCodaKernel
import FamRealMetricFixed

/-! The flat entry of the actual first-variation array vanishes: the chosen
kernel solves the linearized leaf equation, and the background leaf is flat.
The right signed permutation preserves this entry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Filter Topology
open scoped ContDiff

theorem stationary_raw {g h : Atlas.Tensor} {c : Chart} {x u v : X}
    (hu : areaSquared g c x u v ≠ 0)
    (h₀ : frameSection g h 0 c (x,u,v) 0 = 0)
    (h₁ : HasDerivAt (frameSection g h 0 c (x,u,v)) 0 0) :
    deriv (fun s => raw (Atlas.family g h 0 s) c x u v) 0 = 0 := by
  let J := fun s => areaSquared (Atlas.family g h 0 s) c x u v
  let K := frameSection g h 0 c (x,u,v)
  have hJ : ContDiffAt ℝ 1 J 0 := by
    simp only [J,areaSquared,eval_family]
    fun_prop
  have hj : J 0 ≠ 0 := by simpa only [J, Atlas.family_at_zero] using hu
  have he : (fun s => raw (Atlas.family g h 0 s) c x u v) =ᶠ[𝓝 0] fun s => K s * J s := by
    filter_upwards [hJ.continuousAt.eventually_ne hj] with s hs
    exact (div_mul_cancel₀ _ hs).symm
  have hd := h₁.fun_mul (hJ.differentiableAt le_rfl).hasDerivAt
  rw [he.deriv_eq,hd.deriv,h₀,zero_mul,zero_mul,add_zero]

end Twisted.PacketChart

namespace Twisted.Actual
open Atlas PacketChart Schedule Spin Weighted Pass Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "T₀" => (Cylinder.T (e.chart n) t q)
local notation "X₀" => (Cylinder.X (e.chart n) t q)
local notation "p₀" => (probe e he hr n (t,q.val))

theorem vertical_form (H : Weighted.Six → Weighted.Six → ℝ) :
    Weighted.form H (wedge ![1,0,0,0] ![0,0,0,1]) = H 5 5 := by
  simp [Weighted.form,Weighted.Six,Fin.sum_univ_succ,wedge,PureTrace.normalMinor,
    PureTrace.baseMinor]

include ht he hr in
theorem raw_stationary :
    deriv (fun s => PacketChart.raw (Atlas.family g₀ g₁ 0 s) c₀ x₀ T₀ X₀) 0 = 0 := by
  have ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hg := e.background_metric n (he n) (hr n)
  have H := LeafChart.leaves ha hf hi G (ε n) (r n) ht q hg
  have hu : areaSquared g₀ c₀ x₀ T₀ X₀ = 1 := by
    change areaSquared (Metric10.metric G (e.A n) (ε n) (r n))
      (Cylinder.chart (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.point (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.T (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.X (Glide.cylinder ha (Glide.amplitude n) hf hi) t q) = _
    rw [areaSquared,Metric10.T_dual ha G hf hi _ _ ht,Metric10.X_dual ha G hf hi _ _ ht,
      Metric10.T_dual ha G hf hi _ _ ht,Glide.readT ha _ hf hi ht,Glide.readX ha _ hf hi ht]
    simp [Glide.alpha_field ha]
  apply stationary_raw (hu.trans_ne one_ne_zero)
  · have hz := H.2.1
    simp only [frameSection,Atlas.family_at_zero] at hz ⊢
    exact hz
  · exact (H.2.2 g₁ (e.variation n)).congr_deriv (e.kernel n t q ht)

include ht ho in
theorem stationary : (p₀).H 5 5 = 0 := by
  obtain ⟨a,b,h₁,h₂,hg⟩ := actual_packet e he hr n ht q (SamePoint.refl _ _) T₀ X₀
  obtain ⟨hu,hv⟩ := basis_axes e n ht q ε r
  rw [hu] at h₁
  rw [hv] at h₂
  have h := first_six e he hr n ht q ho a b
  rw [h₁,h₂,vertical_form,hg.deriv_eq,raw_stationary e he hr n ht q] at h
  exact h.symm

include ht ho in
theorem stationary_side (i : Bool) : (Probe.side i p₀).H 5 5 = 0 := by
  have h := stationary e he hr n ht q ho
  cases i
  · exact h
  · simpa [Probe.side,Probe.right,Probe.idx,Probe.sign] using h

theorem stationary_eventual :
    ∀ᶠ j in atTop, ∀ s, regular s → ∀ y : Label, ∀ i : Bool,
      (Probe.side i (probe e he hr j (s,y.val))).H 5 5 = 0 := by
  filter_upwards [oriented_eventual Y] with j hj s hs y i
  exact stationary_side e he hr j hs y (hj _ _) i

end Twisted.Actual
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Actual
open Schedule Spin Weighted Pass Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q)
local notation "p₀" => (probe e he hr n (t,q.val))

include ht ho in
theorem rows_of_estimates (s : Bool) {C x w : ℝ}
    (h₁ : ∀ i j, |(Probe.side s p₀).H i j| ≤ C)
    (h₂ : ∀ i j : Weighted.Six, 2 ≤ i.val → 2 ≤ j.val → |(Probe.side s p₀).H i j| ≤ C*x)
    (h₃ : ∀ i j : Weighted.Six, 4 ≤ i.val → 4 ≤ j.val → |(Probe.side s p₀).H i j| ≤ C*x^3*w) :
    Rows C x w (Probe.side s p₀).H :=
  ⟨h₁,h₂,h₃,stationary_side e he hr n ht q ho s⟩

include ho in
theorem point_read :
    ReadMatrix p₀ (read ht q (metricField Y he hr n)) (read ht q (firstField e n))
      (coLinear (chosenAxes Y ε r t (n,q))) :=
  reading e he hr n ht q ho (kills e he hr n ht q ho) (stationary e he hr n ht q ho)

theorem read_eventual :
    ∀ᶠ j in atTop, ∀ s, ∀ hs : regular s, ∀ y : Label,
      ReadMatrix (probe e he hr j (s,y.val)) (read hs y (metricField Y he hr j))
        (read hs y (firstField e j)) (coLinear (chosenAxes Y ε r s (j,y))) := by
  filter_upwards [oriented_eventual Y] with j hj s hs y
  exact point_read e he hr j hs y (hj _ _)

end Twisted.Actual

namespace Twisted.Schedule.Spin.Adaptive.Active
open Pass Actual Filter Topology Weighted
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)

theorem reads_probe : e.ReadsChosen he hr (probe e he hr) := by
  intro t ht q
  have hh : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  filter_upwards [hh.eventually (read_eventual e he hr)] with z hz
  exact hz t ht z.2

end Twisted.Schedule.Spin.Adaptive.Active
end

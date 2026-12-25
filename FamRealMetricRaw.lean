import FamRealMetricPencil
import FamActualTest

/-! Exact background and first-variation coframe identities of the
    chosen adjusted probe in every representative chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo.Koszul Pass Filter Topology Schedule Spin Weighted
open scoped ContDiff
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "D" => (fderiv ℝ (chartChange (Cylinder.chart (e.chart n) t q) c)
    (Cylinder.point (e.chart n) t q))
local notation "L₀" => (coLinear (chosenAxes Y ε r t (n,q)))
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))

include hp ht in
theorem coframe_vector (ε r : ℕ → ℝ) (v : X) :
    ∃ a : PointVec, D (axisSum e n t q a) = v ∧
      coLinear (chosenAxes Y ε r t (n,q)) a = e.basis n (ε n) (r n) c x v := by
  obtain ⟨ho,rfl⟩ := samePoint_iff_change.mp hp
  obtain ⟨a,ha⟩ := (chartChange_derivative_bijective ho).2 v
  obtain ⟨b,hb⟩ := (axis_bijective e n ht q).2 a
  subst a v
  refine ⟨b,rfl,?_⟩
  have h := Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w ((e.chart n).point t q) ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  have hw' := (regular_iff ho.samePoint).mp hw
  rw [coLinear_chart e n ht q,Adaptive.Active.basis,Metric10.axes,if_neg hw',
    Metric10.regBasis_change _ (e.diffeo n).2 _ _ hw ho]
  rfl

include hp ht he hr in
theorem actual_metric (ho : OrientedAt Y n t q) (v w : X) :
    PureTrace.dot (C v) (C w) = eval g₀ c x v w := by
  obtain ⟨a,rfl,ha⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨b,rfl,hb⟩ := coframe_vector e n ht q hp ε r w
  rw [← ha,← hb,← packet_metric Y he hr n ht q ho,packet_atlas e he hr n ht q]
  obtain ⟨h,rfl⟩ := samePoint_iff_change.mp hp
  exact (e.background_metric n (he n) (hr n)).transition.on_overlap h _ _

include hp in
theorem actual_packet (v w : X) : ∃ a b : PointVec, L₀ a = C v ∧ L₀ b = C w ∧
    (fun s : ℝ => wedgeSquare a b (curv (m₀ + s • m₁))) =ᶠ[𝓝 0]
      (fun s => raw (Atlas.family g₀ g₁ 0 s) c x v w) := by
  obtain ⟨a,rfl,ha⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨b,rfl,hb⟩ := coframe_vector e n ht q hp ε r w
  exact ⟨a,b,ha,hb,pencil_square e he hr n ht q hp a b⟩

include hp ht in
theorem actual_back (ho : OrientedAt Y n t q)
    (hK : Actual.Kills (Actual.six e he hr n (t,q.val) 0))
    (v w : X) (h : (x,v,w) ∈ unitFrames g₀ c) :
    let a := Weighted.transverse (wedge (C v) (C w))
    frameSection g₀ g₁ 0 c (x,v,w) 0 = (Actual.probe e he hr n (t,q.val)).B a a := by
  obtain ⟨a,b,ha,hb,hg⟩ := actual_packet e he hr n ht q hp v w
  have h₁ := hg.eq_of_nhds
  rw [Actual.raw_matrix e he hr n ht q ho a b 0,ha,hb,Actual.adjusted_wedge hK,
    Atlas.family_at_zero] at h₁
  have hm : areaSquared g₀ c x v w = 1 := gram_unitFrame _ _ _ h
  simp only [frameSection,Atlas.family_at_zero,sectionalAt,hm,div_one]
  exact h₁.symm

include hp ht in
theorem actual_first (ho : OrientedAt Y n t q) (v w : X)
    (h : (x,v,w) ∈ unitFrames g₀ c) :
    deriv (N g₀ g₁ (Atlas.unitFrame g₀ c (x,v,w) h)) 0 =
      form (Actual.probe e he hr n (t,q.val)).H (wedge (C v) (C w)) := by
  obtain ⟨a,b,ha,hb,hg⟩ := actual_packet e he hr n ht q hp v w
  rw [← ha,← hb,← Actual.first_six e he hr n ht q ho]
  exact hg.deriv_eq.symm

end Twisted.PacketChart
end

import FamRealMetricWedge
import FamPassDefiniteFrame

/-! The full affine pencil of actual tensors realizes the computed
    curvature packet in every regular chart for all sufficiently small s. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology Schedule Spin
open scoped ContDiff

def raw (g : Atlas.Tensor) (c : Chart) (x u v : X) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Atlas.curvature g (inverseField g) c x i j k l * u i * v j * u k * v l

theorem raw_eq {g : Atlas.Tensor} (hg : IsMetric g (inverseField g)) (c : Chart) (x u v : X) :
    R4 g (inverseField g) c x u v u v = raw g c x u v := by
  rw [R4,curvLin_sum hg,curvQuad_sum hg]
  simp only [raw,← Finset.sum_add_distrib, ← add_mul, Atlas.curvature, add_sub_assoc]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
local notation "Cyl" => (e.chart n)
local notation "φ" => (fixedMap (e.A n) c)
local notation "m₀" => (metricField Y he hr n)
local notation "m₁" => (firstField e n)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "D" => (fderiv ℝ (chartChange (Cylinder.chart (e.chart n) t q) c) (Cylinder.point (e.chart n) t q))

include hp ht in
theorem patch_at : Patch (e.A n) c t q :=
  ((Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1
    (e.diffeo n).2).fixedMap_rep (q:=q) ht (samePoint_iff_change.mp hp).1).2

include hp ht in
theorem fixed_point : φ (t,q.val) = x :=
  ((Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1
    (e.diffeo n).2).fixedMap_rep (q:=q) ht (samePoint_iff_change.mp hp).1).1.trans
      (samePoint_iff_change.mp hp).2

include hp ht in
theorem assemble_eq (v : PointVec) : assemble φ (t,q.val) v = D (axisSum e n t q v) := by
  simp only [assemble,axisSum,map_sum,map_smul,transition (e.diffeo n).1 ht
    (patch_at e n ht q hp)]
  rfl

include hp ht in
theorem assemble_span : Function.Surjective (assemble φ (t,q.val)) := by
  intro v
  obtain ⟨w,rfl⟩ := (chartChange_derivative_bijective (samePoint_iff_change.mp hp).1).2 v
  obtain ⟨u,hu⟩ := (axis_bijective e n ht q).2 w
  exact ⟨u,(assemble_eq e n ht q hp u).trans (congrArg (fun y => D y) hu)⟩

theorem pencil_read (s : ℝ) :
    InFrame Cyl (axisVector e n) (Atlas.family g₀ g₁ 0 s) (pencil m₀ m₁ s) := by
  intro t ht q i j
  have hz (c : Chart) (p u v : X) : eval 0 c p u v = 0 := by simp [eval]
  rw [Atlas.eval_family,background_read e he hr n t ht q,first_read e n t ht q,hz,
    pencil,map_add,map_mul,scalar_at,mul_zero,add_zero]

theorem link_near (c : Chart) : ∀ᶠ s in 𝓝 (0:ℝ),
    Link (e.A n) c (Atlas.family g₀ g₁ 0 s) (pencil m₀ m₁ s) := by
  filter_upwards [Atlas.Leaf.nearby (e.background_metric n (he n) (hr n))
    (e.variation n)] with s hs
  exact link (e.diffeo n).1 hs (pencil_read e he hr n s)

theorem det_near : ∀ᶠ s in 𝓝 (0:ℝ), (atMat ht q (pencil m₀ m₁ s)).det ≠ 0 := by
  have h : Continuous (fun s => (atMat ht q (pencil m₀ m₁ s)).det) := by
    simp only [Matrix.det_apply',atMat,Matrix.of_apply,pencil,map_add,map_mul,scalar_at]
    fun_prop
  apply h.continuousAt.eventually_ne
  have heq : pencil m₀ m₁ 0 = m₀ := by funext i j; simp [pencil]
  rw [heq]
  exact packet_invertible e he hr n ht q

include hp in
theorem pencil_square (v w : PointVec) :
    (fun s : ℝ => wedgeSquare v w (curv (read ht q m₀ + s • read ht q m₁))) =ᶠ[𝓝 0]
      (fun s => raw (Atlas.family g₀ g₁ 0 s) c x (D (axisSum e n t q v))
        (D (axisSum e n t q w))) := by
  filter_upwards [link_near e he hr n c,det_near e he hr n ht q] with s hl hd
  rw [← read_pencil,hl.square ht (patch_at e n ht q hp) (assemble_span e n ht q hp) hd,
    fixed_point e n ht q hp,assemble_eq e n ht q hp,assemble_eq e n ht q hp,raw_eq hl.metric]

end Twisted.PacketChart
end

import FamPassStationary
import FamLeafUnique

/-! A global bound for each fixed index. This uses compactness of the
orthonormal two-frames in the bounded representatives of the charts.
The resulting constant may depend on the index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

namespace Twisted.Actual
open Atlas PacketChart LeafChart Schedule Spin Weighted Pass Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)

theorem fixed_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ t, regular t → ∀ q : Label, OrientedAt Y n t q →
      |(probe e he hr n (t,q.val)).fixed| ≤ R := by
  have hg := e.background_metric n (he n) (hr n)
  have hh := e.variation n
  obtain ⟨R,hR⟩ := uniform_quadratic hg hh zero_variation
  refine ⟨max R 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro t ht q ho
  obtain ⟨c,z,hp,hz⟩ := bounded_representative ((e.chart n).chart t q) ((e.chart n).point t q)
  let D := fderiv ℝ (chartChange ((e.chart n).chart t q) c) ((e.chart n).point t q)
  let x : Triple := (z,D ((e.chart n).T t q),D ((e.chart n).X t q))
  have hx : x ∈ unitFrames g₀ c :=
    LeafChart.pushed_unit (sq_pos_of_pos Y.hu) (e.diffeo n).1 (e.diffeo n).2
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n) (q:=q) ht hg hp hz
  have hplane : InPlane (e.chart n) c x t q := by
    refine ⟨hp,1,0,0,1,by norm_num,?_,?_⟩ <;> funext i <;> simp [x,D,Atlas.frameMix]
  rw [actual_fixed e he hr n ht q ho,← hplane.quadratic hg hh]
  exact (hR c x hx).trans (le_max_left _ _)

theorem fixed_bound_eventual :
    ∀ᶠ j in atTop, ∃ R : ℝ, 0 < R ∧ ∀ t, regular t → ∀ q : Label,
      |(probe e he hr j (t,q.val)).fixed| ≤ R := by
  filter_upwards [oriented_eventual Y] with j hj
  obtain ⟨R,hR,h⟩ := fixed_bound e he hr j
  exact ⟨R,hR,fun t ht q => h t ht q (hj _ _)⟩

end Twisted.Actual
end


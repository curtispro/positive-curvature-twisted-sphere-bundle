import FamPassColumns
import FamMovingChosen

/-! The coframe limit plus its pointwise curvature identities give precisely
the matching statement used for the fifteen interior samples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Weighted Filter Topology

def coLinear (C : Idx → PointVec) : PointVec →ₗ[ℝ] PureTrace.V :=
  (coMatrix C).mulVecLin

theorem coLinear_unit (C : Idx → PointVec) (i : Idx) :
    coLinear C (Pi.single i 1) = C i := by
  funext j
  simp [coLinear,coMatrix,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem coLinear_unique {C : Idx → PointVec} {L : PointVec →ₗ[ℝ] PureTrace.V}
    (h : ∀ i, L (Pi.single i 1) = C i) : L = coLinear C := by
  apply LinearMap.ext
  intro x
  have he : (∑ i, x i • (Pi.single i 1 : PointVec)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  simp only [map_sum,map_smul,h,coLinear_unit]

theorem follows_cols {C : Idx → PointVec}
    (hd : (coMatrix C).det ≠ 0) (v : schurSpace) :
    follows (coLinear C) (slopeCols C v) v :=
  ⟨column_spec hd _,column_spec hd _,column_spec hd _,column_spec hd _⟩

end Twisted.Pass

namespace Twisted.Schedule.Spin.Adaptive.Active
open Geo Geo.Koszul Weighted Filter Topology Pass
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)

theorem matches_of_coframe (F : ℝ → ℕ × Label → Idx → PointVec)
    (hc : ∀ t, regular t → ∀ q : Label, ∀ i,
      Tendsto (fun z => F t z i) (atTop ×ˢ 𝓝 q) (𝓝 (roundCoframe t i)))
    (hm : ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
      e.Reads he hr P z.1 t ht z.2 (coLinear (F t z))) : e.Matches he hr P := by
  intro t ht q v _
  have h := hc t ht q
  refine ⟨fun z => slopeCols (F t z) v,columns_limit ht h v,?_⟩
  filter_upwards [hm t ht q,columns_regular ht h] with z hz hd
  exact ⟨_,hz,follows_cols hd v⟩

end Twisted.Schedule.Spin.Adaptive.Active
end

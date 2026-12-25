import FamCodaActual
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

include ho ht in
theorem kills : Kills A₀ := by
  have hsym (i j : Weighted.Six) : A₀ i j = A₀ j i := by
    rw [entries e he hr n ht q,entries e he hr n ht q]
    exact Leaf.curvature_symm (e.background_metric n (he n) (hr n)) _ _ _ _ _ _
  obtain ⟨ha,hb⟩ := vector_axes e he hr n ht q ho
  have hz (i : Weighted.Six) (hi : i ≠ 3) : A₀ 5 i = 0 := by
    rw [entries e he hr n ht q,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,ha,hb]
    have he' : lead i = 0 ∨ lead i = 3 ∨ tail i = 3 := by
      fin_cases i <;> first | decide | exact absurd rfl hi
    rcases he' with h | h | h
    · rw [h,ha]
      exact (tangent_curvature e he hr n ht q _).1
    · rw [h,hb]
      exact (tangent_curvature e he hr n ht q _).2
    · rw [h,hb,swap₂,(tangent_curvature e he hr n ht q _).2,neg_zero]
  refine ⟨hz 5 (by decide),fun i hi => ?_⟩
  have h : i.castSucc ≠ 3 := by
    intro hh
    exact hi (Fin.ext (congrArg (@Fin.val 6) hh))
  rw [hsym i.castSucc,hz _ h,zero_add]

theorem kills_eventual :
    ∀ᶠ j in atTop, ∀ s, regular s → ∀ z : Label,
      Kills (six e he hr j (s,z.val) 0) := by
  filter_upwards [oriented_eventual Y] with j hj s hs z
  exact kills e he hr j hs z (hj _ _)

end Twisted.Actual
end

import FamRayLink
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

include hp h hx ht in
theorem axes (k : I4) (ε r : ℕ → ℝ) :
    EndFrame.frame j (e.basis n (ε n) (r n) c x (T k x)) =
      diagScale (Real.sqrt (fSquared (depth j t)))
        (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))) k • Atlas.e k := by
  rw [EndFrame.E_frame e h hx,EndFrame.pole_read e n j c ht q hp]
  funext l
  fin_cases k <;> fin_cases l <;> simp [EndFrame.scale,diagScale,Atlas.e]

include hp h hx ht in
theorem curve (k l : Weighted.Six) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x (T (lead k) x) (T (tail k) x)
         (T (lead l) x) (T (tail l) x) =
        rotated j (S s) k l * prod D k * prod D l :=
  frame_curve e he hr n ht q hp (h.orient _ _) j _ _ (fun i => axes e n ht q hp j h hx i ε r) k l

include ht in
theorem rotated_symm (k l : Weighted.Six) : U k l = U l k := by
  have hs (i k : Weighted.Six) : S 0 i k = S 0 k i := by
    rw [Actual.entries e he hr n ht q,Actual.entries e he hr n ht q]
    exact Leaf.curvature_symm (e.background_metric n (he n) (hr n)) _ _ _ _ _ _
  cases j
  · exact hs k l
  simp only [rotated,if_true]
  rw [hs,mul_comm (Probe.sign k)]

end Twisted.Inward
end

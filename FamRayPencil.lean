import FamRayRead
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
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))
local notation "L" => (coLinear (chosenAxes Y ε r t (n,q)))
local notation "A" => (inverseBasis Y ε r n t q)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

include ho in
theorem four_matrix (a b v w : PointVec) (s : ℝ) :
    Pass.pairing (m₀ + s • m₁) a b v w =
      both (S s) (wedge (L a) (L b)) (wedge (L v) (L w)) := by
  have h := pairing_formula A (L a) (L b) (L v) (L w) (m₀ + s • m₁)
  simp only [inverse_axis e he hr n ht q ho] at h
  have hm : S s = fun i j =>
      Pass.pairing (m₀ + s • m₁) (left A i) (right A i) (left A j) (right A j) := by
    funext i j
    rw [Actual.six,mixedPair,deformation_read e he hr n ht q]
    rfl
  rw [hm]
  exact h

include hp ht ho in
theorem pencil (i : Bool) (v w y z : X) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x v w y z =
        both (rotated i (S s)) (wedge (EndFrame.frame i (C v)) (EndFrame.frame i (C w)))
          (wedge (EndFrame.frame i (C y)) (EndFrame.frame i (C z))) := by
  obtain ⟨v',hv,hv'⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨w',hw,hw'⟩ := coframe_vector e n ht q hp ε r w
  obtain ⟨y',hy,hy'⟩ := coframe_vector e n ht q hp ε r y
  obtain ⟨z',hz,hz'⟩ := coframe_vector e n ht q hp ε r z
  filter_upwards [link_near e he hr n c,det_near e he hr n ht q] with s hl hd
  have h := hl.plane_pair ht (patch_at e n ht q hp) (assemble_span e n ht q hp) hd v' w' y' z'
  simp only [read_pencil,fixed_point e n ht q hp,assemble_eq e n ht q hp,hv,hw,hy,hz,
    four_matrix e he hr n ht q ho,hv',hw',hy',hz'] at h
  simp only [both_turn]
  exact h.symm

def prod (d : I4 → ℝ) (i : Weighted.Six) := d (lead i) * d (tail i)

include hp ht ho in
theorem frame_curve (i : Bool) (v : I4 → X) (d : I4 → ℝ)
    (h : ∀ j, EndFrame.frame i (C (v j)) = d j • Atlas.e j) (j k : Weighted.Six) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x (v (lead j)) (v (tail j)) (v (lead k)) (v (tail k)) =
        rotated i (S s) j k * prod d j * prod d k := by
  filter_upwards [pencil e he hr n ht q hp ho i
    (v (lead j)) (v (tail j)) (v (lead k)) (v (tail k))] with s hs
  simp only [hs,h,both,wedge_axis,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,prod]

end Twisted.Inward
end

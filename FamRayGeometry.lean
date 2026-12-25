import FamRayFit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 2048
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
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

local notation "b₀" => (fun y => Metric10.coeff (ε n) (r n) (Prod.fst (P y)))
local notation "F₀" => (fun y => fSquared (Prod.fst (P y)))
local notation "G₀" => (lengths F₀ b₀)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))
local notation "z₀" => (depth j t)
local notation "w₁" => (FamCollar.weight (ε n) (r n) z₀)
local notation "χ₁" => (FamCollar.χ (ε n) (r n))

theorem side_form (j : Bool) (M H : Mat6) (s : ℝ) (ξ : Vec) :
    (Probe.side j ⟨adjusted M,H,s⟩).B ξ ξ = adjusted (rotated j M) ξ ξ := by
  cases j
  · rfl
  · exact adj_right M ξ

include hp ht hx h in
theorem field_curvature (o : Angular) (m v : ℝ)
    (Z : Brackets) (hf : LocalFrame T Z x)
    (hb : ∀ i j k, Z i j k x = (radialJet (ε n) (r n) (P x).1 o m v).B i j k)
    (hd : ∀ i j k l, Moving.Scalar T i x (Z j k l) (Point.dB
      (radialJet (ε n) (r n) (P x).1 o m v) i j k l))
    (hw : 0 < w₁) (ξ : Vec) :
    (Probe.side j p₀).B ξ ξ =
      scaled z₀ (χ₁ z₀) (dot χ₁ z₀) (dot (dot χ₁) z₀) o ξ := by
  have hu : regular (P x).1 := EndFrame.pole_regular e n j c hx.1
  have hz : (P x).1 = z₀ := congrArg Prod.fst (EndFrame.pole_read e n j c ht q hp)
  have htz : regular z₀ := (congrArg regular hz).mp hu
  have hh := makeJet e he hr n j h hx o m v Z hb hd
  have hc := hh.component (e.background_metric n (he n) (hr n)) hf
    (EndFrame.E_reads e h hx (he n) (hr n)) (fs_pos hu) (coeff_pos (ε n) (r n) hu)
  have hm (k l : Weighted.Six) : (radialJet (ε n) (r n) z₀ o m v).raw k l =
      U k l * prod D k * prod D l := by
    have ha := (curve e he hr n ht q hp j h hx k l).self_of_nhds
    simp only [Atlas.family_at_zero] at ha
    have hch := hc (lead k) (tail k) (lead l) (tail l)
    rw [hz] at hch
    exact hch.symm.trans ha
  have ha : (Probe.side j p₀).B ξ ξ = adjusted U ξ ξ :=
    side_form j (S 0) (p₀).H (p₀).fixed ξ
  exact ha.trans (descale (rotated_symm e he hr n ht q j) (he n) (hr n) htz hw o m v hm ξ)

end Twisted.Inward
end

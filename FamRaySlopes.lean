import FamRayGeometry
import FamPassKoszulJets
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

local notation "N" => (Probe.side j p₀)
local notation "ℛ" => (Radial.radial g₀ g₁ c T x)

theorem rotate_deriv (j : Bool) (S' : ℝ → Mat6) (k l : Weighted.Six)
    (A' : Weighted.Quadratic) (s' : ℝ) :
    deriv (fun s => rotated j (S' s) k l) 0 =
    (Probe.side j ⟨A',fun i m => deriv (fun s => S' s i m) 0,s'⟩).H k l := by
  cases j
  · rfl
  simp only [rotated,if_true,deriv_const_mul_field,Probe.side,Probe.right]

def component (g k : Atlas.Tensor) (c : Chart) (V : Fields) (p : X)
    (i j : Weighted.Six) (s : ℝ) :=
  let M := Atlas.family g k 0 s
  R4 M (inverseField M) c p (V (lead i) p) (V (tail i) p) (V (lead j) p) (V (tail j) p)

include hp ht h hx in
theorem slopes (k l : Weighted.Six) :
    deriv (component g₀ g₁ c T x k l) 0 = (N).H k l * prod D k * prod D l := by
  have h' : component g₀ g₁ c T x k l =ᶠ[𝓝 0]
      fun s => rotated j (S s) k l * prod D k * prod D l :=
    curve e he hr n ht q hp j h hx k l
  rw [h'.deriv_eq,deriv_mul_const_field,deriv_mul_const_field,
    rotate_deriv j S k l (p₀).B (p₀).fixed]
  rfl

include hp ht h hx in
theorem fixed :
    deriv (deriv (ℛ 3 3)) 0 / 2 = (p₀).fixed := by
  have h' : ℛ 3 3 =ᶠ[𝓝 0] fun s => S s 5 5 := by
    filter_upwards [curve e he hr n ht q hp j h hx 5 5] with s hs
    have hh (R : Mat6) : rotated j R 5 5 = R 5 5 := by
      cases j <;> simp [rotated,Probe.idx,Probe.sign]
    simp only [hh,prod,diagScale,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,
      Matrix.cons_val,Matrix.cons_val_zero,mul_one] at hs
    exact hs
  rw [h'.deriv.deriv_eq]
  have h0 : Atlas.e 0 = ![1,0,0,0] := by funext i; fin_cases i <;> rfl
  have h3 : Atlas.e 3 = ![0,0,0,1] := by funext i; fin_cases i <;> rfl
  simp only [Actual.six,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,h0,h3]
  rfl

end Twisted.Inward
end

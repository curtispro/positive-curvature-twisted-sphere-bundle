import FamRaySlopes
import FamPassKoszulResult
import FamPassStationary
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

local notation "b₁" => (Metric10.coeff (ε n) (r n) z₀)
include hp ht h hx in
theorem radial44 :
    deriv (ℛ 2 2) 0 / b₁ = (N).H 4 4 := by
  have hb : 0 < b₁ := by
    have ht' := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at ht'
    exact coeff_pos _ _ ht'
  have ha := slopes e he hr n ht q hp j h hx 4 4
  change deriv (ℛ 2 2) 0 = _ at ha
  rw [ha,div_eq_iff hb.ne']
  simp [prod,diagScale,lead,tail,mul_assoc,Real.mul_self_sqrt hb.le]

include hp ht h hx in
theorem radial45 :
    deriv (ℛ 2 3) 0 / Real.sqrt b₁ = (N).H 4 5 ∧
    deriv (ℛ 3 2) 0 / Real.sqrt b₁ = (N).H 5 4 := by
  have hb : 0 < b₁ := by
    have ht' := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at ht'
    exact coeff_pos _ _ ht'
  have ha := slopes e he hr n ht q hp j h hx 4 5
  have hd := slopes e he hr n ht q hp j h hx 5 4
  change deriv (ℛ 2 3) 0 = _ at ha
  change deriv (ℛ 3 2) 0 = _ at hd
  rw [ha,hd,div_eq_iff (Real.sqrt_pos.mpr hb).ne',div_eq_iff (Real.sqrt_pos.mpr hb).ne']
  simp [prod,diagScale,lead,tail]

def Axial (M R x w : ℝ) (p : Probe) : Prop :=
  (∀ i k : Weighted.Six, 4 ≤ i.val → 4 ≤ k.val → |p.H i k| ≤ M*x^3*w) ∧
  |p.fixed| ≤ R

include hp ht h hx in
theorem from_radial {M R : ℝ} (hm : 0 ≤ M) (hw : 0 ≤ w₁)
    (hrb : EndFrame.RadialBounds M R (ε n) (r n) z₀ g₀ g₁ c T x) :
    Axial M R z₀ w₁ N := by
  obtain ⟨a,b,d,_,f⟩ := hrb
  obtain ⟨u,v⟩ := radial45 e he hr n ht q hp j h hx
  rw [radial44 e he hr n ht q hp j h hx,← mul_assoc] at a
  rw [u,← mul_assoc] at b
  rw [v,← mul_assoc] at d
  rw [fixed e he hr n ht q hp j h hx] at f
  have hz : 0 < z₀ := by cases j;exact ht.1;exact sub_pos.mpr ht.2
  have h₅ : (N).H 5 5 = 0 := Actual.stationary_side e he hr n ht q (h.orient _ _) j
  refine ⟨?_,?_⟩
  · intro i k hi hk
    have li : i = 4 ∨ i = 5 := by simp only [Fin.ext_iff]; omega
    have lk : k = 4 ∨ k = 5 := by simp only [Fin.ext_iff]; omega
    rcases li with rfl|rfl <;> rcases lk with rfl|rfl
    · exact a
    · exact b
    · exact d
    · rw [h₅,abs_zero]; positivity
  · cases j <;> exact f

end Twisted.Inward
end

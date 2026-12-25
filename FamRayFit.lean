import FamRayChain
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

variable (o : Angular) (m v : ℝ)
local notation "a₀" => (radialJet (ε n) (r n) (Prod.fst (P x)) o m v)

theorem d_const {T₁ : Fields} {y : X} {i : I4} (d : ℝ) :
    Moving.Scalar T₁ i y (fun _ => d) 0 := ⟨differentiableAt_const _,by simp [dir]⟩

theorem dd_const {T₁ : Fields} {y : X} {i j : I4} (d : ℝ) :
    Moving.Scalar T₁ i y (dir T₁ j (fun _ => d)) 0 := by
  rw [show dir T₁ j (fun _ => d) = fun _ => 0 by funext z; exact (d_const _).eq]
  exact d_const _

include h hx he hr in
theorem makeJet (Z : Brackets) (hb : ∀ i j k, Z i j k x = (a₀).B i j k)
    (hd : ∀ i j k l, Moving.Scalar T i x (Z j k l) ((a₀).dB i j k l)) :
    (a₀).Jet T Z G₀ x := by
  refine ⟨?_,?_,?_,hb,hd⟩
  · intro i
    fin_cases i <;> rfl
  · intro i k
    have hf := first_chain e n j h hx Metric10.f_smooth i
    have hc := first_chain e n j h hx (Metric10.coeff_smooth (he n) (hr n)) i
    fin_cases k
    · simp [Point.dg,Radial.lengths,ite_apply]
      exact d_const _
    · simpa [Point.dg,Radial.lengths,ite_apply,radialJet] using hf
    · simpa [Point.dg,Radial.lengths,ite_apply,radialJet] using hc
    · simp [Point.dg,Radial.lengths,ite_apply]
      exact d_const _
  · intro i k l
    have hf := second_chain e n j h hx Metric10.f_smooth i k
    have hc := second_chain e n j h hx (Metric10.coeff_smooth (he n) (hr n)) i k
    fin_cases l
    · simp [Point.ddg,Radial.lengths,ite_apply]
      exact dd_const _
    · simpa [Point.ddg,Radial.lengths,ite_apply,radialJet] using hf
    · simpa [Point.ddg,Radial.lengths,ite_apply,radialJet] using hc
    · simp [Point.ddg,Radial.lengths,ite_apply]
      exact dd_const _

end Twisted.Inward
end

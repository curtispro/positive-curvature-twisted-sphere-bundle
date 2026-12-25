import FamRayField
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

include h hx in
theorem depth_grad (i : I4) :
    Scalar T i x (fun y => (P y).1) (if i = 0 then 1 else 0) := by
  have hp := (EndFrame.pole_smooth e n j c hx.1).differentiableAt (by simp)
  refine ⟨hp.fst,?_⟩
  unfold dir
  rw [hp.hasFDerivAt.fst.fderiv]
  change (fderiv ℝ P x (T i x)).1 = _
  rw [EndFrame.E_pole e h hx]
  fin_cases i <;> simp [EndFrame.dirs]

include h hx in
theorem first_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : I4) :
    Scalar T i x (fun y => f (P y).1) (if i = 0 then deriv f (P x).1 else 0) := by
  have hd := depth_grad e n j h hx i
  have hd' := hf.differentiable (by simp) (P x).1
  refine ⟨hd'.comp x hd.diff,?_⟩
  change fderiv ℝ (f ∘ fun y => (P y).1) x (T i x) = _
  have hh := hd.eq
  unfold dir at hh
  rw [fderiv_comp x (f:=fun y => (P y).1) hd' hd.diff,ContinuousLinearMap.comp_apply,hh]
  split
  · rfl
  · exact map_zero _

include h hx in
theorem second_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i k : I4) :
    Scalar T i x (dir T k (fun y => f (P y).1))
      (if i = 0 ∧ k = 0 then deriv (deriv f) (P x).1 else 0) := by
  have heq : dir T k (fun y => f (P y).1) =ᶠ[𝓝 x]
      fun y => if k = 0 then deriv f (P y).1 else 0 := by
    filter_upwards [EndFrame.strip_near j c hx] with y hy using
      (first_chain e n j h hy hf k).eq
  refine ⟨DifferentiableAt.congr_of_eventuallyEq ?_ heq,?_⟩
  · by_cases hk : k = 0
    · simp only [hk,if_true]
      exact (first_chain e n j h hx (contDiff_infty_iff_deriv.mp hf).2 i).diff
    · simp only [hk,if_false]
      exact differentiableAt_const _
  · rw [dir,heq.fderiv_eq]
    by_cases hk : k = 0
    · simp only [hk,if_true,and_true]
      exact (first_chain e n j h hx (contDiff_infty_iff_deriv.mp hf).2 i).eq
    · simp [hk]

end Twisted.Inward
end

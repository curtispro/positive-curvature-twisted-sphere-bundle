import FamEndFrameScalars
import FamRayActual

/-! The brackets and all their derivatives in the inward radial jet.
The coefficients are evaluated at the physical spin label on each end. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology
open Inward.Point (bracket)
open Inward (radialJet)
open Glide Schedule Spin Hopf.AngularCharts
open scoped ContDiff
variable {F : Fields} {i : I4} {x : X}

theorem scalar_neg {f : X → ℝ} {a : ℝ} (h : Scalar F i x f a) :
    Scalar F i x (fun y => -f y) (-a) := by
  have hz : Scalar F i x (fun _ => 0) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa only [zero_sub] using hz.sub h

theorem scalar_bracket {f g h : X → ℝ} {a b d : ℝ}
    (hf : Scalar F i x f a) (hg : Scalar F i x g b) (hh : Scalar F i x h d)
    (j l r : I4) :
    Scalar F i x (fun y => bracket (f y) (g y) (h y) j l r) (bracket a b d j l r) := by
  have hz : Scalar F i x (fun _ => 0) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  fin_cases j <;> fin_cases l <;> fin_cases r <;>
    first | exact hz | exact hf | exact hg | exact hh | exact scalar_neg hf |
      exact scalar_neg hg | exact scalar_neg hh

variable {u ρ B : ℝ} {G : ℕ → ℝ → Prop} {Y : Adaptive u ρ B G} (e : Y.Active)
    {n : ℕ} {j : Bool} {c : Chart} (h : Ready Y n) (hx : strip j c x)
    (ε r : ℝ)
local notation "T" => (E e n j c)
local notation "D" => (Z e n j c)
local notation "P" => (pole e n j c)
local notation "L" => (shift Y j n)
local notation "p" => (amplitude n)
include h hx

theorem jet_brackets (q : Label) (hq : spin P x = q.val) :
    ∃ a b : ℝ, let A := radialJet ε r (P x).1 (angular (u^2) p L q) a b
              (∀ i s l, D i s l x = A.B i s l) ∧
              ∀ i s l t, Scalar T i x (D s l t) (A.dB i s l t) := by
  have R := polar e h hx
  have hd := (h.positive j q).ne'
  refine ⟨fderiv ℝ (m (u^2) p L) q.val (A L q.val),
    fderiv ℝ (m (u^2) p L) q.val (V (u^2) p L q.val),?_,?_⟩
  · intro i s l
    unfold Z structureTable
    rw [hq]
    rfl
  · intro i s l t
    exact scalar_bracket (R.k_rate q hq hd i) (R.H_rate q hq i) (R.m_rate q hq hd i) s l t

theorem jet_brackets_pole {t : ℝ} (ht : regular t) (q : Label)
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    ∃ a b : ℝ, let A := radialJet ε r (P x).1
                 (angular (u^2) p L (Metric10.Q (data Y n) j q)) a b
              (∀ i s l, D i s l x = A.B i s l) ∧
              ∀ i s l w, Scalar T i x (D s l w) (A.dB i s l w) :=
  jet_brackets e h hx ε r _ (congrArg Prod.snd (pole_read e n j c ht q hp))

end Twisted.EndFrame
end

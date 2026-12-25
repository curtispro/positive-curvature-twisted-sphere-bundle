import FamPassOrdinaryDeriv
import FamRayRepresentative

/-! Recover the six by six matrix of the actual probe, using unit
    vectors in the affine chart. The right collar carries the signed
    permutation of the six components. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Atlas PacketChart Hopf.AngularCharts Filter Topology Weighted Schedule Spin
open Metric10.CoreRow (lead tail Axes)
open Metric10.PolarRows (H coordinates R4_derivative)
open TiltBound (depth)
open EndFrame (Ready E strip)
open Background (fSquared)

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))

private lemma frame_smul (j : Bool) (s : ℝ) (v : X) :
    EndFrame.frame j (s • v) = s • EndFrame.frame j v := by
  cases j
  · rfl
  exact Probe.turn.map_smul s v

include hp ht h hx in
theorem unit_axes :
    ∃ W : Axes, (∀ i, EndFrame.frame j (C (W i)) = Atlas.e i) ∧
      coordinates (H g₀ g₁ c x) W = (Probe.side j p₀).H := by
  have h₁ : regular (depth j t) := by
    have hu := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at hu
    exact hu
  have hn (i : I4) : D i ≠ 0 := by
    have hf := Real.sqrt_pos.mpr (Metric10.fs_pos h₁)
    have hb := Real.sqrt_pos.mpr (Metric10.coeff_pos (ε n) (r n) h₁)
    fin_cases i <;> simp [diagScale,hf.ne',hb.ne']
  refine ⟨fun i => (D i)⁻¹ • T i x,?_,?_⟩
  · intro i
    rw [map_smul,frame_smul,axes e n ht q hp j h hx i ε r,inv_smul_smul₀ (hn i)]
  funext k l
  have ha := slopes e he hr n ht q hp j h hx k l
  unfold component at ha
  rw [R4_derivative (e.background_metric n (he n) (hr n)) (e.variation n)] at ha
  simp only [coordinates,Metric10.CoreRow.quad_scalar,ha,prod]
  field_simp [hn]

end Twisted.Inward
end

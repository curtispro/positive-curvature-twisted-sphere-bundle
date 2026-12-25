import FamEndFrameGauss
import FamRayMatrix

/-! A single bound for both corrections, both inward ends, and every
unit label. No relation between the gluing and the collar radius is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open Inward (origin)
open scoped ContDiff

def angular (a p : ℝ) (L : X → ℝ) (q : Label) : Inward.Angular :=
  ![H a p q.val,
    fderiv ℝ (H a p) q.val (V a p L q.val),
    fderiv ℝ (H a p) q.val (field a p q.val),
    k L q.val,
    fderiv ℝ (k L) q.val (A L q.val),
    fderiv ℝ (k L) q.val (V a p L q.val),
    m a p L q.val]

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)

theorem angular_limit (j : Bool) (q : Label) :
    Tendsto (fun z : ℕ × Label =>
      angular (u^2) (amplitude z.1) (shift Y j z.1) z.2) (atTop ×ˢ 𝓝 q) (𝓝 origin) := by
  have hn : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  have hq : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have hv := V_limit hn hq Y j
  have hu := U_limit hn hq (sq_pos_of_pos Y.hu)
  have h₁ := H_limit hn hq hv (u^2)
  have h₂ := H_limit hn hq hu (u^2)
  have h₃ := angular_limits hn hq (A_limit hn hq Y j) Y j
  have h₄ := angular_limits hn hq hv Y j
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact h₁.1
  · exact h₁.2
  · exact h₂.2
  · exact h₃.1
  · exact h₃.2.1
  · exact h₄.2.1
  · exact h₄.2.2.1

theorem angular_eventual : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j (q : Label),
    angular (u^2) (amplitude n) (Metric10.l (data Y n) j) q ∈ Metric.ball origin δ := by
  intro δ hδ
  apply eventually_all.mpr
  intro j
  apply eventually_all_labels
  intro q
  exact (angular_limit Y j q).eventually (Metric.ball_mem_nhds _ hδ)

theorem den_eventual : ∀ᶠ n in atTop, ∀ j (q : Label), 0 < den (shift Y j n) q.val := by
  apply eventually_all.mpr
  intro j
  apply eventually_all_labels
  intro q
  exact (den_limit tendsto_fst tendsto_snd Y j).eventually_const_lt zero_lt_one

end Twisted.EndFrame
end

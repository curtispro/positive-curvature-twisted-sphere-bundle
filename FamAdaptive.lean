import FamBudgetNormal
import FamReturnPlan
import FamStrictShift

/-! A single choice of parameters with shrinking gluing and normal shifts.
The integer frequency is fixed before either smallness threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin
open Filter Topology Glide Weighted

structure Adaptive (u ρ B : ℝ) (Q : ℕ → ℝ → Prop) where
  hu : 0 < u
  hρ : 0 < ρ
  hs : ρ < 1/4
  hd : u < ρ/2
  τ : ℕ → ℝ
  pos : ∀ n, 0 < τ n
  small : ∀ n, τ n < min 1 (tolerance n) ∧
    Normal.Small (initialSetup n hu hρ hs hd) (n+4) (tolerance n) (τ n)
  x : ∀ n, Plan n u ρ B (smallChoice (τ n) (pos n))
  large : ∀ n : ℕ, (n:ℝ) < (x n).L
  side : ∀ n, Q n (1/(x n).L)
  close : ∀ n, Close (x n).G (n+4) (tolerance n) (1/(x n).L) ∧
    Close (x n).G (n+4) (tolerance n) (-(1/(x n).L))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}

theorem adaptive (B : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2)
    (hQ : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) :
    Nonempty (Adaptive u ρ B Q) := by
  have H := fun n : ℕ => Normal.selected n (n+4) B (n:ℝ) hu hρ hs hd (tol_pos n) (hQ n)
  have K := fun n => (H n).choose_spec.choose_spec
  have J := fun n => (K n).2.2.choose_spec
  exact ⟨⟨hu,hρ,hs,hd,fun n => (H n).choose, fun n => (H n).choose_spec.choose,
    fun n => ⟨(K n).1,(K n).2.1⟩,fun n => (K n).2.2.choose,
    fun n => (J n).1,fun n => (J n).2.1,fun n => (J n).2.2⟩⟩

theorem Adaptive.converges (Y : Adaptive u ρ B Q) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Normal.Small (initialSetup n Y.hu Y.hρ Y.hs Y.hd) k ε (Y.τ n) ∧
      Close (Y.x n).G k ε (1/(Y.x n).L) ∧ Close (Y.x n).G k ε (-(1/(Y.x n).L)) := by
  filter_upwards [eventually_ge_atTop k,tol_limit.eventually (gt_mem_nhds he)] with n hn ht
  exact ⟨fun i hi q => lt_trans ((Y.small n).2 i (by omega) q) ht,
    fun i hi q => lt_trans ((Y.close n).1 i (by omega) q) ht,
    fun i hi q => lt_trans ((Y.close n).2 i (by omega) q) ht⟩

end Twisted.Schedule.Spin
end

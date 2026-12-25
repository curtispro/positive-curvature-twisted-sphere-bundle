import FamBudgetPlan
import FamBridge

/-! Bridge to the coframe and probe calculation. The moving angular data
are chosen before the geometric matching problem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin
open Glide Weighted Filter Topology

def tolerance (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem tol_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tol_limit : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

def angles (n : ℕ) : Choice := smallChoice (tolerance n) (tol_pos n)

theorem shrinking :
    Tendsto (fun n => (angles n).f.k) atTop (𝓝 0) ∧
    Tendsto (fun n => (angles n).ε) atTop (𝓝 0) := by
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_limit
      (fun n => (smallChoice_bounds (tol_pos n)).2.2.2.1.le)
      (fun n => (smallChoice_bounds (tol_pos n)).2.2.2.2.1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_limit
      (fun n => (angles n).pos.le)
      (fun n => (smallChoice_bounds (tol_pos n)).2.2.2.2.2.le)

structure Series (u ρ B : ℝ) (Q : ℕ → ℝ → Prop) where
  x : ∀ n, Plan n u ρ B (angles n)
  large : ∀ n, n < (x n).L
  near : ∀ n q, dist ((x n).G (1/(x n).L) q) q < tolerance n
  admissible : ∀ n, Q n (1/(x n).L)

theorem series_exists {u ρ : ℝ} (B : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (h : u < ρ/2) {Q : ℕ → ℝ → Prop}
    (hQ : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) : Nonempty (Series u ρ B Q) := by
  choose x hx using fun n : ℕ =>
    Plan.exists_plan n (angles n) B n hu hρ hs h (tol_pos n) (hQ n)
  exact ⟨⟨x,fun n => (hx n).1,fun n => (hx n).2.2,fun n => (hx n).2.1⟩⟩

variable {κ C R u ρ : ℝ} {Q : ℕ → ℝ → Prop} {D : ℕ → Data}

def setup (f : Sequence (u^2) κ C R D) (n : ℕ)
    (x : Plan n u ρ (R + ceilingLoss κ C) (angles n)) (h : (D n).δ = ρ) :
    Setup n (D n) u :=
  ⟨x.hu,by rw [h]; exact x.h,by rw [f.chart]; rfl,by rw [f.chart]; rfl⟩

/-- Remaining geometric realization at a single index. -/
structure Fits (f : Sequence (u^2) κ C R D) (n : ℕ)
    (x : Plan n u ρ (R + ceilingLoss κ C) (angles n)) where
  delta : (D n).δ = ρ
  frames : Sequence.Frames (D n) κ C
  poles : x.Match (D n) (setup f n x delta) delta

theorem assembled (X : Series u ρ (R + ceilingLoss κ C) Q)
    (f : Sequence (u^2) κ C R D)
    (h : ∃ᶠ n in atTop, Nonempty (Fits f n (X.x n))) :
    FamilyAt Geo.base ρ := by
  apply f.family (u := angles)
  apply h.mono
  rintro n ⟨g⟩
  exact ⟨⟨g.frames⟩,(X.x n).endJets _ g.delta g.poles,g.delta.le⟩

theorem standard_of_matching
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1/4 →
      ∃ (u κ C R : ℝ) (Q : ℕ → ℝ → Prop), 0 < u ∧ u < ρ/2 ∧
      (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) ∧
      ∀ X : Series u ρ (R + ceilingLoss κ C) Q,
        ∃ (D : ℕ → Data) (f : Sequence (u^2) κ C R D),
          ∃ᶠ n in atTop, Nonempty (Fits f n (X.x n))) :
    Atlas.StandardTarget := by
  obtain ⟨ρ,hρ,hs,_,hbase⟩ := Geo.one_band
  obtain ⟨u,κ,C,R,Q,hu,hd,hQ,hm⟩ := h ρ hρ hs
  obtain ⟨X⟩ := series_exists (R + ceilingLoss κ C) hu hρ hs hd hQ
  obtain ⟨D,f,hf⟩ := hm X
  exact hbase ρ hρ le_rfl (assembled X f hf)

end Twisted.Schedule.Spin

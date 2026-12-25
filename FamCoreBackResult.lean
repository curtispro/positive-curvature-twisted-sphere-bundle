import FamCoreBackQuadratic
/- The complete core coframe theorem. One threshold works at both zero
   sections and for every positive pair of flattening parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

open Schedule.Spin

variable {u ρ B₀ ε b C κ : ℝ} {Q₀ : ℕ → ℝ → Prop} {Y : Adaptive u ρ B₀ Q₀}

theorem coframe {e : Y.Active} (hC : CoreRow.Certified e C) (hk : κ ≤ 1/100)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hx : x ∈ Metric.closedBall (0:X) 1) (hw : Atlas.w x=0)
    (hs : Safe (u^2) (amplitude n) c x) :
    Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  apply hC.coframe n hε hb c hx hw (block (u^2) (amplitude n) c x)
  · intro ξ
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (block_positive hs _)
  have ha := sq_pos_of_pos Y.hu
  have hi := (e.diffeo n).2
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg := plan_strict (Y.x n) (Adaptive.Active.bound Y n)
  have hm : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets ha hi he hg hε hb c hw
  have ht := pol_jets ha hi he hg hε hb c hw
  have hr : EvenAt (tensor (u^2) (amplitude n) c x) := by
    unfold tensor
    rw [← ht.curvature_eq,← hm.curvature_eq]
    exact parity (CoreRow.chosen e n hε hb c hw)
  intro v w hv
  have harea : areaSquared (e.background n ε b) c x v w = 1 := by
    obtain ⟨_,h1,h2,h3⟩ := hv
    change eval (e.background n ε b) c x v v = 1 at h1
    change eval (e.background n ε b) c x w w = 1 at h2
    change eval (e.background n ε b) c x v w = 0 at h3
    rw [areaSquared,h1,h2,h3]
    norm_num
  have harea' : areaSquared (conn (u^2) (amplitude n)) c x v w = 1 := by
    simpa only [areaSquared,eval,hm.matrices.1] using harea
  rw [block_chart hs,frameSection,family_at_zero]
  change sectionalAt (conn _ _) (inverseField (conn _ _)) c x v w = _
  rw [sectionalAt,harea',div_one]
  simp only [ht.curvature_eq]
  exact center_expression ha _ _ hw hr v w

/-- The bound is chosen before the budget and the sequence of angular
    diffeomorphisms. No radial cutoff width enters the frequency threshold. -/
theorem uniform {u : ℝ} (hu : 0 < u) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n in atTop,
      ∀ {ρ B : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P} (e : Y.Active)
        {κ C ε b : ℝ}, κ ≤ 1/100 → C₀ ≤ C → 0 < ε → 0 < b →
        ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1, Atlas.w x=0 →
          Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  obtain ⟨C₀,hC,h⟩ := CoreRow.center_uniform hu
  refine ⟨C₀,hC,?_⟩
  filter_upwards [safe_eventually (sq_pos_of_pos hu)] with n hn ρ B P Y e κ C ε b hk hc hε hb c x hx hw
  exact coframe ((h e).enlarge hc) hk n hε hb c hx hw (hn c x hx hw)

end Twisted.Metric10.CoreBack
end

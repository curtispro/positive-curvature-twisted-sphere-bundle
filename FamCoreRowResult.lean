import FamCoreRowBound
/- The core row theorem for the actual chosen metric and first tensor.
   It holds at every frequency and every positive pair of widths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate

open ScaledBlocks Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}

def Certified (e : Y.Active) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε b : ℝ, 0 < ε → 0 < b → ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
    Atlas.w x = 0 → ∃ H : Six → Six → ℝ, Rows C 0 0 H ∧
      ∀ v w : X, ∀ hv : (x,v,w) ∈ unitFrames (e.background n ε b) c,
        deriv (N (e.background n ε b) (e.first n)
          (unitFrame (e.background n ε b) c (x,v,w) hv)) 0 =
          Weighted.form H (wedge (coreBasis (u^2) (amplitude n) c x v)
            (coreBasis (u^2) (amplitude n) c x w))

/-- The bound can be chosen before the adaptive family and its budget. -/
theorem center_uniform {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), Certified e C := by
  have ha := sq_pos_of_pos hu
  obtain ⟨C,hC,hb⟩ := uniform _ ha
  refine ⟨C,hC,?_⟩
  intro ρ B Q Y e n ε b hε hb' c x hx hw
  have d := chosen e n hε hb' c hw
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets ha (e.diffeo n).2 he (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb' c hw
  have hm : ∀ v w, PureTrace.dot (coreBasis (u^2) (amplitude n) c x v)
      (coreBasis (u^2) (amplitude n) c x w) = eval (e.background n ε b) c x v w :=
    coreBasis_metric G (e.A n) ε b c hw
  obtain ⟨A,hA⟩ := dual d.metric hw hm
  refine ⟨matrix (changeR (e.background n ε b) (e.first n) c x) A,rows d hA C ?_,
    fun _ _ hv => derivative_matrix d hA hv⟩
  rw [entries_eq ha d hg (e.core n c x hw) hA hm]
  apply hb c x hx n
  intro i
  let v := axes A i
  have hv : eval (metric G (e.A n) ε b) c x v v = 1 := hA.unit i
  rw [eval_core G _ _ _ c hw] at hv
  exact le_trans (le_add_of_nonneg_right (stretch_nonneg (u^2) (amplitude n) c x v)) hv.le

theorem center_rows (e : Y.Active) : ∃ C : ℝ, 0 ≤ C ∧ Certified e C := by
  obtain ⟨C,hC,h⟩ := center_uniform Y.hu
  exact ⟨C,hC,h e⟩

theorem Certified.enlarge {e : Y.Active} {C D : ℝ} (h : Certified e C) (le : C ≤ D) :
    Certified e D := by
  intro n ε b hε hb c x hx hw
  obtain ⟨H,hH,he⟩ := h n ε b hε hb c x hx hw
  exact ⟨H,⟨fun i j => (hH.all i j).trans le,
    by simpa using hH.mixed,by simpa using hH.radial,hH.flat⟩,he⟩

theorem Certified.coframe {e : Y.Active} {C κ ε b : ℝ} (h : Certified e C)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hx : x ∈ Metric.closedBall (0:X) 1) (hw : Atlas.w x=0)
    (P : Vec → ℝ) (hm : ∀ ξ, κ*((ξ 0)^2+(ξ 1)^2) ≤ P ξ)
    (hp : ∀ v w : X, (x,v,w) ∈ unitFrames (e.background n ε b) c →
      frameSection (conn (u^2) (amplitude n)) (e.first n) 0 c (x,v,w) 0 =
        P (transverse (wedge (coreBasis (u^2) (amplitude n) c x v)
            (coreBasis (u^2) (amplitude n) c x w)))) :
    Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  obtain ⟨H,hH,he⟩ := h n ε b hε hb c x hx hw
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  refine ⟨⟨coreBasis (u^2) (amplitude n) c x,coreBasis_metric G (e.A n) ε b c hw,
    fun _ => coreBasis_normal _ _ c x,0,0,⟨le_rfl,zero_le_one⟩,⟨le_rfl,by norm_num⟩,
    P,H,.center rfl hm,hH,?_,he⟩⟩
  intro v w hv
  have hr := core_section (sq_pos_of_pos Y.hu) (e.diffeo n).2
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb c hw (e.variation n) zero_variation v w
  exact (congrFun hr 0).trans (hp v w hv)

end Twisted.Metric10.CoreRow
end

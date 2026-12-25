import FamPolarRowsMatch
/- Compact bound for every moving frame in the affine charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreRow (Axes)
open Schedule.Spin

structure Ordinary (C r : ℝ) (W : Matrix6) : Prop where
  all : ∀ i j, |W i j| ≤ C
  mixed : ∀ i j, 2 ≤ i.val → 2 ≤ j.val → |W i j| ≤ C*r

lemma Ordinary.increase {C D r : ℝ} {W : Matrix6} (h : Ordinary C r W)
    (hc : C ≤ D) (hr : 0 ≤ r) : Ordinary D r W :=
  ⟨fun i j => (h.all i j).trans hc,
   fun i j hi hj => (h.mixed i j hi hj).trans (mul_le_mul_of_nonneg_right hc hr)⟩

lemma Ordinary.complete {C r w : ℝ} {W : Matrix6} (h : Ordinary C r W)
    (rad : ∀ i j, 4 ≤ i.val → 4 ≤ j.val → |W i j| ≤ C*r^3*w)
    (flat : W 5 5 = 0) : Weighted.Rows C r w W := ⟨h.all,h.mixed,rad,flat⟩

lemma factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r L : ℝ} (hr : 0 < r) {x y : E} (h : ‖y-x‖ ≤ L*r) :
    ∃ D ∈ Metric.closedBall (0:E) L, y = x + r • D := by
  refine ⟨r⁻¹ • (y-x),?_,by rw [smul_inv_smul₀ hr.ne',add_sub_cancel]⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm r]
  exact h

theorem jet_estimate {u : ℝ} (hu : 0 < u) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
      (n : ℕ) {ε b r : ℝ}, 0 < ε → 0 < b → 0 < r → r < δ →
    ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1, Atlas.w x = 0 →
    ∀ y, chartDepth c y < First9.width → ‖y-x‖ ≤ L*r →
    ‖jet (e.background n ε b) c y - jet (conn (u^2) (amplitude n)) c y‖ ≤ L*r →
    ∀ A₀ : Axes, CompatibleAxes A₀ → ‖A₀‖ ≤ L → ∀ A : Axes, ‖A-A₀‖ ≤ L*r →
      Ordinary C r (coordinates (H (e.background n ε b) (e.first n) c y) A) := by
  obtain ⟨C,hC,δ,hδ,he⟩ := bound (sq_pos_of_pos hu) L
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ρ B Q Y e n ε b r hε hb hr hr' c x hx hw y hd hy hj A₀ ha hA A h'
  obtain ⟨v,hv,eqv⟩ := factor hr hy
  obtain ⟨E,hE,eqE⟩ := factor hr hj
  obtain ⟨D,hD,rfl⟩ := factor hr h'
  let t : Source := (((amplitude n,x),v,E),A₀,D)
  have ht : t ∈ domain L := by
    refine ⟨⟨⟨CoreRow.amplitude_unit n,hx,hw⟩,hv,hE⟩,?_,hD⟩
    simpa [Metric.mem_closedBall] using hA
  have hh := he t ht r (by rwa [abs_of_pos hr]) c
  have hrows : rows (u^2) c (r,t) =
      coordinates (H (e.background n ε b) (e.first n) c y) (A₀ + r • D) := by
    unfold rows
    rw [← exact_model e n hε hb c eqv hd eqE]
    rfl
  rw [← hrows]
  refine ⟨fun i j => (hh i j).1,?_⟩
  intro i j hi hj
  have z : rows (u^2) c (0,t) i j = 0 := center_zero e n hε hb c hw v E ha D i j hi hj
  simpa only [z,sub_zero,abs_of_pos hr] using (hh i j).2

end Twisted.Metric10.PolarRows
end

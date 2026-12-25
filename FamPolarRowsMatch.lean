import FamPolarRowsMatrix
/- The model is exactly the derivative of covariant curvature in the
physical affine chart, with no limiting or formal jet hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open Schedule.Spin
open CoreRow (Axes)

variable {u ρ B ε b : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart)
include e hε hb

lemma exact_model {x v y : X} {r : ℝ} {E : J} (hy : y = x + r • v)
    (hd : chartDepth c y < First9.width)
    (he : jet (e.background n ε b) c y = jet (conn (u^2) (amplitude n)) c y + r • E) :
    model (u^2) c (r,(amplitude n,x),v,E) =
      H (e.background n ε b) (e.first n) c y := by
  obtain ⟨h₁,h₂⟩ := germ_jets (PolarFirst.tang_germ e n c hd)
  funext i j k l
  rw [derivative_formula (e.background_metric n hε hb).variation (e.variation n),he,h₁,h₂,hy]
  rfl

lemma center_model {x : X} (hw : Atlas.w x=0) (v : X) (E : J) :
    model (u^2) c (0,(amplitude n,x),v,E) =
      CoreRow.changeR (e.background n ε b) (e.first n) c x := by
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets (sq_pos_of_pos Y.hu) (e.diffeo n).2 he
      (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb c hw
  have hd : chartDepth c x < First9.width := by
    rw [chartDepth_zero c hw]; exact First9.width_spec.1
  have ht : jet (e.background n ε b) c x = jet (conn (u^2) (amplitude n)) c x + (0:ℝ) • E := by
    rw [zero_smul,add_zero]
    exact Prod.ext hg.matrices.1 hg.matrices.2.1
  rw [exact_model e n hε hb c (v:=v) (by simp) hd ht]
  funext i j k l
  exact ((CoreRow.chosen e n hε hb c hw).R_derivative i j k l).deriv

lemma center_zero {x : X} (hw : Atlas.w x=0) (v : X) (E : J)
    {A : Axes} (ha : CompatibleAxes A) (D : Axes)
    (i j : Weighted.Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    rows (u^2) c (0,((amplitude n,x),v,E),A,D) i j = 0 := by
  simp only [rows,axesPath,zero_smul,add_zero,center_model e n hε hb c hw]
  exact mixed_zero (CoreRow.chosen e n hε hb c hw).change_odd ha i j hi hj

end Twisted.Metric10.PolarRows
end

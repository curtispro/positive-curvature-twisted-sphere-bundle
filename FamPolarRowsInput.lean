import FamPolarRowsScale
/- Uniform compact input set and weighted first derivatives of all
physical variables, including the shrinking radial cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open FamCollar (χ)
open Twisted.Profile (dot)
open TiltBound (Valid)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

lemma basis_norm (i : I4) : ‖Atlas.e i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [Atlas.e]
  split <;> norm_num

lemma cutoff_diff_bound (he : Valid ε) (hb : 0 < b) (hw : Atlas.w x ≠ 0)
    (i : I4) :
    chartDepth c x * |partialD i (χ ε b ∘ chartDepth c) x| ≤
      |partialD i (chartDepth c) x| := by
  have hr := (depth_reg c hw).1
  have hv := he.2 b (chartDepth c x) hb hr
  have hu : |chartDepth c x * deriv (χ ε b) (chartDepth c x)| ≤ 1 :=
    (abs_of_nonneg hv.increasing).le.trans (hv.slow.trans (by norm_num))
  have hd := ((FamCollar.χ_smooth he.1 hb).differentiable (by simp) (chartDepth c x)).hasDerivAt
  have hz := hd.comp_hasFDerivAt x (depth_diff (c:=c) hw).hasFDerivAt
  have h : partialD i (χ ε b ∘ chartDepth c) x =
      partialD i (chartDepth c) x * deriv (χ ε b) (chartDepth c x) := by
    rw [partialD,hz.fderiv]
    exact mul_comm _ _
  rw [h,mul_comm (partialD _ _ _),abs_mul,← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) (by rwa [abs_mul,abs_of_pos hr] at hu)

lemma inputs_ball (he : Valid ε) (hb : 0 < b) (hs : Slow G) (ht : Ends A G)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ ball) (hw : Atlas.w x ≠ 0) :
    inputs G A ε b c x ∈ Metric.closedBall (0:Args) 1 := by
  have hv := he.2 b _ hb (depth_reg c hw).1
  have ha : |angle G A c.2 (labelValue c x)| ≤ 1 := angle_abs ht hs _ (label c x hw)
  have hl : ‖labelValue c x‖ ≤ 1 := label_le (label c x hw)
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  simp only [inputs,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_of_nonneg hp.1,abs_of_nonneg hv.nonneg]
  exact ⟨hx,hp.2,ha,hl,hv.upper⟩

theorem inputs_bound :
    ∃ R : ℝ, 1 ≤ R ∧
    ∀ {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label},
    SmoothInverse A → Ends A G → Slow G → Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x ≤ 1 →
      DifferentiableAt ℝ (inputs G A ε b c) x ∧ ∀ i,
      |partialD i (chartDepth c) x| ≤ R ∧
      chartDepth c x * ‖fderiv ℝ (inputs G A ε b c) x (Atlas.e i)‖ ≤ R := by
  obtain ⟨R,hR,h⟩ := depth_bound
  refine ⟨R,hR,?_⟩
  intro a p ε b G A hi ht hs he hb c x hx hw hr
  have hp := (labelValue_smooth c hw).differentiableAt (by simp)
  have ht' := ((angle_smooth G hi c.2).differentiable (by simp) _).comp x hp
  have hc := ((FamCollar.χ_smooth he.1 hb).differentiable (by simp) _).comp x
    (depth_diff (c:=c) hw)
  have hu := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk
    (ht'.hasFDerivAt.prodMk (hp.hasFDerivAt.prodMk hc.hasFDerivAt)))
  refine ⟨hu.differentiableAt,?_⟩
  intro i
  obtain ⟨hd,hl⟩ := h c x hx hw i
  have ha := (depth_reg c hw).1
  have hw' := angle_path hi ht hs c.2 (label_path (c:=c) hw (Atlas.e i)).1
    (label_path (c:=c) hw (Atlas.e i)).2
  have hθ : chartDepth c x * |partialD i (angle G A c.2 ∘ labelValue c) x| ≤ R := by
    rw [partialD,fderiv_comp _ ((angle_smooth G hi _).differentiable (by simp) _) hp,
      ContinuousLinearMap.comp_apply]
    simpa only [zero_smul,add_zero] using (mul_le_mul_of_nonneg_left hw' ha.le).trans hl
  have hb' := (cutoff_diff_bound (c:=c) he hb hw i).trans hd
  have hi' := (mul_le_of_le_one_right ha.le (basis_norm i)).trans (hr.trans hR)
  have hz : 0 ≤ R := zero_le_one.trans hR
  refine ⟨hd,?_⟩
  rw [show fderiv ℝ (inputs G A ε b c) x = _ from hu.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.zero_apply,Prod.norm_def,Real.norm_eq_abs,norm_zero,
    mul_max_of_nonneg _ _ ha.le,max_le_iff,mul_zero]
  exact ⟨hi',hz,hθ,hl,hb'⟩

end Twisted.Metric10.PolarRows
end

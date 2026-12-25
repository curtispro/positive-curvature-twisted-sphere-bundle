import FamPolarRowsAngle
/- Weighted derivatives of the spin label. The nonsingular product is
the depth times the unit spinor and is smooth across the core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

abbrev ball := Metric.closedBall (0:X) 1

lemma depth_diff {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) :
    DifferentiableAt ℝ (chartDepth c) x :=
  (RoundAtlas.r_diff c hw).arctan.const_mul 2

lemma ray_formula {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    fderiv ℝ (ray c) x v = chartDepth c x • fderiv ℝ (labelValue c) x v +
      fderiv ℝ (chartDepth c) x v • labelValue c x ∧
    fderiv ℝ (chartDepth c) x v = σ₀ (labelValue c x) (fderiv ℝ (ray c) x v) := by
  have h : fderiv ℝ (ray c) x v = chartDepth c x • fderiv ℝ (labelValue c) x v +
      fderiv ℝ (chartDepth c) x v • labelValue c x := by
    rw [funext (ray_eq c),((depth_diff (c:=c) hw).hasFDerivAt.fun_smul
      ((labelValue_smooth c hw).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  obtain ⟨hp,hl⟩ := label_path (c:=c) hw v
  have ht : σ₀ (labelValue c x) (fderiv ℝ (labelValue c) x v) = 0 := by
    have hz := σ₀_tangent hp (hl.mono fun _ he => by
      obtain ⟨q,hq⟩ := he;rw [hq];exact σ₀_unit q)
    simpa only [zero_smul,add_zero] using hz
  have hu : σ₀ (labelValue c x) (labelValue c x) = 1 := σ₀_unit (label c x hw)
  refine ⟨h,?_⟩
  rw [h]
  linear_combination (norm := (simp [σ₀]; ring))
    -(chartDepth c x)*ht - (fderiv ℝ (chartDepth c) x v)*hu

lemma unit_frame_ray :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c : Chart, ∀ x ∈ ball, ∀ i : I4,
      ‖fderiv ℝ (ray c) x (Atlas.e i)‖ ≤ R ∧
      ∀ q ∈ ball, |σ₀ q (fderiv ℝ (ray c) x (Atlas.e i))| ≤ R := by
  let F := fun t : X × X => fun c : Chart => fun i : I4 =>
    (fderiv ℝ (ray c) t.1 (Atlas.e i),σ₀ t.2 (fderiv ℝ (ray c) t.1 (Atlas.e i)))
  have hh : Continuous F := by
    apply continuous_pi;intro c
    apply continuous_pi;intro i
    have h : Continuous (fun t : X × X => fderiv ℝ (ray c) t.1 (Atlas.e i)) :=
      (((ray_smooth c).fderiv_right (m:=∞) (by simp)).continuous.comp continuous_fst).clm_apply
        continuous_const
    exact h.prodMk (by unfold σ₀;fun_prop)
  have hb : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨R,hR⟩ := (hb.prod hb).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro c x hx i
  have he (q : X) (hq : q ∈ ball) :
      ‖fderiv ℝ (ray c) x (Atlas.e i)‖ ≤ max 1 R ∧
      |σ₀ q (fderiv ℝ (ray c) x (Atlas.e i))| ≤ max 1 R := by
    have ha := (norm_le_pi_norm (F (x,q) c) i).trans
      ((norm_le_pi_norm (F (x,q)) c).trans ((hR (x,q) ⟨hx,hq⟩).trans (le_max_right 1 R)))
    simpa only [F,Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ha
  exact ⟨(he x hx).1,fun q hq => (he q hq).2⟩

lemma depth_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → ∀ i : I4,
      |partialD i (chartDepth c) x| ≤ R ∧
      chartDepth c x * ‖fderiv ℝ (labelValue c) x (Atlas.e i)‖ ≤ R := by
  obtain ⟨D,hD,h⟩ := unit_frame_ray
  refine ⟨D+D,by linarith,?_⟩
  intro c x hx hw i
  obtain ⟨ha,hb⟩ := h c x hx i
  obtain ⟨hr,hd⟩ := ray_formula (c:=c) hw (Atlas.e i)
  have hl : ‖labelValue c x‖ ≤ 1 := label_le (label c x hw)
  have he : |fderiv ℝ (chartDepth c) x (Atlas.e i)| ≤ D := by
    rw [hd]; exact hb _ (by rwa [Metric.mem_closedBall,dist_zero_right])
  refine ⟨he.trans (by linarith),?_⟩
  have hu : ‖fderiv ℝ (chartDepth c) x (Atlas.e i) • labelValue c x‖ ≤ D := by
    rw [norm_smul,Real.norm_eq_abs];exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans he
  have hi := (norm_sub_le (fderiv ℝ (ray c) x (Atlas.e i))
    (fderiv ℝ (chartDepth c) x (Atlas.e i) • labelValue c x)).trans (add_le_add ha hu)
  rw [hr,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (depth_reg c hw).1] at hi
  exact hi

end Twisted.Metric10.PolarRows
end

import FamPolarRowsFormula
/- Uniform estimates on a fixed compact parameter set at zero radius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_bound {K : Set E} (hK : IsCompact K) (f : ℝ × E → F)
    (hf : ∀ y ∈ K, ContDiffAt ℝ 1 f (0,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ r : ℝ, |r| < δ →
      ‖f (r,y)‖ ≤ C ∧ ‖f (r,y) - f (0,y)‖ ≤ C * |r| := by
  let q := fun z : ℝ × E => (f z, fderiv ℝ f z)
  have hq (y : E) (hy : y ∈ K) : ContinuousAt q (0,y) :=
    ((hf y hy).continuousAt).prodMk (((hf y hy).fderiv_right (m:=0) (by simp)).continuousAt)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (f:=fun y => q (0,y)) fun y hy => ((hq y hy).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let C := max D 0 + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ K,
      DifferentiableAt ℝ f (s,y) ∧ ‖q (s,y)‖ ≤ C := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have h : ‖q (0,y)‖ < C := (hD y hy).trans_lt
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    filter_upwards [(hf y hy).eventually (by simp),
      (hq y hy).norm.eventually (gt_mem_nhds h)] with z hz h'
    exact ⟨hz.differentiableAt le_rfl,h'.le⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hu
  refine ⟨C,hc,δ,hδ,?_⟩
  intro y hy r hr
  let P := fun s : ℝ => (s,y)
  have ha (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      DifferentiableAt ℝ f (P s) ∧ ‖f (P s)‖ ≤ C ∧ ‖fderiv ℝ f (P s)‖ ≤ C :=
    ⟨(h hs y hy).1, (show max ‖f (P s)‖ ‖fderiv ℝ f (P s)‖ ≤ C from (h hs y hy).2) |>
      max_le_iff.mp⟩
  have h₀ := Metric.mem_ball_self hδ
    (x:=(0:ℝ))
  have hr' : r ∈ Metric.ball (0:ℝ) δ := by simpa [Metric.mem_ball] using hr
  refine ⟨(ha r hr').2.1,?_⟩
  have hd (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      HasDerivWithinAt (f ∘ P) (fderiv ℝ f (P s) (1,0)) (Metric.ball (0:ℝ) δ) s :=
    (((ha s hs).1.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      ‖fderiv ℝ f (P s) (1,0)‖ ≤ C := by
    apply le_trans ((fderiv ℝ f (P s)).le_opNorm (1,0))
    simpa [Prod.norm_def] using (ha s hs).2.2
  simpa [P] using (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb h₀ hr'

lemma partial_smooth {f : ℝ × E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (0,x)) :
    ContDiffAt ℝ 1 (fun z => deriv (fun s => f (s,z)) 0) x := by
  let P : E → ℝ × E := fun z => (0,z)
  have hp : ContDiffAt ℝ 1 P x := contDiffAt_const.prodMk contDiffAt_id
  have h := ((hf.fderiv_right (m:=1) (by norm_num)).comp x hp).clm_apply
    (contDiffAt_const (c:=(1,(0:E))))
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hf.eventually (by simp))] with z hz
  have hd := (hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z))
  exact hd.deriv

end Twisted.Metric10.PolarRows
end

import FamPolarRowsActual
/- Affine projection and comparison of its distance with chart depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreBack (lam norm2)
def foot (x : X) := pack (Atlas.z x) 0

lemma foot_zero (x : X) : Atlas.w (foot x) = 0 := by simp [foot,pack_w]
lemma foot_ball {x : X} (hx : x ∈ ball) : foot x ∈ ball := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · change ‖(0:ℝ)‖ ≤ 1;norm_num
  · change ‖(0:ℝ)‖ ≤ 1;norm_num

lemma depth_to_radius (c : Chart) (x : X) :
    chartDepth c x * invDepth c x = Real.sqrt (fiberSquare c x) := by
  have h := fiberSquare_nonneg c x
  have he : chartDepth c x = Real.sqrt (fiberSquare c x) *
      (2*atanFactor (fiberSquare c x)) := by
    rw [chartDepth,arctan_factor,Real.sq_sqrt h];ring
  rw [he,invDepth,mul_inv_cancel_right₀ (atan_pos c x).ne']

lemma foot_dist (c : Chart) (x : X) :
    ‖x - foot x‖ ≤ invDepth c x / lam c x * chartDepth c x := by
  have hp := CoreBack.lam_pos c x
  have he : invDepth c x / lam c x * chartDepth c x = Real.sqrt (norm2 x) := by
    rw [div_mul_eq_mul_div,mul_comm (invDepth _ _),depth_to_radius,CoreBack.square_eq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_div_cancel_left₀ _ hp.ne']
  have hb : 0 ≤ norm2 x := by unfold norm2;positivity
  rw [he,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  fin_cases i
  · simpa [foot,pack,Atlas.z] using Real.sqrt_nonneg (norm2 x)
  · simpa [foot,pack,Atlas.z] using Real.sqrt_nonneg (norm2 x)
  · change ‖x 2 - (0:ℝ)‖ ≤ _
    rw [sub_zero,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hb,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · change ‖x 3 - (0:ℝ)‖ ≤ _
    rw [sub_zero,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hb,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem projection_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ c : Chart, ∀ x ∈ ball, ‖x - foot x‖ ≤ M*chartDepth c x := by
  let f := fun x : X => fun c : Chart => invDepth c x / lam c x
  have hh : Continuous f := continuous_pi fun c => (invDepth_smooth c).continuous.div
    (CoreBack.lam_smooth c).continuous fun y => (CoreBack.lam_pos c y).ne'
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro c x hx
  have hc := (norm_le_pi_norm (f x) c).trans (hM x hx)
  rw [Real.norm_eq_abs] at hc
  exact (foot_dist c x).trans (mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans hc).trans (le_max_right _ _)) (by unfold chartDepth; positivity))

end Twisted.Metric10.PolarRows
end

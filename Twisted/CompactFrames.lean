import Twisted.StandardBridge

/-!
# Compact sets of orthonormal two-frames

Over a closed coordinate ball, minimize the metric on the product with
the fixed coordinate unit sphere. The positive minimum bounds the
coordinate norm of every metric unit vector uniformly in the base point.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

abbrev Triple := X × X × X

def unitFrames (g : Tensor) (c : Chart) : Set Triple :=
  {x | x.1 ∈ Metric.closedBall (0 : X) 1 ∧
    eval g c x.1 x.2.1 x.2.1 = 1 ∧ eval g c x.1 x.2.2 x.2.2 = 1 ∧
    eval g c x.1 x.2.1 x.2.2 = 0}

/-- If all minors vanished, then uᵢ v = vᵢ u. Pairing with u on
the left would force every vᵢ to vanish. -/
theorem unitFrames_independent {g : Tensor} {c : Chart} {x : Triple}
    (hx : x ∈ unitFrames g c) :
    ∃ i j : I4, x.2.1 i * x.2.2 j ≠ x.2.1 j * x.2.2 i := by
  obtain ⟨_,hu,hv,huv⟩ := hx
  rw [← coordinateForm_eval] at hu hv huv
  by_contra! h
  have hz : x.2.2 = 0 := by
    funext i
    have he : x.2.1 i • x.2.2 = x.2.2 i • x.2.1 := by
      funext j
      change x.2.1 i * x.2.2 j = x.2.2 i * x.2.1 j
      rw [h i j,mul_comm]
    have he' := congrArg (coordinateForm g c x.1 x.2.1) he
    simpa only [map_smul,hu,huv,smul_eq_mul,mul_zero,mul_one] using he'.symm
  rw [hz,map_zero] at hv
  exact zero_ne_one hv

def unitFrame (g : Tensor) (c : Chart) (x : Triple) (hx : x ∈ unitFrames g c) : Frame :=
  ⟨c,x.1,x.2.1,x.2.2,unitFrames_independent hx⟩

theorem gram_unitFrame (g : Tensor) (c : Chart) (x : Triple) (hx : x ∈ unitFrames g c) :
    gram g (unitFrame g c x hx) = 1 := by
  simp [gram,unitFrame,hx.2.1,hx.2.2.1,hx.2.2.2]

variable {g inv : Tensor}

theorem IsMetric.closed_unitFrames (hg : IsMetric g inv) (c : Chart) :
    IsClosed (unitFrames g c) := by
  have hu : Continuous (fun x : Triple => x.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun x : Triple => x.2.2) := continuous_snd.comp continuous_snd
  have hB : Continuous (fun x : Triple => coordinateForm g c x.1) :=
    (hg.coordinateForm_smooth c).continuous.comp continuous_fst
  simp only [unitFrames, ← coordinateForm_eval, Set.setOf_and]
  exact (Metric.isClosed_closedBall.preimage continuous_fst).inter
    ((isClosed_eq ((hB.clm_apply hu).clm_apply hu) continuous_const).inter
      ((isClosed_eq ((hB.clm_apply hv).clm_apply hv) continuous_const).inter
        (isClosed_eq ((hB.clm_apply hu).clm_apply hv) continuous_const)))

theorem IsMetric.uniform_unit_lower (hg : IsMetric g inv) (c : Chart) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ Metric.closedBall (0 : X) 1,
      ∀ u ∈ Metric.sphere (0 : X) 1, m ≤ eval g c p u u := by
  have hK := (isCompact_closedBall (0 : X) 1).prod (isCompact_sphere (0 : X) 1)
  have hn : (Metric.closedBall (0 : X) 1 ×ˢ Metric.sphere (0 : X) 1).Nonempty :=
    ⟨(0,1), by simp⟩
  have hc : Continuous (fun x : X × X => eval g c x.1 x.2 x.2) := by
    simp only [← coordinateForm_eval]
    exact (((hg.coordinateForm_smooth c).continuous.comp continuous_fst).clm_apply
      continuous_snd).clm_apply continuous_snd
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hc.continuousOn
  have hu0 : x.2 ≠ 0 := by
    have hs : x.2 ∈ Metric.sphere (0 : X) 1 := hx.2
    intro h
    simp [h] at hs
  refine ⟨eval g c x.1 x.2 x.2, hg.definite c x.1 x.2 hu0, ?_⟩
  intro p hp u hu
  exact hmin (a := (p,u)) ⟨hp,hu⟩

private theorem eval_rescaled (g : Tensor) (c : Chart) (p v : X) (r : ℝ) :
    eval g c p (r • v) (r • v) = r * (r * eval g c p v v) := by
  simp only [← coordinateForm_eval, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem norm_bound (r m : ℝ) (hr : 0 < r) (hm : 0 < m)
    (h : m ≤ r⁻¹ * (r⁻¹ * 1)) : r ≤ Real.sqrt (1 / m) := by
  rw [Real.le_sqrt hr.le (by positivity),le_div_iff₀ hm]
  calc
    _ ≤ r ^ 2 * (r⁻¹ * (r⁻¹ * 1)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 := by field_simp

theorem IsMetric.bound_unit_vectors (hg : IsMetric g inv) (c : Chart) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ Metric.closedBall (0 : X) 1,
      ∀ v, eval g c p v v = 1 → v ∈ Metric.closedBall (0 : X) R := by
  obtain ⟨m,hm,hlo⟩ := hg.uniform_unit_lower c
  refine ⟨Real.sqrt (1 / m), by positivity, ?_⟩
  intro p hp v hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [eval] at hv
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv0
  have h := hlo p hp _ hs
  rw [eval_rescaled,hv] at h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_bound _ _ (norm_pos_iff.mpr hv0) hm h

theorem IsMetric.compact_unitFrames (hg : IsMetric g inv) (c : Chart) :
    IsCompact (unitFrames g c) := by
  obtain ⟨R,_,hR⟩ := hg.bound_unit_vectors c
  have hB := isCompact_closedBall (0 : X) R
  apply ((isCompact_closedBall (0 : X) 1).prod (hB.prod hB)).of_isClosed_subset
    (hg.closed_unitFrames c)
  intro x hx
  exact ⟨hx.1,hR _ hx.1 _ hx.2.1,hR _ hx.1 _ hx.2.2.1⟩

end Twisted.Atlas
end

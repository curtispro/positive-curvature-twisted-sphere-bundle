import FamCoreRowJoint
/- A common bound independent of the return index and both flattening
   parameters. The inverse coframe is bounded by the round background. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


lemma round_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
      ∀ v, eval RoundAtlas.extended c x v v ≤ 1 → ‖v‖ ≤ R := by
  choose m hm hl using RoundAtlas.metric.uniform_unit_lower
  let f (c : Chart) := Real.sqrt (1/m c)
  have hp (c : Chart) : 0 < f c := Real.sqrt_pos.mpr (one_div_pos.mpr (hm c))
  have hb (c : Chart) : f c ≤ ∑ d, f d :=
    Finset.single_le_sum (f:=f) (fun i _ => (hp i).le) (Finset.mem_univ c)
  refine ⟨_,(hp (false,false)).trans_le (hb _),?_⟩
  intro c x hx v hv
  apply le_trans _ (hb c)
  by_cases hz : v=0
  · simpa only [hz,norm_zero] using (hp c).le
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℝ) hz
  have h := hl c x hx _ hs
  have he (r : ℝ) :
      eval RoundAtlas.extended c x (r • v) (r • v) =
        r * (r * eval RoundAtlas.extended c x v v) := by
    simp only [← coordinateForm_eval,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [he] at h
  have hm' := hm c
  have vv := norm_pos_iff.mpr hz
  rw [show f c = Real.sqrt (1/m c) from rfl,Real.le_sqrt vv.le (by positivity),le_div_iff₀ hm']
  calc
    _ ≤ ‖v‖^2 * (‖v‖⁻¹ * (‖v‖⁻¹ * eval RoundAtlas.extended c x v v)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = eval RoundAtlas.extended c x v v := by field_simp
    _ ≤ 1 := hv

lemma amplitude_unit (n : ℕ) : amplitude n ∈ Set.Icc (0:ℝ) 1 := by
  have h : 1 ≤ (order n:ℝ) := by linarith [large n]
  have he : 0 < (order n:ℝ) := by linarith
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨zero_le_one,
    (div_le_iff₀ he).mpr (by simpa using h)⟩⟩

lemma uniform (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Chart) (x : X), x ∈ Metric.closedBall (0:X) 1 →
      ∀ (n : ℕ) (V : Axes), (∀ i, eval RoundAtlas.extended c x (V i) (V i) ≤ 1) →
      ∀ i j, |entries a c ((amplitude n,x),V) i j| ≤ C := by
  obtain ⟨R,hR,hb⟩ := round_bound
  have hk := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_closedBall (0:X) 1)).prod (isCompact_closedBall (0:Axes) R)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (entries_joint ha).continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro c x hx n V hv i j
  have hV : V ∈ Metric.closedBall (0:Axes) R := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR.le]
    exact fun l => hb c x hx (V l) (hv l)
  have hn := (hC ((amplitude n,x),V) ⟨⟨amplitude_unit n,hx⟩,hV⟩).trans (le_max_right 0 C)
  have hs := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp hn
  have hu := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp (hs c)
  have ht := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp (hu i)
  simpa only [Real.norm_eq_abs] using ht j

end Twisted.Metric10.CoreRow
end

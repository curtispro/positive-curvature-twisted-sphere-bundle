import Twisted.Overlap
import Twisted.Standard

/-!
# Openness of the metric condition for two fixed smooth variations

Use bounded representatives in the four charts and unit tangent vectors
in the coordinate norms. The tensor transformation law transfers positivity
to all representatives. The inverse comes from the positive definite matrix.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

open Filter Topology

/-- A smooth symmetric tensor, without any positivity requirement. -/
structure Variation (k : Tensor) : Prop where
  smooth : ∀ c i j, ∀ n : ℕ, ContDiff ℝ n (fun p : X => k c p i j)
  symmetry : ∀ c p i j, k c p i j = k c p j i
  transition : Compatible k

theorem IsMetric.variation {g h : Tensor} (hg : IsMetric g h) : Variation g :=
  ⟨hg.smooth, hg.symmetry, hg.transition⟩

theorem eval_family (g h k : Tensor) (s : ℝ) (c : Chart) (p u v : X) :
    eval (family g h k s) c p u v = eval g c p u v + s * eval h c p u v +
      s ^ 2 * eval k c p u v := by
  unfold eval family
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem Variation.family_tensor {g h k : Tensor}
    (h₀ : Variation g) (h₁ : Variation h) (h₂ : Variation k) (s : ℝ) :
    Variation (family g h k s) := by
  constructor
  · intro c i j n
    exact ((h₀.smooth c i j n).add (contDiff_const.mul (h₁.smooth c i j n))).add
      (contDiff_const.mul (h₂.smooth c i j n))
  · intro c p i j
    unfold family
    rw [h₀.symmetry c p i j, h₁.symmetry c p i j, h₂.symmetry c p i j]
  · constructor
    · intro a b p hz u v
      rw [eval_family, eval_family, h₀.transition.1 a b p hz u v,
        h₁.transition.1 a b p hz u v, h₂.transition.1 a b p hz u v]
    · intro a b p hw u v
      rw [eval_family, eval_family, h₀.transition.2 a b p hw u v,
        h₁.transition.2 a b p hw u v, h₂.transition.2 a b p hw u v]

theorem Variation.toMetric {g : Tensor} (h : Variation g)
    (hp : ∀ c p u, u ≠ 0 → 0 < eval g c p u u) :
    IsMetric g (inverseField g) := by
  refine ⟨h.smooth, h.symmetry, hp, h.transition, ?_⟩
  intro c p i j
  have hpd : (matrixAt g c p).PosDef := by
    constructor
    · unfold Matrix.IsHermitian
      apply Matrix.ext
      intro a b
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact h.symmetry c p b a
    · intro u hu
      have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
          eval g c p u u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
        unfold eval
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro b _
        change u a * (g c p a b * u b) = g c p a b * u a * u b
        ring
      rw [he]
      exact hp c p u hu
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  have he := congrArg (fun A : Matrix I4 I4 ℝ => A i j) hi
  change (matrixAt g c p * (matrixAt g c p)⁻¹) i j = (1 : Matrix I4 I4 ℝ) i j at he
  rw [Matrix.mul_apply, Matrix.one_apply] at he
  exact he

theorem Variation.continuous_eval {g : Tensor} (h : Variation g) (c : Chart) :
    Continuous (fun x : X × X => eval g c x.1 x.2 x.2) := by
  unfold eval
  refine continuous_finset_sum _ ?_
  intro i _
  refine continuous_finset_sum _ ?_
  intro j _
  exact (((h.smooth c i j 0).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).mul ((continuous_apply j).comp continuous_snd)

set_option maxHeartbeats 2000000 in
private theorem metric_chart_tube {g inv h k : Tensor}
    (h₀ : IsMetric g inv) (h₁ : Variation h) (h₂ : Variation k) (c : Chart) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ Metric.closedBall (0 : X) 1, ∀ u ∈ Metric.sphere (0 : X) 1,
      0 < eval (family g h k s) c p u u := by
  let W := {x : ℝ × X × X | 0 < eval (family g h k x.1) c x.2.1 x.2.2 x.2.2}
  have ho : IsOpen W := by
    unfold W
    simp only [eval_family]
    refine isOpen_lt continuous_const ?_
    exact ((h₀.variation.continuous_eval c).comp continuous_snd |>.add
      (continuous_fst.mul ((h₁.continuous_eval c).comp continuous_snd))).add
      ((continuous_fst.pow 2).mul ((h₂.continuous_eval c).comp continuous_snd))
  let K := Metric.closedBall (0 : X) 1 ×ˢ Metric.sphere (0 : X) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,p,u⟩ ⟨hs, _, hu⟩
    change s = 0 at hs
    subst s
    have hn : u ≠ 0 := by
      intro e
      change u ∈ Metric.sphere (0 : X) 1 at hu
      simp [e] at hu
    change 0 < eval (family g h k 0) c p u u
    simpa only [eval_family, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero] using
      h₀.definite c p u hn
  obtain ⟨U,V,hU,_,h0,hK,ht⟩ := generalized_tube_lemma isCompact_singleton hc ho hsub
  filter_upwards [hU.mem_nhds (h0 (Set.mem_singleton 0))]
  intro s hs p hp u hu
  exact ht (show (s,p,u) ∈ U ×ˢ V from ⟨hs, hK ⟨hp, hu⟩⟩)

theorem Compatible.positive_of_unit {g : Tensor} (hg : Compatible g)
    (hp : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 →
      ∀ u ∈ Metric.sphere (0 : X) 1, 0 < eval g c p u u) :
    ∀ c p u, u ≠ 0 → 0 < eval g c p u u := by
  intro c p u hu
  obtain ⟨d, q, h, hq⟩ := bounded_representative c p
  obtain ⟨ho, rfl⟩ := samePoint_iff_change.mp h
  rw [hg.on_overlap ho]
  let v := fderiv ℝ (chartChange c d) p u
  have hv : v ≠ 0 := by
    intro hzero
    exact hu ((chartChange_derivative_bijective ho).1 (hzero.trans (map_zero _).symm))
  let a : ℝ := ‖v‖⁻¹
  have hn : a • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have hpos := hp d _ hq _ hn
  have he : eval g d (chartChange c d p) (a • v) (a • v) =
      a ^ 2 * eval g d (chartChange c d p) v v := by
    unfold eval
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [he] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg a)

/-- A uniform two-sided time interval works for the entire twisted bundle. -/
theorem IsMetric.open_family {g inv h k : Tensor}
    (h₀ : IsMetric g inv) (h₁ : Variation h) (h₂ : Variation k) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, |s| < radius →
      IsMetric (family g h k s) (inverseField (family g h k s)) := by
  have hall : ∀ᶠ s : ℝ in 𝓝 0, ∀ c p, p ∈ Metric.closedBall (0 : X) 1 →
      ∀ u ∈ Metric.sphere (0 : X) 1, 0 < eval (family g h k s) c p u u :=
    eventually_all.mpr (metric_chart_tube h₀ h₁ h₂)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨r, hr, ?_⟩
  intro s hs
  have ht := h₀.variation.family_tensor h₁ h₂ s
  have hm : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hs
  exact ht.toMetric (ht.transition.positive_of_unit (hb hm))

end Twisted.Atlas
end

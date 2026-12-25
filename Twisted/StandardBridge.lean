import Twisted.Standard
import Twisted.Intrinsic
import Twisted.Construction

/-! Conversion to the Mathlib predicates in StandardTarget. -/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

theorem IsMetric.inverse_eq {g h : Tensor} (hg : IsMetric g h) :
    inverseField g = h := by
  funext c p i j
  have hr : matrixAt g c p * matrixAt h c p = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hg.inverse c p a b
  unfold inverseField
  rw [Matrix.inv_eq_right_inv hr]
  rfl

theorem IsMetric.posDef {g h : Tensor} (hg : IsMetric g h) (c : Chart) (p : X) :
    (matrixAt g c p).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact hg.symmetry c p j i
  · intro u hu
    have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
        eval g c p u u := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      unfold eval
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      change u i * (g c p i j * u j) = g c p i j * u i * u j
      ring
    rw [he]
    exact hg.definite c p u hu

/-- If all minors vanished, the relation with coefficients (vᵢ, −uᵢ)
would imply uᵢ = 0 for every i. -/
theorem minor_of_independent (u v : X) (h : LinearIndependent ℝ ![u, v]) :
    ∃ i j : I4, u i * v j ≠ u j * v i := by
  by_contra hn
  have he : ∀ i j : I4, u i * v j = u j * v i := by
    intro i j
    by_contra hij
    exact hn ⟨i, j, hij⟩
  have hu : u ≠ 0 := LinearIndependent.ne_zero (0 : Fin 2) h
  apply hu
  funext i
  let a : Fin 2 → ℝ := ![v i, -(u i)]
  have hz : (∑ k : Fin 2, a k • (![u, v] k)) = (0 : X) := by
    rw [Fin.sum_univ_two]
    funext j
    change v i * u j + -(u i) * v j = 0
    rw [neg_mul, he i j, mul_comm (v i)]
    exact add_neg_cancel _
  have hi : -(u i) = 0 := Fintype.linearIndependent_iff.mp h a hz 1
  exact neg_eq_zero.mp hi

theorem standard_of_atlas (ht : Target) : StandardTarget := by
  obtain ⟨g, h, hg, hp⟩ := ht
  refine ⟨g, ?_, hg.transition, hg.posDef, ?_⟩
  · intro c i j
    exact contDiff_infty.mpr (hg.smooth c i j)
  · intro c p u v hi
    rw [hg.inverse_eq]
    exact hp ⟨c, p, u, v, minor_of_independent u v hi⟩

end Twisted.Atlas

namespace Twisted

/-- Conditional only. The release test requires a separate closed proof. -/
theorem standard_of_construction (p : Construction) : Atlas.StandardTarget :=
  Atlas.standard_of_atlas (positive_of_construction p)

/-- The ordinary hypotheses of the reduction, without a single opaque premise. -/
theorem standard_of_estimates (d : Data) (model : Background.Model d)
    (r : Reference) (b : Budget d) (angles : Label → Angular)
    (radial : ReferenceFacts r) (estimates : InputBounds d r b angles)
    (finish : Completion d) : Atlas.StandardTarget :=
  standard_of_construction ⟨d, model, r, b, angles, radial, estimates, finish⟩

/-- Realize the conditional conclusion on the tangent bundle, and
evaluate coordinate curvature on the coefficients of that same metric. -/
theorem intrinsic_of_construction (p : Construction) :
    ∃ G : Atlas.SmoothMetric, ∀ (c : Atlas.Chart) (x u v : Atlas.X), LinearIndependent ℝ ![u,v] →
      0 < Atlas.areaSquared (Atlas.metricCoeffs G) c x u v ∧
      0 < Atlas.sectionalAt (Atlas.metricCoeffs G) (Atlas.inverseField (Atlas.metricCoeffs G))
        c x u v :=
  (standard_of_construction p).intrinsic

end Twisted
end

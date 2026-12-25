import TangentCoordinates

/-! Read the covariant curvature tensor of a smooth Riemannian metric
    on four tangent vectors. Its sectional quotient uses the Gram
    determinant of the intrinsic inner product. The reading is the same
    in every affine chart containing the point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Set Filter Topology
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

variable (G : SmoothMetric)

theorem metricCoeffs_pullback (c : Chart) (p u v : X) :
    G.inner (param c p) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p u)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p v) = eval (metricCoeffs G) c p u v := by
  conv => lhs; rw [← sum_basis u,← sum_basis v]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,metricCoeffs,eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {x : Surface} {c : Chart} (hx : x ∈ (patch c).source)

theorem metricCoeffs_tangent (hx : x ∈ (patch c).source) (u v : Tang x) :
    eval (metricCoeffs G) c (patch c x) (tangentCoordinates hx u) (tangentCoordinates hx v) =
      G.inner x u v := by
  have he (a b : X) : eval (metricCoeffs G) c (patch c x) a b =
      G.inner x ((tangentCoordinates hx).symm a) ((tangentCoordinates hx).symm b) := by
    rw [← metricCoeffs_pullback,tangentCoordinates_symm_apply,tangentCoordinates_symm_apply]
    generalize hp : patch c x = p
    have hq : param c p = x := hp ▸ param_patch hx
    subst x
    rfl
  rw [he,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

/-- Squared area in the actual tangent metric. -/
def tangentGram (x : Surface) (u v : Tang x) : ℝ :=
  G.inner x u u * G.inner x v v - (G.inner x u v)^2

theorem tangentGram_in_chart (hx : x ∈ (patch c).source) (u v : Tang x) :
    tangentGram G x u v =
      areaSquared (metricCoeffs G) c (patch c x) (tangentCoordinates hx u) (tangentCoordinates hx v) := by
  simp only [areaSquared,metricCoeffs_tangent,tangentGram]

/-- Covariant curvature with convention ⟨R(u,v)z,w⟩. Tangent vectors
    have their preferred coordinate representatives in Mathlib. -/
def tangentCurvature (x : Surface) (u v w z : Tang x) : ℝ :=
  let g := metricCoeffs G
  curvLin g x.out.1 x.out.2 u v w z +
    curvQuad g (inverseField g) x.out.1 x.out.2 u v w z

def tangentSectional (x : Surface) (u v : Tang x) : ℝ :=
  tangentCurvature G x u v u v / tangentGram G x u v

variable (hg : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)))
include hg

theorem tangentCurvature_in_chart (hx : x ∈ (patch c).source) (u v w z : Tang x) :
    let g := metricCoeffs G
    let A := tangentCoordinates hx
    tangentCurvature G x u v w z =
      curvLin g c (patch c x) (A u) (A v) (A w) (A z) +
      curvQuad g (inverseField g) c (patch c x) (A u) (A v) (A w) (A z) := by
  obtain ⟨ho,he⟩ := samePoint_iff_change.mp (patch_representative hx)
  have h := curvature_directional_change hg
    (by simpa using contDiffAt_infty.mp (chartChange_smooth ho) 3)
    (hg.transition.preservesForm ho) (chartChange_derivative_bijective ho).2 u v w z
  dsimp only at h ⊢
  rw [he] at h
  exact h

theorem tangentSectional_in_chart (hx : x ∈ (patch c).source) (u v : Tang x) :
    tangentSectional G x u v = sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G))
      c (patch c x) (tangentCoordinates hx u) (tangentCoordinates hx v) := by
  rw [sectionalAt_directional hg,tangentSectional,tangentGram_in_chart G hx,
    tangentCurvature_in_chart G hg hx]

end Twisted.Atlas
end

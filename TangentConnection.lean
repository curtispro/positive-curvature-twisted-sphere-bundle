import TangentUniform
import ConnectionCurvature

/-! Comparison of the intrinsic tangent formulation with the commutator
    of Levi-Civita derivatives. This comparison holds in every affine
    chart and for every choice of symbols satisfying the two defining
    identities of the connection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Set Filter Topology
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

variable (G : SmoothMetric) {x : Surface} {c : Chart}

/-- The curvature operator, computed from the connection and then
    pushed back to the actual tangent space. -/
def tangentRiemann (x : Surface) (u v z : Tang x) : Tang x :=
  let L := tangentCoordinates (x:=x) (c:=x.out.1) (mem_chart_source X x)
  let g := metricCoeffs G
  L.symm (LC.commutator (gammaVec g (inverseField g) x.out.1) (patch x.out.1 x) (L u) (L v) (L z))

theorem tangent_eq_of_inner {a b : Tang x} (he : ∀ w, G.inner x w a = G.inner x w b) : a = b := by
  by_contra h
  have ht := G.pos x (a-b) (sub_ne_zero.mpr h)
  rw [map_sub,he,sub_self] at ht
  exact (lt_irrefl _) ht

variable (hg : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)))
include hg

theorem inner_commutator (hx : x ∈ (patch c).source) {A : LC.Symbols}
    (ha : LC.LeviCivita (metricCoeffs G) c A) (u v w z : Tang x) :
    let L := tangentCoordinates hx
    G.inner x w (L.symm (LC.commutator A (patch c x) (L u) (L v) (L z))) =
      tangentCurvature G x u v w z := by
  dsimp only
  rw [← metricCoeffs_tangent G hx,ContinuousLinearEquiv.apply_symm_apply,
    ← coordinateForm_eval,LC.lower_commutator hg ha,tangentCurvature_in_chart G hg hx]

theorem inner_tangentRiemann (x : Surface) (u v w z : Tang x) :
    G.inner x w (tangentRiemann G x u v z) = tangentCurvature G x u v w z :=
  inner_commutator G hg (c:=x.out.1) (mem_chart_source X x)
    (LC.canonical hg x.out.1) u v w z

theorem tangentRiemann_in_chart (hx : x ∈ (patch c).source) {A : LC.Symbols}
    (ha : LC.LeviCivita (metricCoeffs G) c A) (u v z : Tang x) :
    let L := tangentCoordinates hx
    L (tangentRiemann G x u v z) = LC.commutator A (patch c x) (L u) (L v) (L z) := by
  dsimp only
  apply (tangentCoordinates hx).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply tangent_eq_of_inner G
  intro w
  rw [inner_tangentRiemann G hg,inner_commutator G hg hx ha]

theorem tangentSectional_riemann (x : Surface) (u v : Tang x) :
    tangentSectional G x u v =
      G.inner x u (tangentRiemann G x u v v) /
        (G.inner x u u * G.inner x v v - (G.inner x u v)^2) := by
  rw [inner_tangentRiemann G hg]
  rfl

end Twisted.Atlas

namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- A uniform lower bound for sectional curvature formed from the
    tangent metric and the commutator of its Levi-Civita connection. -/
theorem positiveSectionalCurvature_riemann :
    ∃ (G : SmoothMetric) (m : ℝ), 0 < m ∧
      IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) ∧
      ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (tangentRiemann G x u v v) ∧
        m ≤ G.inner x u (tangentRiemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  obtain ⟨m,hm⟩ := (tangentValues_compact G hg).exists_isLeast (tangentValues_nonempty G hg)
  have hp : 0 < m := by
    obtain ⟨x,u,v,hi,he⟩ := hm.1
    exact (h x u v hi).2.2.trans_eq he
  refine ⟨G,m,hp,hg,?_⟩
  intro x u v hi
  rw [← tangentSectional_riemann G hg,inner_tangentRiemann G hg]
  exact ⟨(h x u v hi).1,(h x u v hi).2.1,hm.2 ⟨x,u,v,hi,rfl⟩⟩

end Twisted
end

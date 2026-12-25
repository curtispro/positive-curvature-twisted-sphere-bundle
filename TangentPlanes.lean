import TangentPositive

/-! The value descends from independent pairs to two-dimensional
    subspaces of the intrinsic tangent space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- A basis change with nonzero determinant preserves the sectional quotient.
    The Gram condition ensures that determinant is nonzero. -/
theorem tangentSectional_mix (G : SmoothMetric)
    (hg : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)))
    (x : Surface) (u v : Tang x) (a b d f : ℝ)
    (hp : 0 < tangentGram G x (a • u + b • v) (d • u + f • v)) :
    tangentSectional G x (a • u + b • v) (d • u + f • v) = tangentSectional G x u v := by
  have hx : x ∈ (patch x.out.1).source := mem_chart_source X x
  let L := tangentCoordinates hx
  have hm (a b : ℝ) : tangentCoordinates hx (a • u + b • v) = frameMix (L u) (L v) a b := by
    rw [map_add,map_smul,map_smul]
    rfl
  have hs := hg.symmetry x.out.1 (patch x.out.1 x)
  rw [tangentGram_in_chart G hx,hm,hm,areaSquared_frameMix hs] at hp
  have hd : a*f-b*d ≠ 0 := by
    intro h
    rw [h] at hp
    norm_num at hp
  rw [tangentSectional_in_chart G hg hx,tangentSectional_in_chart G hg hx,hm,hm,
    sectionalAt_inverse_frameMix hs _ _ hd]

theorem tangentPlane_basis (x : Surface) (P : Submodule ℝ (Tang x))
    (hP : Module.finrank ℝ P = 2) :
    ∃ u ∈ P, ∃ v ∈ P, LinearIndependent ℝ ![u,v] ∧
      ∀ w ∈ P, ∃ a b : ℝ, a • u + b • v = w := by
  letI : Module.Finite ℝ P := Module.finite_of_finrank_eq_succ hP
  let B := Module.finBasisOfFinrankEq ℝ P hP
  refine ⟨B 0,(B 0).property,B 1,(B 1).property,?_,?_⟩
  · have hi := B.linearIndependent.map' P.subtype (LinearMap.ker_eq_bot.mpr P.subtype_injective)
    have he : P.subtype ∘ B = ![(B 0 : Tang x),(B 1 : Tang x)] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hi
    exact hi
  intro w hw
  let y : P := ⟨w,hw⟩
  refine ⟨B.repr y 0,B.repr y 1,?_⟩
  have he := B.sum_repr y
  rw [Fin.sum_univ_two] at he
  exact congrArg P.subtype he

end Twisted.Atlas

namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- Each real tangent two-plane carries a unique strictly positive
    sectional curvature, common to every ordered basis of the plane. -/
theorem positiveSectionalCurvature_planes :
    ∃ G : SmoothMetric, ∀ (x : Surface) (P : Submodule ℝ (TangentSpace 𝓘(ℝ,X) x)),
      Module.finrank ℝ P = 2 →
      ∃! K : ℝ, 0 < K ∧
        ∀ u ∈ P, ∀ v ∈ P, LinearIndependent ℝ ![u,v] → tangentSectional G x u v = K := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  refine ⟨G,?_⟩
  intro x P hP
  obtain ⟨u,hu,v,hv,hi,hs⟩ := tangentPlane_basis x P hP
  refine ⟨tangentSectional G x u v,⟨(h x u v hi).2.2,?_⟩,?_⟩
  · intro w hw z hz hwz
    obtain ⟨a,b,rfl⟩ := hs w hw
    obtain ⟨d,f,rfl⟩ := hs z hz
    exact tangentSectional_mix G hg x u v a b d f (h x _ _ hwz).1
  · intro K hK
    exact (hK.2 u hu v hv hi).symm

end Twisted
end

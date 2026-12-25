import IncidenceAtlas

/-! The quotient atlas is diffeomorphic to the projective incidence locus
with its affine ratio charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence
open Atlas Set Topology Filter
open scoped ContDiff Manifold

local instance : IsManifold 𝓘(ℝ,X) ∞ Surface := surface_smooth
local instance : IsManifold 𝓘(ℝ,X) ∞ BlowUp := blowUp_smooth

theorem affine_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (affine c) := by
  intro p
  rw [← projectivePatch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas
      (show projectivePatch c ∈ atlas X BlowUp from ⟨c,rfl⟩)
  · change p ∈ ((affine_embedding c).toOpenPartialHomeomorph (affine c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem param_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (param c) := by
  intro p
  rw [← patch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)
  · change p ∈ ((param_embedding c).toOpenPartialHomeomorph (param c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem surfaceEquiv_smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ surfaceEquiv := by
  intro x
  obtain ⟨c,p,rfl⟩ : ∃ c p, param c p = x := ⟨x.out.1,x.out.2,x.out_eq⟩
  have hs : param c p ∈ (patch c).source := by
    rw [patch_source]
    exact ⟨p,rfl⟩
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch c) (param c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)) hs
  apply ((affine_smooth c _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(patch c).open_source.mem_nhds hs] with y hy
  rw [patch_source] at hy
  obtain ⟨q,rfl⟩ := hy
  rw [Function.comp_apply,patch_param,surfaceEquiv_param]

theorem surfaceEquiv_symm_smooth :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ surfaceEquiv.symm := by
  intro y
  obtain ⟨c,p,rfl⟩ := affine_cover y
  have hs : affine c p ∈ (projectivePatch c).source := by
    rw [projectivePatch_source]
    exact affine_domain _ _
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (projectivePatch c) (affine c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show projectivePatch c ∈ atlas X BlowUp from ⟨c,rfl⟩)) hs
  apply ((param_smooth c _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(projectivePatch c).open_source.mem_nhds hs] with v hv
  rw [projectivePatch_source,← affine_range] at hv
  obtain ⟨q,rfl⟩ := hv
  rw [Function.comp_apply,projectivePatch_affine,← surfaceEquiv_param,Equiv.symm_apply_apply]

def surfaceDiffeomorph : Surface ≃ₘ⟮𝓘(ℝ,X), 𝓘(ℝ,X)⟯ BlowUp where
  toEquiv := surfaceEquiv
  contMDiff_toFun := surfaceEquiv_smooth
  contMDiff_invFun := surfaceEquiv_symm_smooth

theorem surfaceDiffeomorph_param (c : Chart) (p : X) :
    surfaceDiffeomorph (param c p) = affine c p := rfl

theorem coordinates (c : Chart) (p : X) :
    ratios c (surfaceDiffeomorph (param c p)) = p :=
  ratios_affine _ _

end Twisted.Incidence
end

import SumQuotient

/-! The atlas is the ordinary pair of projective ratio charts on each punctured
piece. Its comparison with the blow-up is smooth in both directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth


def sumPatch (c : Chart) : OpenPartialHomeomorph ConnectedSum X :=
  ((piece_embedding c).toOpenPartialHomeomorph (pieceParam c)).symm

theorem sumPatch_source (c : Chart) : (sumPatch c).source = range (pieceParam c) :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ (piece_embedding c)

theorem sumPatch_symm (c : Chart) : ⇑(sumPatch c).symm = pieceParam c :=
  (piece_embedding c).toOpenPartialHomeomorph_apply (pieceParam c)

theorem sumPatch_param (c : Chart) (p : X) : sumPatch c (pieceParam c p) = p :=
  (piece_embedding c).toOpenPartialHomeomorph_left_inv (pieceParam c)

scoped instance sumCharts : ChartedSpace X ConnectedSum where
  atlas := range sumPatch
  chartAt r := sumPatch (piece_cover r).choose
  mem_chart_source := by
    intro r
    rw [sumPatch_source]
    exact (piece_cover r).choose_spec
  chart_mem_atlas r := ⟨_,rfl⟩

theorem sum_smooth : IsManifold 𝓘(ℝ,X) ∞ ConnectedSum := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
  let s := 𝓘(ℝ,X).symm ⁻¹' ((sumPatch c).symm.trans (sumPatch d)).source ∩
    range 𝓘(ℝ,X)
  have hs : ∀ p ∈ s, overlap c d (radialChart c.2 p) := by
    intro p hp
    have h : (sumPatch c).symm p ∈ (sumPatch d).source := hp.1.2
    rw [sumPatch_symm,sumPatch_source] at h
    obtain ⟨q,hq⟩ := h
    apply domain_overlap
    rw [← collapse_chart,← hq, collapse_chart]
    exact affine_domain _ _
  let F := (radialChart d.2).symm ∘ chartChange c d ∘ radialChart c.2
  have hd : ContDiffOn ℝ ∞ F s := by
    intro p hp
    exact ((radialChart_symm_smooth d.2).contDiffAt.comp p
      ((chartChange_smooth (hs p hp)).comp p (radialChart_smooth c.2).contDiffAt)).contDiffWithinAt
  apply hd.congr
  intro p hp
  change sumPatch d ((sumPatch c).symm p) = F p
  rw [sumPatch_symm]
  have he : pieceParam d (F p) = pieceParam c p := by
    apply collapse_injective
    simp only [collapse_chart,F,Function.comp_apply,Homeomorph.apply_symm_apply]
    exact (affine_same (hs p hp).samePoint).symm
  rw [← he, sumPatch_param]

attribute [local instance] sum_smooth

theorem piece_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (pieceParam c) := by
  intro p
  rw [← sumPatch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas
      (show sumPatch c ∈ atlas X ConnectedSum from ⟨c,rfl⟩)
  · change p ∈ ((piece_embedding c).toOpenPartialHomeomorph (pieceParam c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem sumEquiv_smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ sumEquiv := by
  intro x
  obtain ⟨c,p,rfl⟩ := piece_cover x
  have hs : pieceParam c p ∈ (sumPatch c).source := by
    rw [sumPatch_source]
    exact ⟨p,rfl⟩
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (sumPatch c) (pieceParam c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show sumPatch c ∈ atlas X ConnectedSum from ⟨c,rfl⟩)) hs
  have hf := (affine_smooth c).comp (radialChart_smooth c.2).contMDiff
  apply ((hf _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(sumPatch c).open_source.mem_nhds hs] with y hy
  rw [sumPatch_source] at hy
  obtain ⟨q,rfl⟩ := hy
  rw [Function.comp_apply,sumPatch_param]
  exact collapse_chart c q

theorem sumEquiv_symm_smooth :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ sumEquiv.symm := by
  intro y
  obtain ⟨c,p,rfl⟩ := affine_cover y
  have hs : affine c p ∈ (projectivePatch c).source := by
    rw [projectivePatch_source]
    exact affine_domain _ _
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (projectivePatch c) (affine c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show projectivePatch c ∈ atlas X BlowUp from ⟨c,rfl⟩)) hs
  have hf := (piece_smooth c).comp (radialChart_symm_smooth c.2).contMDiff
  apply ((hf _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(projectivePatch c).open_source.mem_nhds hs] with v hv
  rw [projectivePatch_source,← affine_range] at hv
  obtain ⟨q,rfl⟩ := hv
  rw [Function.comp_apply,projectivePatch_affine]
  exact sum_inverse c q

def connectedSumDiffeomorph : ConnectedSum ≃ₘ⟮𝓘(ℝ,X), 𝓘(ℝ,X)⟯ BlowUp where
  toEquiv := sumEquiv
  contMDiff_toFun := sumEquiv_smooth
  contMDiff_invFun := sumEquiv_symm_smooth

def twistedDiffeomorph : ConnectedSum ≃ₘ⟮𝓘(ℝ,X), 𝓘(ℝ,X)⟯ Surface :=
  connectedSumDiffeomorph.trans surfaceDiffeomorph.symm

end Twisted.Incidence.SumModel
end

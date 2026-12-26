import IncidenceCharts

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Connected sum by radial inversion
Take two projective planes with [0:0:1] removed. In the punctured
affine charts identify v on the first side with v/‖v‖² on the second.
The unit sphere is fixed pointwise and the radial variable is inverted.
-/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth

inductive Seam : Piece ⊕ Piece → Piece ⊕ Piece → Prop where
  | glue (r s : ℂ) (h : r ≠ 0 ∨ s ≠ 0) :
      Seam (.inl (pt r s h)) (.inr (pt (radial r s).1 (radial r s).2 (radial_ne h)))

abbrev ConnectedSum := Quot Seam

def includePiece (b : Bool) (x : Piece) : ConnectedSum :=
  Quot.mk _ (if b then Sum.inl x else Sum.inr x)

def pieceParam (c : Chart) (p : X) : ConnectedSum :=
  includePiece c.2 (pc c.1 p)

theorem pieceParam_continuous (c : Chart) : Continuous (pieceParam c) := by
  rcases c with ⟨a,b⟩
  cases b
  · exact continuous_quot_mk.comp (continuous_inr.comp (pc_embedding a).continuous)
  · exact continuous_quot_mk.comp (continuous_inl.comp (pc_embedding a).continuous)

theorem piece_cover (x : ConnectedSum) : ∃ c p, pieceParam c p = x := by
  refine Quot.inductionOn x ?_
  rintro (x|x)
  · obtain ⟨a,p,rfl⟩ := pc_cover x
    exact ⟨(a,true),p,rfl⟩
  · obtain ⟨a,p,rfl⟩ := pc_cover x
    exact ⟨(a,false),p,rfl⟩

def onUnion : Piece ⊕ Piece → BlowUp := Sum.elim (sideMap true) (sideMap false)

theorem respect : ∀ x y, Seam x y → onUnion x = onUnion y := by
  rintro _ _ ⟨r,s,h⟩
  obtain ⟨a,p,hp,he,hf⟩ := radial_pt r s h
  rw [← he,← hf]
  exact (sideMap_mixed a a p _).mpr ⟨hp,rfl⟩

def collapse : ConnectedSum → BlowUp := Quot.lift onUnion respect

theorem collapse_continuous : Continuous collapse :=
  continuous_quot_lift respect (continuous_sum_dom.mpr
    ⟨sideMap_continuous true,sideMap_continuous false⟩)

theorem collapse_piece (b : Bool) (x : Piece) :
    collapse (includePiece b x) = sideMap b x := by cases b <;> rfl

theorem collapse_chart (c : Chart) (p : X) :
    collapse (pieceParam c p) = affine c (radialChart c.2 p) := by
  rw [pieceParam,collapse_piece,sideMap_pc]
  rfl

theorem mixed_identified {x y : Piece} (he : sideMap true x = sideMap false y) :
    includePiece true x = includePiece false y := by
  obtain ⟨a,p,rfl⟩ := pc_cover x
  obtain ⟨d,q,rfl⟩ := pc_cover y
  obtain ⟨h,heq⟩ := (sideMap_mixed a d p q).mp he
  rw [← heq, radial_pc a p h, pc_pt a p h]
  exact Quot.sound (Seam.glue _ _ _)

theorem collapse_injective : Function.Injective collapse := by
  intro z w
  obtain ⟨⟨a,b⟩,p,rfl⟩ := piece_cover z
  obtain ⟨⟨d,e⟩,q,rfl⟩ := piece_cover w
  simp only [pieceParam,collapse_piece]
  intro he
  cases b <;> cases e
  · exact congrArg (includePiece false) (sideMap_injective false he)
  · exact (mixed_identified he.symm).symm
  · exact mixed_identified he
  · exact congrArg (includePiece true) (sideMap_injective true he)

theorem collapse_surjective : Function.Surjective collapse := by
  intro x
  obtain ⟨c,p,rfl⟩ := affine_cover x
  refine ⟨pieceParam c ((radialChart c.2).symm p),?_⟩
  rw [collapse_chart,Homeomorph.apply_symm_apply]

def sumEquiv : ConnectedSum ≃ BlowUp :=
  Equiv.ofBijective collapse ⟨collapse_injective,collapse_surjective⟩

theorem sum_inverse (c : Chart) (p : X) :
    sumEquiv.symm (affine c p) = pieceParam c ((radialChart c.2).symm p) := by
  apply sumEquiv.injective
  rw [Equiv.apply_symm_apply]
  change affine c p = collapse (pieceParam c ((radialChart c.2).symm p))
  rw [collapse_chart,Homeomorph.apply_symm_apply]

theorem inverse_continuous : Continuous sumEquiv.symm := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c,p,rfl⟩ := affine_cover x
  apply (affine_embedding c).continuousAt_iff.mp
  rw [show sumEquiv.symm ∘ affine c = pieceParam c ∘ (radialChart c.2).symm from
      funext (sum_inverse c)]
  exact ((pieceParam_continuous c).comp (radialChart c.2).symm.continuous).continuousAt

def sumHomeomorph : ConnectedSum ≃ₜ BlowUp :=
  ⟨sumEquiv, collapse_continuous, inverse_continuous⟩

theorem piece_embedding (c : Chart) : IsOpenEmbedding (pieceParam c) := by
  apply sumHomeomorph.isOpenEmbedding.of_comp
  rw [show sumHomeomorph ∘ pieceParam c = affine c ∘ radialChart c.2 from
    funext (collapse_chart c)]
  exact (affine_embedding c).comp (radialChart c.2).isOpenEmbedding

end Twisted.Incidence.SumModel
end

/-! The atlas is the ordinary pair of projective ratio charts on each punctured
piece. Its comparison with the blow-up is smooth in both directions. -/
noncomputable section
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

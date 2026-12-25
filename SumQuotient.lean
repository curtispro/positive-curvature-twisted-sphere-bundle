import SumPieceMap
import SumRadialPiece

/-!
# Connected sum by radial inversion
Take two projective planes with [0:0:1] removed. In the punctured
affine charts identify v on the first side with v/‖v‖² on the second.
The unit sphere is fixed pointwise and the radial variable is inverted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

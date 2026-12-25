import Twisted.Solution

/-! Every affine chart containing a point gives a continuous linear
    equivalence from its tangent space to real four-space. The two
    directions are the actual manifold derivatives of the chart and
    the local parameterization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Set Filter Topology
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

variable {x : Surface} {c : Chart} (hx : x ∈ (patch c).source)

theorem param_patch (hx : x ∈ (patch c).source) : param c (patch c x) = x := by
  rw [← patch_symm]
  exact (patch c).left_inv hx

theorem patch_representative (hx : x ∈ (patch c).source) :
    SamePoint x.out.1 x.out.2 c (patch c x) :=
  param_eq.mp ((show param x.out.1 x.out.2 = x from x.out_eq).trans (param_patch hx).symm)

theorem patch_derivative (hx : x ∈ (patch c).source) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x =
      (fderiv ℝ (chartChange x.out.1 c) x.out.2 : X →L[ℝ] X) := by
  have hs : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch c) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)) hx
  have hp : patch x.out.1 x = x.out.2 := by
    calc
      _ = patch x.out.1 (param x.out.1 x.out.2) :=
        congrArg (patch x.out.1) (show param x.out.1 x.out.2 = x from x.out_eq).symm
      _ = _ := patch_param _ _
  rw [mfderiv,if_pos (hs.mdifferentiableAt (by simp))]
  change fderivWithin ℝ (patch c ∘ (patch x.out.1).symm)
    (range (id : X → X)) (patch x.out.1 x) = _
  rw [range_id,fderivWithin_univ,patch_symm,hp]
  apply Filter.EventuallyEq.fderiv_eq
  have ho := (samePoint_iff_change.mp (patch_representative hx)).1
  filter_upwards [(overlap_isOpen _ _).mem_nhds ho] with p hp
  exact patch_change hp

def tangentCoordinates (hx : x ∈ (patch c).source) : Tang x ≃L[ℝ] X where
  toFun := fderiv ℝ (chartChange x.out.1 c) x.out.2
  invFun := fderiv ℝ (chartChange c x.out.1) (patch c x)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := by
    obtain ⟨h,h'⟩ := samePoint_iff_change.mp (patch_representative hx)
    rw [← h']
    exact chartChange_derivative_inverse h
  right_inv := by
    obtain ⟨h,h'⟩ := samePoint_iff_change.mp (patch_representative hx).symm
    rw [← h']
    exact chartChange_derivative_inverse h
  continuous_toFun := (fderiv ℝ (chartChange x.out.1 c) x.out.2).continuous
  continuous_invFun := (fderiv ℝ (chartChange c x.out.1) (patch c x)).continuous

theorem tangentCoordinates_apply (hx : x ∈ (patch c).source) (u : Tang x) :
    tangentCoordinates hx u = mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x u := by
  rw [patch_derivative hx]
  rfl

theorem tangentCoordinates_symm_apply (hx : x ∈ (patch c).source) (v : X) :
    (tangentCoordinates hx).symm v =
      mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) (patch c x) v := by
  change fderiv ℝ (chartChange c x.out.1) (patch c x) v = _
  erw [param_derivative,param_patch hx]
  rfl

theorem tangentCoordinates_independent (hx : x ∈ (patch c).source)
    {u v : Tang x} (hu : LinearIndependent ℝ ![u,v]) :
    LinearIndependent ℝ ![tangentCoordinates hx u,tangentCoordinates hx v] := by
  let L := (tangentCoordinates hx).toLinearEquiv.toLinearMap
  have hi : Function.Injective L := (tangentCoordinates hx).injective
  have he : L ∘ ![u,v] = ![tangentCoordinates hx u,tangentCoordinates hx v] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hu.map' L (LinearMap.ker_eq_bot.mpr hi)

end Twisted.Atlas
end

import TangentPlanes

/-! Uniform positivity can be checked without compactifying any
    regular-orbit charts. The actual sectional image is exactly the
    union of the four compact chart images of orthonormal frames. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Set Filter Topology
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

def tangentValues (G : SmoothMetric) : Set ℝ :=
  {k | ∃ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] ∧ tangentSectional G x u v = k}

def chartValue (g : Tensor) (c : Chart) (z : Triple) : ℝ :=
  sectionalAt g (inverseField g) c z.1 z.2.1 z.2.2

lemma independent_of_minor {u v : X} (h : ∃ i j, u i * v j ≠ u j * v i) :
    LinearIndependent ℝ ![u,v] := by
  obtain ⟨i,j,hij⟩ := h
  rw [linearIndependent_fin2]
  change v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u
  constructor
  · rintro rfl
    simp at hij
  · rintro a rfl
    exact hij (by simp [mul_right_comm])

variable (G : SmoothMetric) (hg : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)))
include hg

theorem coordinate_mem_tangentValues (c : Chart) (p u v : X) (hi : LinearIndependent ℝ ![u,v]) :
    chartValue (metricCoeffs G) c (p,u,v) ∈ tangentValues G := by
  have hx : param c p ∈ (patch c).source := (patch_overlap _ _ _).mpr (overlap_refl c p)
  let L := (tangentCoordinates hx).symm
  refine ⟨param c p,L u,L v,?_,?_⟩
  · have he : L.toLinearEquiv.toLinearMap ∘ ![u,v] = ![L u,L v] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact hi.map' _ (LinearMap.ker_eq_bot.mpr L.injective)
  · rw [tangentSectional_in_chart G hg hx]
    simp only [L,ContinuousLinearEquiv.apply_symm_apply,patch_param,chartValue]

theorem tangentValues_nonempty : (tangentValues G).Nonempty :=
  ⟨_,coordinate_mem_tangentValues G hg (false,false) 0 (e 0) (e 1)
    (independent_of_minor ⟨0,1,by simp [e]⟩)⟩

theorem tangentValues_eq :
    tangentValues G =
      ⋃ c : Chart, chartValue (metricCoeffs G) c '' unitFrames (metricCoeffs G) c := by
  ext k
  constructor
  · rintro ⟨x,u,v,hi,rfl⟩
    obtain ⟨c,p,hp,hb⟩ := bounded_representative x.out.1 x.out.2
    have he : param c p = x := (param_eq.mpr hp).symm.trans x.out_eq
    have hx : x ∈ (patch c).source := by rw [patch_source]; exact ⟨p,he⟩
    have hq : patch c x = p := (congrArg (patch c) he.symm).trans (patch_param c p)
    let f : Frame := ⟨c,p,tangentCoordinates hx u,tangentCoordinates hx v,
      minor_of_independent _ _ (tangentCoordinates_independent hx hi)⟩
    obtain ⟨y,hy,_,hs⟩ := hg.normalize_frame f hb
    refine mem_iUnion.mpr ⟨c,y,hy,?_⟩
    rw [tangentSectional_in_chart G hg hx,hq]
    exact (hs _ _ hg).symm
  intro h
  obtain ⟨c,y,hy,rfl⟩ := mem_iUnion.mp h
  exact coordinate_mem_tangentValues G hg c y.1 y.2.1 y.2.2
    (independent_of_minor (unitFrames_independent hy))

theorem tangentValues_compact : IsCompact (tangentValues G) := by
  rw [tangentValues_eq G hg]
  apply isCompact_iUnion
  intro c
  apply (hg.compact_unitFrames c).image_of_continuousOn
  intro z hz
  have hc := (frameSection_jet_zero hg zero_variation zero_variation c
    (unitFrames_independent hz)).1
  simp only [frameSection,family_at_zero] at hc
  exact hc.continuousWithinAt

end Twisted.Atlas
end

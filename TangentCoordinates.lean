import SumQuotient
import Twisted.Solution

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Every affine chart containing a point gives a continuous linear
    equivalence from its tangent space to real four-space. The two
    directions are the actual manifold derivatives of the chart and
    the local parameterization. -/
noncomputable section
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

/-! Read the covariant curvature tensor of a smooth Riemannian metric
    on four tangent vectors. Its sectional quotient uses the Gram
    determinant of the intrinsic inner product. The reading is the same
    in every affine chart containing the point. -/
noncomputable section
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

/-! All intrinsic tangent vectors of the quotient metric are covered,
    with the same curvature in every chart containing the point. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

theorem StandardTarget.tangent (ht : StandardTarget) :
    ∃ G : SmoothMetric, IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) ∧
      ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧ 0 < tangentCurvature G x u v u v ∧
        0 < tangentSectional G x u v := by
  obtain ⟨g,hs,hc,hp,hpos⟩ := ht
  have hg := metric_of_standard_coefficients hs hc hp
  let G := hg.smoothMetric
  have he : metricCoeffs G = g := hg.coeffs_eq
  have hm : IsMetric (metricCoeffs G) (inverseField (metricCoeffs G)) := by
    rw [he]
    exact hg
  refine ⟨G,hm,?_⟩
  intro x u v huv
  have hx : x ∈ (patch x.out.1).source := mem_chart_source X x
  have h₁ : 0 < tangentGram G x u v ∧ 0 < tangentSectional G x u v := by
    rw [tangentGram_in_chart G hx,tangentSectional_in_chart G hm hx,he]
    exact hpos _ _ _ _ (tangentCoordinates_independent hx huv)
  refine ⟨h₁.1,?_,h₁.2⟩
  have h₂ := (lt_div_iff₀ h₁.1).mp h₁.2
  exact (zero_mul _).symm.trans_lt h₂

end Twisted.Atlas

namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- A smooth Riemannian metric on the quotient with positive sectional
    curvature on every pair of independent tangent vectors. -/
theorem positiveSectionalCurvature_tangent :
    ∃ G : SmoothMetric, ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x),
      LinearIndependent ℝ ![u,v] →
      0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
      0 < tangentCurvature G x u v u v ∧ 0 < tangentSectional G x u v := by
  obtain ⟨G,_,h⟩ := positiveSectionalCurvature.tangent
  exact ⟨G,h⟩

/-- The sectional curvature of each tangent plane can be obtained by
    differentiating any chart through the point and using the coefficients
    recovered from the metric by the inverse parameterization. -/
theorem positiveSectionalCurvature_everyChart :
    ∃ G : SmoothMetric, ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
      0 < tangentSectional G x u v ∧
      ∀ c : Chart, x ∈ (patch c).source →
        tangentSectional G x u v =
        sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c (patch c x)
          (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x u)
          (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (patch c) x v) := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  refine ⟨G,fun x u v huv => ⟨(h x u v huv).2.2,?_⟩⟩
  intro c hc
  rw [tangentSectional_in_chart G hg hc,tangentCoordinates_apply,tangentCoordinates_apply]

end Twisted
end

/-! The value descends from independent pairs to two-dimensional
    subspaces of the intrinsic tangent space. -/
noncomputable section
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

/-! Uniform positivity can be checked without compactifying any
    regular-orbit charts. The actual sectional image is exactly the
    union of the four compact chart images of orthonormal frames. -/
noncomputable section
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

/-! The positive minimum and finite maximum of sectional curvature are
    attained on genuine tangent planes of the quotient. The bounds
    apply also at both distinguished sections. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- The positivity theorem admits a uniform lower bound on the complete
    tangent two-plane bundle. The two endpoints are actual sectional values. -/
theorem positiveSectionalCurvature_uniform :
    ∃ (G : SmoothMetric) (m M : ℝ), 0 < m ∧ m ≤ M ∧
      IsLeast (tangentValues G) m ∧ IsGreatest (tangentValues G) M ∧
      ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧
        m ≤ tangentSectional G x u v ∧ tangentSectional G x u v ≤ M ∧
        m * tangentGram G x u v ≤ tangentCurvature G x u v u v ∧
        tangentCurvature G x u v u v ≤ M * tangentGram G x u v := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  have hc := tangentValues_compact G hg
  have hn := tangentValues_nonempty G hg
  obtain ⟨m,hm⟩ := hc.exists_isLeast hn
  obtain ⟨M,hM⟩ := hc.exists_isGreatest hn
  have hp : 0 < m := by
    obtain ⟨x,u,v,hi,he⟩ := hm.1
    exact (h x u v hi).2.2.trans_eq he
  refine ⟨G,m,M,hp,hm.2 hM.1,hm,hM,?_⟩
  intro x u v hi
  have h₀ := (h x u v hi).1
  have hv : tangentSectional G x u v ∈ tangentValues G := ⟨x,u,v,hi,rfl⟩
  exact ⟨h₀,hm.2 hv,hM.2 hv,(le_div_iff₀ h₀).mp (hm.2 hv),(div_le_iff₀ h₀).mp (hM.2 hv)⟩

end Twisted
end

/-!
# Comparison with the Levi-Civita connection in an arbitrary surface chart
The metric is the input. Its connection terms are characterized uniquely by
torsion freeness and metric compatibility in commuting coordinates.
-/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.LC
open scoped ContDiff
variable {g h : Tensor} {c : Chart} {p : X}

abbrev Symbols := X → X → X → X

def LeviCivita (g : Tensor) (c : Chart) (A : Symbols) : Prop :=
  (∀ p i j, A p i j = A p j i) ∧
  ∀ p i j k, firstD g c p j k i =
    coordinateForm g c p k (A p i j) + coordinateForm g c p j (A p i k)

theorem canonical (hg : IsMetric g h) (c : Chart) :
    LeviCivita g c (gammaVec g h c) := by
  constructor
  · intro p i j
    apply hg.eq_of_pairings c p
    intro k
    rw [gammaVec_pair hg, gammaVec_pair hg]
    unfold mixedGamma
    rw [firstD_swap hg c p i j k]
    ring
  · intro p i j k
    rw [gammaVec_pair hg, gammaVec_pair hg]
    unfold mixedGamma
    rw [firstD_swap hg c p k j i]
    ring

theorem unique (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A) :
    A = gammaVec g h c := by
  funext p i j
  apply hg.eq_of_pairings c p
  intro k
  rw [gammaVec_pair hg, mixedGamma, ha.2, ha.2, ha.2, ha.1 p j i, ha.1 p k i, ha.1 p k j]
  ring

def nabla (A : Symbols) (U V : X → X) (p : X) : X :=
  fderiv ℝ V p (U p) + A p (U p) (V p)

theorem torsion {A : Symbols} (ha : LeviCivita g c A) (U V : X → X) (p : X) :
    nabla A U V p - nabla A V U p = fderiv ℝ V p (U p) - fderiv ℝ U p (V p) := by
  rw [nabla, nabla, ha.1 p (V p) (U p)]
  abel

theorem compatible {A : Symbols} (hg : IsMetric g h) (ha : LeviCivita g c A)
    (U V W : X → X) (hv : DifferentiableAt ℝ V p) (hw : DifferentiableAt ℝ W p) :
    fderiv ℝ (fun y => coordinateForm g c y (V y) (W y)) p (U p) =
    coordinateForm g c p (nabla A U V p) (W p) +
      coordinateForm g c p (V p) (nabla A U W p) := by
  have hf := (hg.coordinateForm_smooth c).differentiable (by simp) p
  rw [((hf.hasFDerivAt.clm_apply hv.hasFDerivAt).clm_apply hw.hasFDerivAt).fderiv]
  simp only [nabla, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [← firstD]
  rw [ha.2 p (U p) (V p) (W p), form_symm hg c p (A p (U p) (V p)) (W p)]
  ring

theorem first_regular (hg : IsMetric g h) (c : Chart) (p a b w : X) :
    DifferentiableAt ℝ (fun y => firstD g c y a b w) p := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  exact ((hf.clm_apply (differentiableAt_const w)).clm_apply
    (differentiableAt_const a)).clm_apply (differentiableAt_const b)

theorem first_deriv (hg : IsMetric g h) (c : Chart) (p a b w z : X) :
    fderiv ℝ (fun y => firstD g c y a b w) p z = secondD g c p a b w z := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  unfold firstD
  rw [(((hf.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).clm_apply
    (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv]
  simp [secondD]

theorem gamma_regular (hg : IsMetric g h) (c : Chart) (p i j : X) :
    DifferentiableAt ℝ (fun y => gammaVec g h c y i j) p := by
  have hh : ∀ a b, DifferentiableAt ℝ (fun y => h c y a b) p := by
    intro a b
    have hh := inverse_contDiffAt (M := matrixAt g c) (n:=1) (x:=p)
      (fun m n => (hg.smooth c m n 1).contDiffAt) (hg.posDef c p).det_pos.ne' a b
    change ContDiffAt ℝ 1 (fun y => inverseField g c y a b) p at hh
    rw [hg.inverse_eq] at hh
    exact hh.differentiableAt le_rfl
  apply differentiableAt_pi.mpr
  intro a
  unfold gammaVec raiseVec
  apply DifferentiableAt.fun_sum
  intro b _
  apply (hh a b).mul
  unfold mixedGamma
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul_const
  exact ((first_regular hg c p j (e b) i).add
    (first_regular hg c p i (e b) j)).sub (first_regular hg c p i j (e b))

end Twisted.Atlas.LC
end

/-! Compute curvature by iterating ∇ on commuting constant coordinate fields. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.LC
open scoped ContDiff
variable {g h : Tensor} {c : Chart} {p : X}

def flatField (u : X) : X → X := fun _ => u

theorem constant (A : Symbols) (u v : X) :
    nabla A (flatField u) (flatField v) = fun y => A y u v := by
  funext y
  unfold nabla flatField
  simp

/-- R(i,j)l = ∇ᵢ∇ⱼl − ∇ⱼ∇ᵢl for the commuting extensions. -/
def commutator (A : Symbols) (p i j l : X) : X :=
  nabla A (flatField i) (nabla A (flatField j) (flatField l)) p -
    nabla A (flatField j) (nabla A (flatField i) (flatField l)) p

theorem lower_nested (hg : IsMetric g h) (c : Chart) (p i j k l : X) :
    coordinateForm g c p k
      (nabla (gammaVec g h c) (flatField i)
        (nabla (gammaVec g h c) (flatField j) (flatField l)) p) =
    fderiv ℝ (fun y => mixedGamma g c y j l k) p i - gammaPair g h c p i k j l := by
  have h1 := compatible hg (canonical hg c) (flatField i) (flatField k)
    (fun y => gammaVec g h c y j l) (p:=p) (differentiableAt_const k)
    (gamma_regular hg c p j l)
  rw [constant] at h1
  simp only [flatField, gammaVec_pair hg] at h1
  rw [constant, gammaPair_flip hg c p i k, gammaPair, h1]
  ring

theorem mixed_deriv (hg : IsMetric g h) (c : Chart) (p j l k i : X) :
    fderiv ℝ (fun y => mixedGamma g c y j l k) p i =
      (secondD g c p l k j i + secondD g c p j k l i -
        secondD g c p j l k i) / 2 := by
  have a := (first_regular hg c p l k j).hasFDerivAt
  have b := (first_regular hg c p j k l).hasFDerivAt
  have d := (first_regular hg c p j l k).hasFDerivAt
  unfold mixedGamma
  simp only [div_eq_mul_inv]
  rw [(((a.fun_add b).fun_sub d).mul_const (2:ℝ)⁻¹).fderiv]
  simp [first_deriv hg, mul_comm]

theorem swapD (hg : IsMetric g h) (c : Chart) (p a b i j : X) :
    secondD g c p a b i j = secondD g c p a b j i := by
  have hf := (contDiff_infty.mp (hg.coordinateForm_smooth c) 2).contDiffAt (x:=p)
  unfold secondD
  rw [hf.isSymmSndFDerivAt (by norm_num) j i]

theorem lower_commutator (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A)
    (p i j k l : X) :
    coordinateForm g c p k (commutator A p i j l) =
      curvLin g c p i j k l + curvQuad g h c p i j k l := by
  rw [unique hg ha, commutator, map_sub, lower_nested hg, lower_nested hg, mixed_deriv hg,
      mixed_deriv hg, curvLin, curvQuad]
  simp only [swapD hg, gammaPair_flip hg]
  ring

def sectional (g : Tensor) (c : Chart) (A : Symbols) (p u v : X) : ℝ :=
  coordinateForm g c p u (commutator A p u v v) / areaSquared g c p u v

theorem section_eq (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A)
    (p u v : X) :
    sectional g c A p u v = sectionalAt g h c p u v := by
  rw [sectional, lower_commutator hg ha, sectionalAt_directional hg]

end Twisted.Atlas.LC
end

/-! Comparison of the intrinsic tangent formulation with the commutator
    of Levi-Civita derivatives. This comparison holds in every affine
    chart and for every choice of symbols satisfying the two defining
    identities of the connection. -/
noncomputable section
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

/-! The pullback of a smooth metric along the explicit diffeomorphism
is a smooth metric on the connected sum's own tangent bundle. -/
noncomputable section
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth

open Bundle
attribute [local instance] sum_smooth surface_smooth

abbrev STang := TangentSpace (M:=ConnectedSum) 𝓘(ℝ,X)
abbrev SForms := fun x : ConnectedSum => STang x →L[ℝ] STang x →L[ℝ] ℝ
abbrev SumMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X STang

def differential (x : ConnectedSum) : STang x ≃L[ℝ] Tang (twistedDiffeomorph x) :=
  twistedDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x

def pullInner (G : SmoothMetric) (x : ConnectedSum) : SForms x :=
  let B : ModelForms := G.inner (twistedDiffeomorph x)
  let D : X →L[ℝ] X := (differential x).toContinuousLinearMap
  let R : ModelForms := B.bilinearComp D D
  R

theorem pullInner_apply (G : SmoothMetric) (x : ConnectedSum) (u v : STang x) :
    pullInner G x u v = G.inner (twistedDiffeomorph x) (differential x u) (differential x v) := rfl

theorem pullInner_chart (G : SmoothMetric) (a x : ConnectedSum)
    (hx : x ∈ (trivializationAt X STang a).baseSet)
    (hy : twistedDiffeomorph x ∈ (trivializationAt X Tang (twistedDiffeomorph a)).baseSet) :
    let D := inTangentCoordinates 𝓘(ℝ,X) 𝓘(ℝ,X) id twistedDiffeomorph
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) twistedDiffeomorph) a x
    (trivializationAt ModelForms SForms a (TotalSpace.mk' ModelForms (E:=SForms) x
      (pullInner G x))).2 =
    (trivializationAt ModelForms Forms (twistedDiffeomorph a)
      (TotalSpace.mk' ModelForms (E:=Forms) (twistedDiffeomorph x)
        (G.inner (twistedDiffeomorph x)))).2.bilinearComp D D := by
  dsimp only
  ext u v
  rw [ContinuousLinearMap.bilinearComp_apply]
  change ContinuousLinearMap.inCoordinates X STang (X →L[ℝ] ℝ)
    (fun y => STang y →L[ℝ] Bundle.Trivial ConnectedSum ℝ y) a x a x (pullInner G x) u v =
    ContinuousLinearMap.inCoordinates X Tang (X →L[ℝ] ℝ)
    (fun y => Tang y →L[ℝ] Bundle.Trivial Surface ℝ y) (twistedDiffeomorph a) (twistedDiffeomorph x)
    (twistedDiffeomorph a) (twistedDiffeomorph x) (G.inner (twistedDiffeomorph x)) _ _
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _), inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  have hi (w : Tang (twistedDiffeomorph x)) :
      (trivializationAt X Tang (twistedDiffeomorph a)).symm (twistedDiffeomorph x)
      ((trivializationAt X Tang (twistedDiffeomorph a)).continuousLinearMapAt ℝ (twistedDiffeomorph x) w) = w :=
    Trivialization.symmL_continuousLinearMapAt (R:=ℝ) _ hy w
  simp only [inTangentCoordinates,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,hi]
  rfl

theorem swap_smooth {A : ConnectedSum → ModelForms} {a : ConnectedSum}
    (h : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ModelForms) ∞ A a) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ModelForms) ∞ (fun x => (A x).flip) a :=
  (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp a h

theorem pullInner_smooth (G : SmoothMetric) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ModelForms)) ∞
      (fun x => TotalSpace.mk' ModelForms (E:=SForms) x (pullInner G x)) := by
  intro a
  rw [contMDiffAt_section]
  have h := G.contMDiff (twistedDiffeomorph a)
  rw [contMDiffAt_section] at h
  have hf := twistedDiffeomorph.contMDiff a
  have hd := hf.mfderiv_const (m:=∞) (by simp)
  have ht := swap_smooth ((swap_smooth ((h.comp a hf).clm_comp hd)).clm_comp hd)
  apply ht.congr_of_eventuallyEq
  filter_upwards [(trivializationAt X STang a).open_baseSet.mem_nhds (mem_baseSet_trivializationAt X STang a),
    hf.continuousAt.preimage_mem_nhds ((trivializationAt X Tang (twistedDiffeomorph a)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt X Tang (twistedDiffeomorph a)))] with x hx hy
  exact pullInner_chart G a x hx hy

end Twisted.Incidence.SumModel
end

/-! The real Jacobian of the gluing map is negative at every point of
its domain. This distinguishes the orientations of the two affine pieces. -/
noncomputable section
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

private lemma rank_one_det {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] ℝ) (x : E) :
    LinearMap.det (LinearMap.id + L.smulRight x) = 1 + L x := by
  let b := Module.finBasis ℝ E
  let u := fun i => b.repr x i
  let v := fun i => L (b i)
  have he : LinearMap.toMatrix b b (L.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have hv : v ⬝ᵥ u = L x := by
    simpa only [v,u,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg L (b.sum_repr x)
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
      Matrix.det_one_add_replicateCol_mul_replicateRow,hv]

private def invScale (p : ℂ × ℂ) : ℝ :=
  (Complex.normSq p.1 + Complex.normSq p.2)⁻¹

private lemma invScale_diff {p : ℂ × ℂ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    DifferentiableAt ℝ invScale p := by
  have hnorm : ContDiff ℝ ∞ Complex.normSq := by
    simp only [show ⇑Complex.normSq = fun x => x.re*x.re + x.im*x.im from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hh : ContDiff ℝ ∞ (fun z : ℂ × ℂ => Complex.normSq z.1 + Complex.normSq z.2) :=
    (hnorm.comp contDiff_fst).add (hnorm.comp contDiff_snd)
  exact (hh.differentiable (by simp) p).inv (sum_positive h).ne'

private lemma invScale_eval {p : ℂ × ℂ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    fderiv ℝ invScale p p = -2 * invScale p := by
  let γ := fun t : ℝ => t • p
  have hp : γ 1 = p := one_smul _ _
  have hγ : HasDerivAt γ p 1 := by simpa [γ] using (hasDerivAt_id' (1:ℝ)).smul_const p
  have hc := ((show DifferentiableAt ℝ invScale (γ 1) by rw [hp]; exact invScale_diff h).hasFDerivAt
    ).comp_hasDerivAt 1 hγ
  rw [hp] at hc
  have he : invScale ∘ γ = fun t : ℝ => (t*t)⁻¹ * invScale p := by
    funext t
    simp only [invScale,Function.comp_apply,γ,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
      Complex.normSq_mul,Complex.normSq_ofReal,← mul_add,mul_inv]
  rw [he] at hc
  have ht := (hasDerivAt_id' (1:ℝ)).fun_mul (hasDerivAt_id' (1:ℝ))
  have hd := (ht.inv (by norm_num)).mul_const (invScale p)
  have hq := hc.unique hd; norm_num at hq; simpa using hq

theorem radial_jacobian {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s)).toLinearMap =
      -((Complex.normSq r + Complex.normSq s)⁻¹ ^ 4) := by
  let p := (r,s)
  let L := fderiv ℝ invScale p
  have hp : 0 < invScale p := inv_pos.mpr (sum_positive h)
  have hf : (fun z : ℂ × ℂ => radial z.1 z.2) = fun z => invScale z • z := by
    funext z
    apply Prod.ext <;> simp [radial,invScale,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have hD : (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) p).toLinearMap =
      invScale p • (LinearMap.id + ((invScale p)⁻¹ • L.toLinearMap).smulRight p) := by
    have hi : HasFDerivAt (fun z : ℂ × ℂ => z) (ContinuousLinearMap.id ℝ _) p := hasFDerivAt_id p
    rw [hf,((invScale_diff (p:=p) h).hasFDerivAt.fun_smul hi).fderiv]
    apply LinearMap.ext
    intro v
    change invScale p • v + L v • p = invScale p • (v + ((invScale p)⁻¹ * L v) • p)
    rw [smul_add,smul_smul,mul_inv_cancel_left₀ hp.ne']
  have he : ((invScale p)⁻¹ • L.toLinearMap) p = -2 := by
    change (invScale p)⁻¹ * (fderiv ℝ invScale p p) = _
    rw [invScale_eval (p:=p) h,mul_comm (-2),inv_mul_cancel_left₀ hp.ne']
  have hd : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp [Module.finrank_prod]
  rw [hD,LinearMap.det_smul,rank_one_det,he,hd]
  change invScale p ^ 4 * (1 + -2) = -(invScale p ^ 4)
  ring

theorem radial_orientation {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s)).toLinearMap < 0 := by
  rw [radial_jacobian h]
  have hp := sum_positive h
  exact neg_neg_of_pos (by positivity)
end Twisted.Incidence.SumModel
end

/-! The chart on the second punctured projective plane reverses the
    real coordinate orientation. The derivative of the denominator
    affects only the off-diagonal block of the Jacobian. -/
noncomputable section
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

def flipJac (p : X) : Matrix I4 I4 ℝ :=
  Matrix.of fun i j => fderiv ℝ flip p (e j) i

theorem flipJac_entry (p : X) (i j : I4) :
    flipJac p i j = deriv (fun t : ℝ => flip (p + t • e j) i) 0 := by
  have hf := (flip_smooth.differentiable (by simp) p).hasFDerivAt
  have hd := (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp p hf
  have he := (hd.differentiableAt.lineDeriv_eq_fderiv (v:=e j)).symm
  rw [hd.fderiv] at he
  exact he

theorem flipJac_first (p : X) (i j : I4) (hi : i.val < 2) :
    flipJac p i j = e j i := by
  rw [flipJac_entry]
  have he (t : ℝ) : flip (p + t • e j) i = p i + t * e j i := by
    fin_cases i <;> first | rfl | simp at hi
  simp_rw [he]
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (e j i)).const_add (p i)).deriv

theorem flipJac_last (p : X) (i j : I4) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    flipJac p i j =
      (if i = 2 then e j i else -e j i) / (1 + Complex.normSq (z p)) := by
  rw [flipJac_entry]
  have hz (t : ℝ) : z (p + t • e j) = z p := by
    fin_cases j <;> simp [z,e] at hj ⊢
  have he (t : ℝ) : flip (p + t • e j) i =
      (if i = 2 then p i + t * e j i else -(p i + t * e j i)) / (1 + Complex.normSq (z p)) := by
    rw [flip,hz,← Complex.ofReal_one,← Complex.ofReal_add]
    fin_cases i
    · simp at hi
    · simp at hi
    · exact Complex.div_ofReal_re _ _
    · exact Complex.div_ofReal_im _ _
  simp_rw [he]
  have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (e j i)).const_add (p i)
  by_cases h : i = 2
  · simp only [if_pos h]
    simpa only [one_mul] using (hh.div_const (1 + Complex.normSq (z p))).deriv
  · simp only [if_neg h]
    simpa only [one_mul,Pi.neg_apply] using (hh.neg.div_const (1 + Complex.normSq (z p))).deriv

theorem flipJac_det (p : X) :
    (flipJac p).det = -((1 + Complex.normSq (z p))⁻¹)^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [flipJac_first p 0 _ (by decide),e,if_true,Fin.val_zero,pow_zero,one_mul]
  simp [Matrix.det_fin_three,flipJac_first p 1 _ (by decide),
    flipJac_last p 2 2 (by decide) (by decide),flipJac_last p 2 3 (by decide) (by decide),
    flipJac_last p 3 2 (by decide) (by decide),flipJac_last p 3 3 (by decide) (by decide),e]
  rw [← inv_pow]
  ring

theorem flipJac_neg (p : X) : (flipJac p).det < 0 := by
  rw [flipJac_det]
  have hp := Complex.normSq_nonneg (z p)
  exact neg_neg_of_pos (by positivity)

theorem flip_det (p : X) :
    LinearMap.det (fderiv ℝ flip p).toLinearMap = -((1 + Complex.normSq (z p))⁻¹)^2 := by
  have he : LinearMap.toMatrix' (fderiv ℝ flip p).toLinearMap = flipJac p := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have hj : (fun k : I4 => if k = j then (1:ℝ) else 0) = e j := by
      funext k
      simp [e,eq_comm]
    rw [hj]
    rfl
  rw [← LinearMap.det_toMatrix',he,flipJac_det]

theorem flip_reverses (p : X) : LinearMap.det (fderiv ℝ flip p).toLinearMap < 0 :=
  (flip_det p).trans_lt ((flipJac_det p).symm.trans_lt (flipJac_neg p))

theorem unflip_reverses (p : X) : LinearMap.det (fderiv ℝ unflip p).toLinearMap < 0 := by
  have he := fderiv_comp p (flip_smooth.differentiable (by simp) (unflip p))
      (unflip_smooth.differentiable (by simp) p)
  rw [show flip ∘ unflip = id from funext flip_unflip,fderiv_id] at he
  have hd : LinearMap.det (fderiv ℝ flip (unflip p)).toLinearMap *
      LinearMap.det (fderiv ℝ unflip p).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    exact (congrArg (fun L : X →L[ℝ] X => LinearMap.det L.toLinearMap) he.symm).trans
      LinearMap.det_id
  by_contra! h
  exact (not_le_of_gt zero_lt_one) (hd ▸ mul_nonpos_of_nonpos_of_nonneg
    (flip_reverses (unflip p)).le h)

end Twisted.Incidence.SumModel
end

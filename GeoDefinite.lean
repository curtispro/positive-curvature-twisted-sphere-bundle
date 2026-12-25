import GeoTensor

/-!
# Positivity of the perturbed metric matrix at each regular orbit point

A common two-sided parameter neighborhood works for all vectors in a fixed
tangent space.  This does not assert uniformity as the point approaches a core.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Geo.Koszul
open Filter Topology PolarCalculation

variable {t : ℝ} (ht : regular t) (q : Label)

theorem family_symm (z : Slice) (n : Fin 3 → R) (s : ℝ) :
    (atMat ht q (family (variation z n) s)).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem back_posDef : (atMat ht q back).PosDef := by
  have h : atMat ht q back = Matrix.diagonal ![1,1,f₁ t ^ 2,f₂ t ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atMat,back]
  rw [h]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp [sq_pos_of_pos (f₁_pos ht),sq_pos_of_pos (f₂_pos ht)]

private theorem posDef_near_zero (A : ℝ → Matrix Idx Idx ℝ)
    (ha : ∀ i j, Continuous (fun s => A s i j))
    (hsym : ∀ s, (A s).IsSymm) (h0 : (A 0).PosDef) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (A s).PosDef := by
  let W := {x : ℝ × (Idx → ℝ) | 0 < dotProduct x.2 ((A x.1).mulVec x.2)}
  have ho : IsOpen W := by
    apply isOpen_lt continuous_const
    simp only [dotProduct,Matrix.mulVec]
    apply continuous_finset_sum
    intro i _
    refine ((continuous_apply i).comp continuous_snd).mul ?_
    apply continuous_finset_sum
    intro j _
    exact ((ha i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  let K := Metric.sphere (0 : Idx → ℝ) 1
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    change s = 0 at hs
    subst s
    have hn : v ≠ 0 := by
      intro h
      change v ∈ Metric.sphere (0 : Idx → ℝ) 1 at hv
      simp [h] at hv
    change 0 < dotProduct v ((A 0).mulVec v)
    simpa only [star_trivial] using h0.2 v hn
  obtain ⟨U,V,hU,_,hu,hv,hprod⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact K from isCompact_sphere _ _) ho hsub
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton 0))] with s hs
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg (fun B : Matrix Idx Idx ℝ => B i j) (hsym s)
  · intro v hn
    let a : ℝ := ‖v‖⁻¹
    have he : a • v ∈ K := by
      unfold K
      rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hn
    have hp : 0 < dotProduct (a • v) ((A s).mulVec (a • v)) :=
      hprod (show (s,a • v) ∈ U ×ˢ V from ⟨hs,hv he⟩)
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq] at hp
    rw [star_trivial]
    exact pos_of_mul_pos_right hp (sq_nonneg a)

theorem family_posDef (z : Slice) (n : Fin 3 → R) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (atMat ht q (family (variation z n) s)).PosDef := by
  apply posDef_near_zero _ _ (family_symm ht q z n)
  · rw [family_zero]
    exact back_posDef ht q
  · intro i j
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop

end Twisted.Geo.Koszul

namespace Twisted.Geo
open Filter Topology

theorem atlasMatrix_family_symm {t : ℝ} (ht : regular t) (q : Label) (δ s : ℝ) :
    (atlasMatrix (Atlas.family roundCylinder (First9.h₁ δ) 0 s) t q).IsSymm := by
  rw [atlasMatrix_family ht q]
  exact Koszul.family_symm ht q (physical δ) normalBlock s

theorem atlasMatrix_family_posDef {t : ℝ} (ht : regular t) (q : Label) (δ : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (atlasMatrix (Atlas.family roundCylinder (First9.h₁ δ) 0 s) t q).PosDef := by
  simpa only [atlasMatrix_family ht q] using Koszul.family_posDef ht q (physical δ) normalBlock

end Twisted.Geo
end

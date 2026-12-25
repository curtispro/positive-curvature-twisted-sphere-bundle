import FamLeafResult
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem gauss_four (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p) (i j k l : X) :
    let L := transD F p
    curvLin g d (F p) (L i) (L j) (L k) (L l) +
      curvQuad g h d (F p) (L i) (L j) (L k) (L l) =
    (D₂ g d F p j k i l + D₂ g d F p i l j k -
     D₂ g d F p j l i k - D₂ g d F p i k j l)/2 +
        pair g h d F p i l j k - pair g h d F p i k j l := by
  simp only [curvLin,curvQuad,pull_second hg hf,pair_expand hg]
  simp only [mixedGamma,transH_swap hf,transT_swap12 hf,transT_swap23 hf,
    form_symm hg d (F p),firstD_swap hg d (F p)]
  ring

theorem Units.all_dual (hu : Units g d F) (hd : Dual g d F) (hg : Variation g) (w : X) :
    ∃ a b : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      coeff g d F (e 0) w (sheet z.1 z.2) = a ∧ coeff g d F (e 1) w (sheet z.1 z.2) = b := by
  have hh : Tendsto (fun z : ℝ × ℝ => sheet z.1 z.2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun z : ℝ × ℝ => sheet z.1 z.2) := by unfold sheet; fun_prop
    simpa [sheet] using h.tendsto 0
  have hp (j : I4) : ∃ a b : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      coeff g d F (e 0) (e j) (sheet z.1 z.2) = a ∧
      coeff g d F (e 1) (e j) (sheet z.1 z.2) = b := by
    by_cases hj : 2 ≤ j.val
    · exact hd j hj
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> first | decide | exact absurd (by decide) hj)
      with rfl | rfl
    · rw [coeff_swap hg F (e 1) (e 0)]
      exact ⟨1,0,(hh.eventually hu).mono fun _ h => ⟨h.1,h.2.1⟩⟩
    · exact ⟨0,1,(hh.eventually hu).mono fun _ h => h.2⟩
  choose a b he using hp
  refine ⟨∑ i, w i * a i,∑ i, w i * b i,?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  have haux (i : I4) :
      coeff g d F (e i) w (sheet z.1 z.2) =
        ∑ j, w j * coeff g d F (e i) (e j) (sheet z.1 z.2) := by
    conv_lhs => rw [← sum_basis w]
    simp only [coeff,transD,map_sum,map_smul,smul_eq_mul]
  rw [haux,haux]
  simp only [fun j => (hz j).1,fun j => (hz j).2,and_self]

end Twisted.Atlas.Leaf
end

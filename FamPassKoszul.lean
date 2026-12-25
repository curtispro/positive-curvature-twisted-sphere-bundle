import FamPassKoszulPair

/-! Curvature in a moving frame. The formula with a general inverse matrix
applies to a pencil of perturbed metrics. Its diagonal specialization uses
only the reciprocal squared lengths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology
open scoped ContDiff

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart}
    {M : Entries} {G : Lengths}
    (hg : IsMetric g h) (H : LocalFrame E B x) (hm : Reads g c E M x)
    (hd : (matrix M x).det ≠ 0)

include hg H hm in
theorem lower_bracket (i j k l : I4) :
    (∑ r, B i j r x * lower E B M r l k x) =
      mixedGamma g c x (dir E i (E j) x) (E l x) (E k x) -
      mixedGamma g c x (dir E j (E i) x) (E l x) (E k x) +
      (coordinateForm g c x (dir E i (dir E j (E l)) x) (E k x) -
        coordinateForm g c x (dir E j (dir E i (E l)) x) (E k x)) := by
  have hu (a b : X) : mixedGamma g c x a (E l x) (E k x) -
      mixedGamma g c x b (E l x) (E k x) =
      mixedGamma g c x (a-b) (E l x) (E k x) := by
    simp only [mixedGamma,firstD,map_sub,ContinuousLinearMap.sub_apply]
    ring
  rw [hu,H.bracket.self_of_nhds i j]
  have hh (a b : X) : coordinateForm g c x a (E k x) -
      coordinateForm g c x b (E k x) = coordinateForm g c x (a-b) (E k x) := by
    rw [map_sub];rfl
  rw [hh,H.lie]
  simp only [lower_eq hg H hm,symb,mixedGamma,firstD,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

include hg H hm hd in
theorem full_curvature (i j k l : I4) :
    PacketChart.R4 g h c x (E i x) (E j x) (E k x) (E l x) = fullFormula E B M i j k l x := by
  symm
  rw [PacketChart.R4,fullFormula,lower_dir hg H hm,lower_dir hg H hm,
    lower_bracket hg H hm,pair_eq hg H hm hd,pair_eq hg H hm hd,
    curvQuad,← PacketChart.dChrist_diff hg]
  have h₁ := PacketChart.gamma_metric hg c x (E i x) (dir E j (E l) x) (E k x)
  have h₂ := PacketChart.gamma_metric hg c x (E j x) (dir E i (E l) x) (E k x)
  have h₃ := gammaPair_flip hg c x (E j x) (E l x) (E i x) (E k x)
  linear_combination h₂ - h₁ - h₃

theorem matrix_diag (G : Lengths) (x : X) :
    matrix (diag G) x = Matrix.diagonal (fun i => G i x) := by
  ext i j
  simp [matrix,diag,Matrix.diagonal_apply]

theorem det_diag (hn : ∀ i, G i x ≠ 0) : (matrix (diag G) x).det ≠ 0 := by
  rw [matrix_diag,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i

theorem inv_diag (hn : ∀ i, G i x ≠ 0) : (matrix (diag G) x)⁻¹ =
    Matrix.diagonal (fun i => (G i x)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [matrix_diag,Matrix.mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply]
  split
  · subst j; exact mul_inv_cancel₀ (hn i)
  · exact zero_mul _

theorem pair_diag (E : Fields) (B : Brackets) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    pair E B (diag G) i j k l x =
      ∑ r, gamma E B G i j r x * gamma E B G k l r x / G r x := by
  simp only [pair,inv_diag hn,lower_diag,Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp only [if_true]; ring
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem formula_diag (E : Fields) (B : Brackets) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    fullFormula E B (diag G) i j k l x = formula E B G i j k l x := by
  rw [fullFormula,formula,pair_diag E B hn,pair_diag E B hn,lower_diag]

include hg H in
theorem curvature (hm : Reads g c E (diag G) x) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    PacketChart.R4 g h c x (E i x) (E j x) (E k x) (E l x) = formula E B G i j k l x :=
  (full_curvature hg H hm (det_diag hn) i j k l).trans (formula_diag E B hn i j k l)

end Twisted.Atlas.Moving
end


import Twisted.ChartTensors

/-! Coordinate expansions of the first and second derivatives of a metric.
The four-slot expansion uses multilinearity before taking the diagonal
sectional contraction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

namespace Twisted.Atlas
open scoped ContDiff
variable {g h : Tensor}

theorem sum_basis (u : X) : (∑ i : I4, u i • e i) = u := by
  funext j
  simp [Finset.sum_apply, e]

private theorem fderiv_fixed_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → X →L[ℝ] E} {p : X} (hf : DifferentiableAt ℝ F p) (a w : X) :
    fderiv ℝ (fun y => F y a) p w = fderiv ℝ F p w a := by
  rw [fderiv_clm_apply hf (differentiableAt_const a)]
  simp

private theorem fixed_apply_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → X →L[ℝ] E} {p : X} (hf : DifferentiableAt ℝ F p) (a : X) :
    DifferentiableAt ℝ (fun y => F y a) p :=
  hf.clm_apply (differentiableAt_const _)

theorem firstD_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j a : I4) :
    firstD g c p (e i) (e j) (e a) = dg g c p i j a := by
  have hf := (hg.coordinateForm_smooth c).differentiable (by simp) p
  have he : (fun y => g c y i j) = fun y => coordinateForm g c y (e i) (e j) := by
    funext y
    simp [coordinateForm_eval, eval, e]
  unfold firstD dg partialD
  rw [he, fderiv_fixed_apply (fixed_apply_diff hf (e i)), fderiv_fixed_apply hf]

theorem expand_four (f : X → X → X → X → ℝ)
    (h₁ : ∀ a b c d, f a b c d = ∑ i : I4, f (e i) b c d * a i)
    (h₂ : ∀ a b c d, f a b c d = ∑ j : I4, f a (e j) c d * b j)
    (h₃ : ∀ a b c d, f a b c d = ∑ k : I4, f a b (e k) d * c k)
    (h₄ : ∀ a b c d, f a b c d = ∑ l : I4, f a b c (e l) * d l)
    (a b c d : X) :
    f a b c d = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      f (e i) (e j) (e k) (e l) * a i * b j * c k * d l := by
  rw [h₁ a b c d]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [h₃, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [h₄, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem secondD_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j a b : I4) :
    secondD g c p (e i) (e j) (e a) (e b) = ddg g c p i j a b := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  have h₁ := fixed_apply_diff hf (e a)
  have h₂ := fixed_apply_diff h₁ (e i)
  simp only [ddg, partialD, ← firstD_basis hg, firstD, secondD]
  rw [fderiv_fixed_apply h₂, fderiv_fixed_apply h₁, fderiv_fixed_apply hf]

private theorem curvLin_expand (g : Tensor) (c : Chart) (p u v w z : X) :
    curvLin g c p u v w z = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      curvLin g c p (e i) (e j) (e k) (e l) * u i * v j * w k * z l := by
  refine expand_four (curvLin g c p) ?_ ?_ ?_ ?_ u v w z
  · intro a b d r
    conv => lhs; rw [← sum_basis a]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro a b d r
    conv => lhs; rw [← sum_basis b]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro a b d r
    conv => lhs; rw [← sum_basis d]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro a b d r
    conv => lhs; rw [← sum_basis r]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem curvLin_sum (hg : IsMetric g h) (c : Chart) (p u v : X) :
    curvLin g c p u v u v = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      ((ddg g c p j k i l + ddg g c p i l j k - ddg g c p j l i k -
        ddg g c p i k j l) / 2) * u i * v j * u k * v l := by
  rw [curvLin_expand]
  simp only [curvLin, secondD_basis hg]

end Twisted.Atlas
end

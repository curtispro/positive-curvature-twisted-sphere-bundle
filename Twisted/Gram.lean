import Twisted.Target

/-!
# Positivity of the Gram determinant

The only metric properties used are symmetry and positive definiteness.
The nonzero minor in the frame supplies independence.
-/

set_option autoImplicit false

namespace Twisted.Atlas

theorem IsMetric.eval_symm {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) : eval g c p u v = eval g c p v u := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hg.symmetry c p j i]
  ring

private theorem eval_combination (g : Tensor) (c : Chart) (p u v : X) (A B : ℝ) :
    eval g c p (fun k => A * v k - B * u k) (fun k => A * v k - B * u k) =
      A ^ 2 * eval g c p v v - A * B * eval g c p v u -
        A * B * eval g c p u v + B ^ 2 * eval g c p u u := by
  unfold eval
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- With A = g(u,u) and B = g(u,v), the nonzero vector A v − B u
has squared length equal to A times the Gram determinant. -/
theorem IsMetric.gram_pos {g h : Tensor} (hg : IsMetric g h) (f : Frame) :
    0 < gram g f := by
  obtain ⟨i, j, hij⟩ := f.independent
  have hu : f.u ≠ 0 := by
    intro hz
    apply hij
    simp [hz]
  let A := eval g f.chart f.point f.u f.u
  let B := eval g f.chart f.point f.u f.v
  let w : X := fun k => A * f.v k - B * f.u k
  have hA : 0 < A := hg.definite f.chart f.point f.u hu
  have hw : w ≠ 0 := by
    intro hz
    have hi : A * f.v i = B * f.u i := by
      apply sub_eq_zero.mp
      exact congrFun hz i
    have hj : A * f.v j = B * f.u j := by
      apply sub_eq_zero.mp
      exact congrFun hz j
    apply hij
    apply mul_left_cancel₀ hA.ne'
    calc
      A * (f.u i * f.v j) = f.u i * (A * f.v j) := by ring
      _ = f.u i * (B * f.u j) := by rw [hj]
      _ = f.u j * (B * f.u i) := by ring
      _ = f.u j * (A * f.v i) := by rw [hi]
      _ = A * (f.u j * f.v i) := by ring
  have hgram : eval g f.chart f.point w w = A * gram g f := by
    dsimp only [w]
    rw [eval_combination g f.chart f.point f.u f.v A B,
      hg.eval_symm f.chart f.point f.v f.u]
    dsimp only [A, B, gram]
    ring
  have hpos := hg.definite f.chart f.point w hw
  rw [hgram] at hpos
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt hn))) hpos

end Twisted.Atlas

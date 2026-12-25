import SumInversion

/-! The chart on the second punctured projective plane reverses the
    real coordinate orientation. The derivative of the denominator
    affects only the off-diagonal block of the Jacobian. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

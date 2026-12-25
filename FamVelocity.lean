import FamGlide
import StepGauge

/-! The velocity of the section 7 spin flow in the round quaternionic frame.
    The meridional time change and the longitude correction are both
    differentiated on the ambient space, including both poles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Glide
open Return7 Filter

def field (a p : ℝ) (x : Atlas.X) : Atlas.X :=
  (1 + p^2 * cap a (W x))⁻¹ •
    (Hopf.generator x + (p^2 * m x * quotient a (W x)) • leftGen x)

theorem velocity_rate_pos (a p : ℝ) (x : Atlas.X) : 0 < 1 + p^2 * cap a (W x) := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem smooth_leftGen (n : ℕ) : ContDiff ℝ n leftGen := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

variable {a : ℝ}

theorem field_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : Params => field a r.1 r.2) := by
  have hW : ContDiff ℝ n (fun r : Params => W r.2) := (smooth_W n).comp contDiff_snd
  have hp : ContDiff ℝ n (fun r : Params => r.1^2) := contDiff_fst.pow 2
  have hm : ContDiff ℝ n (fun r : Params => m r.2) := (smooth_m n).comp contDiff_snd
  have hR : ContDiff ℝ n (fun r : Params => 1 + r.1^2 * cap a (W r.2)) :=
    contDiff_const.add (hp.mul ((cap_smooth a n).comp hW))
  have hD : ContDiff ℝ n (fun r : Params => r.1^2 * m r.2 * quotient a (W r.2)) :=
    (hp.mul hm).mul ((quotient_smooth ha n).comp hW)
  exact (hR.inv (fun r => (velocity_rate_pos a r.1 r.2).ne')).smul
    (((Hopf.generator_smooth n).comp contDiff_snd).add
      (hD.smul ((smooth_leftGen n).comp contDiff_snd)))

theorem velocity_read (a p : ℝ) (x : Atlas.X) :
    HasDerivAt (fun s => (clock a).read s (p,x)) (1 + p^2 * cap a (W x))⁻¹ 0 := by
  have hc : Continuous (fun s => (clock a).read s (p,x)) :=
    ((clock a).read_smooth 0).continuous.comp (Continuous.prodMk_left (p,x))
  have ht : HasDerivAt (fun u => (clock a).time u (p,x))
      (1 + p^2 * cap a (W x)) ((clock a).read 0 (p,x)) := by
    rw [Clock.read_zero]
    apply ((clock a).derivTime 0 (p,x)).congr_deriv
    simp [clock,track,Hopf.rotate]
  exact HasDerivAt.of_local_left_inverse hc.continuousAt ht
    (velocity_rate_pos a p x).ne' (Eventually.of_forall fun s => (clock a).time_read s (p,x))

theorem glide_deriv (ha : 0 < a) (p : ℝ) (q : Label) :
    HasDerivAt (fun s => (glide a p s q).val)
      (Hopf.generator q.val + (p^2 * m q.val * quotient a (W q.val)) • leftGen q.val) 0 := by
  have hb : HasDerivAt (fun s => bend a s (p,q.val))
      (p^2 * m q.val * quotient a (W q.val)) 0 := by
    apply (elapsed_deriv (drift_smooth ha 0).continuous 0 (p,q.val)).congr_deriv
    simp [drift,track,Hopf.rotate]
  have hg := Hopf.spin_hasDerivAt q 0
  have hl := ((smooth_leftGen 1).differentiable (by simp) (Hopf.spin 0 q).val).hasFDerivAt
  have hd := hl.comp_hasDerivAt 0 hg
  apply ((hb.cos.fun_smul hg).fun_add (hb.sin.fun_smul hd)).congr_deriv
  simp [bend,elapsed,Hopf.spin_zero]

theorem flow_deriv (ha : 0 < a) (p : ℝ) (q : Label) :
    HasDerivAt (fun s => (flow a p s q).val) (field a p q.val) 0 := by
  have hg := glide_deriv ha p q
  have hd : HasDerivAt (fun s => (glide a p s q).val)
      (Hopf.generator q.val + (p^2 * m q.val * quotient a (W q.val)) • leftGen q.val)
      ((clock a).read 0 (p,q.val)) := by rwa [Clock.read_zero]
  exact hd.scomp 0 (velocity_read a p q.val)

@[simp] theorem field_round (a : ℝ) (x : Atlas.X) :
    field a 0 x = Hopf.generator x := by simp [field]

theorem field_tangent (a p : ℝ) (x : Atlas.X) : field a p x ⬝ᵥ x = 0 := by
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct]
  have hK : Hopf.generator x ⬝ᵥ x = 0 := by
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  have hL : leftGen x ⬝ᵥ x = 0 := by
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  simp only [hK,hL,smul_zero,add_zero]

theorem dot_K (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ Hopf.generator q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (1 + p^2 * m q.val ^ 2 * quotient a (W q.val)) := by
  have hK : Hopf.generator q.val ⬝ᵥ Hopf.generator q.val = 1 := by
    apply Eq.trans _ q.property
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  have hL : leftGen q.val ⬝ᵥ Hopf.generator q.val = m q.val := by
    simp [dotProduct,Fin.sum_univ_succ,m]
    ring
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  ring

theorem dot_K_pos (a p : ℝ) (q : Label) :
    0 < field a p q.val ⬝ᵥ Hopf.generator q.val := by
  rw [dot_K]
  have hw : 0 ≤ W q.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq : 0 ≤ quotient a (W q.val) :=
    div_nonneg (Real.smoothTransition.nonneg _) hw
  exact mul_pos (inv_pos.mpr (velocity_rate_pos _ _ _))
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity))

theorem field_ne_zero (a p : ℝ) (q : Label) : field a p q.val ≠ 0 := by
  intro h
  have hp := dot_K_pos a p q
  rw [h,zero_dotProduct] at hp
  exact lt_irrefl _ hp


/-- The direction of the longitude circle, in the right I, J, K frame. -/
theorem leftGen_decomposition (q : Label) :
    leftGen q.val = z q.val • End8.generatorI q.val +
      y q.val • Gauge9.generatorJ q.val + m q.val • Hopf.generator q.val := by
  calc
    leftGen q.val = (∑ i, q.val i ^ 2) • leftGen q.val := by rw [q.property,one_smul]
    _ = _ := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ,z,y,m] <;> ring

theorem field_decomposition (a p : ℝ) (q : Label) :
    let x := q.val
    let A := (1 + p^2 * cap a (W x))⁻¹
    let B := p^2 * m x * quotient a (W x)
    field a p x = (A*B*z x) • End8.generatorI x +
      (A*B*y x) • Gauge9.generatorJ x + (A*(1 + B*m x)) • Hopf.generator x := by
  dsimp only
  rw [field,leftGen_decomposition]
  module

theorem dot_I (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ End8.generatorI q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (p^2 * m q.val * quotient a (W q.val)) * z q.val := by
  have hK : Hopf.generator q.val ⬝ᵥ End8.generatorI q.val = 0 := by
    simp [dotProduct,Fin.sum_univ_succ,End8.generatorI]
    ring
  have hL : leftGen q.val ⬝ᵥ End8.generatorI q.val = z q.val := by
    simp [dotProduct,Fin.sum_univ_succ,End8.generatorI,z]
    ring
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  ring

theorem dot_J (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ Gauge9.generatorJ q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (p^2 * m q.val * quotient a (W q.val)) * y q.val := by
  have hK : Hopf.generator q.val ⬝ᵥ Gauge9.generatorJ q.val = 0 := by
    simp [dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
    ring
  have hL : leftGen q.val ⬝ᵥ Gauge9.generatorJ q.val = y q.val := by
    simp [dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ,y]
    ring
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  ring

end Twisted.Glide
end

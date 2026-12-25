import FamCoframe

/-! Cartan's torsion equations on the spin sphere for the perturbed forms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Glide
open Coframe

def omega (a p : ℝ) (x u : Atlas.X) : ℝ :=
  -2 * i x u + 2 * p^2 * quotient a (W x) * z x / (1 + p^2 * cap a (W x)) *
    (m x * k x u + y x * j x u)

variable {a : ℝ}

theorem cap_coefficient (ha : 0 < a) (p : ℝ) (x : Atlas.X) :
    1 + p^2 * cap a (W x) = 1 + p^2 * quotient a (W x) * (y x^2 + m x^2) := by
  rw [mul_assoc]
  exact congrArg (fun t => 1 + p^2 * t) (quotient_mul_W ha x).symm

theorem smooth_beta (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => beta a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X =>
      quotient a (1-z r.2.1^2)) :=
    (quotient_smooth ha n).comp (f := fun r : ℝ × Atlas.X × Atlas.X =>
      1-z r.2.1^2) (by unfold z; fun_prop)
  simp [beta,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
  unfold m radialZ
  fun_prop

theorem smooth_omega (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => omega a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => W r.2.1) :=
    (smooth_W n).comp (f := fun r : ℝ × Atlas.X × Atlas.X => r.2.1) (by fun_prop)
  have hq := (quotient_smooth ha n).comp h
  have hc := (cap_smooth a n).comp h
  simp only [Function.comp_def] at hq hc
  simp [omega,dotProduct,Fin.sum_univ_succ,i,j,k,Gauge9.generatorJ,End8.generatorI]
  unfold z y m
  fun_prop (disch := first | exact (velocity_rate_pos _ _ _).ne' | intro u; exact (velocity_rate_pos _ _ _).ne')

theorem omega_field (a p : ℝ) (q : Label) : omega a p q.val (field a p q.val) = 0 := by
  rw [omega,i,j,k,dotProduct_comm (End8.generatorI _),dotProduct_comm (Gauge9.generatorJ _),
    dotProduct_comm (Hopf.generator _),dot_I,dot_J,dot_K]
  have hd := velocity_rate_pos a p q.val
  by_cases h : a ≤ 0
  · have hz : cap a (W q.val) = 0 := by
      have hw : 0 ≤ W q.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact Real.smoothTransition.zero_of_nonpos
        (by linarith [div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw) h])
    simp [quotient,hz]
  · have he := cap_coefficient (lt_of_not_ge h) p q.val
    rw [he] at hd ⊢
    field_simp
    ring

theorem omega_vertical (a p : ℝ) (q : Label) :
    omega a p q.val (End8.generatorI q.val) = -2 := by
  have hi : i q.val (End8.generatorI q.val) = 1 := by
    apply Eq.trans _ q.property
    simp [i,dotProduct,Fin.sum_univ_succ,End8.generatorI]
    ring
  have hj : j q.val (End8.generatorI q.val) = 0 := by
    simp [j,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
    ring
  have hk : k q.val (End8.generatorI q.val) = 0 := by
    simp [k,dotProduct,Fin.sum_univ_succ,End8.generatorI]
    ring
  simp [omega,hi,hj,hk]

theorem alpha_vertical (a p : ℝ) (x : Atlas.X) :
    alpha a p x (End8.generatorI x) = 0 := by
  simp [alpha,dotProduct,Fin.sum_univ_succ,radialZ,End8.generatorI]
  ring

theorem beta_vertical (a p : ℝ) (x : Atlas.X) :
    beta a p x (End8.generatorI x) = 0 := by
  simp [beta,dotProduct,Fin.sum_univ_succ,radialZ,End8.generatorI,Gauge9.generatorJ]
  ring

theorem cartan_alpha (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dAlpha a p q.val u v = omega a p q.val u * beta a p q.val v -
      omega a p q.val v * beta a p q.val u := by
  have hd := velocity_rate_pos a p q.val
  rw [cap_coefficient ha] at hd
  rw [dAlpha_formula ha,K q _ _ hu hv, Y q _ hu,Y q _ hv,omega,omega,beta,beta,
    Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold j
  field_simp
  ring

theorem cartan_beta (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dBeta a p q.val u v = -omega a p q.val u * alpha a p q.val v +
      omega a p q.val v * alpha a p q.val u := by
  have hd := velocity_rate_pos a p q.val
  rw [cap_coefficient ha] at hd
  rw [dBeta_formula ha,J q _ _ hu hv, M q _ hu,M q _ hv,omega,omega,alpha,alpha,
    Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold k
  field_simp
  ring

theorem coframe_area (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    alpha a p q.val u * beta a p q.val v - alpha a p q.val v * beta a p q.val u =
      (1 + p^2 * cap a (W q.val)) * (k q.val u * j q.val v - k q.val v * j q.val u) := by
  rw [alpha,alpha,beta,beta,Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold j k
  ring

end Twisted.Glide
end

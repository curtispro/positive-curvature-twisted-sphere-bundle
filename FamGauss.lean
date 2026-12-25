import FamCartan

/-! Curvature of the spin connection from its explicit ambient derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Glide
open Coframe

def radialRate (a p w : ℝ) := 1 + p^2 * cap a w
def rho (a p w : ℝ) := 2 * p^2 * quotient a w / radialRate a p w
def eta (x u : Atlas.X) := m x * k x u + y x * j x u
def weightZ (a p : ℝ) (x : Atlas.X) := rho a p (W x) * z x

def dOmega (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => omega a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => omega a p (x + s • v) u) 0

def gauss (a p : ℝ) (x : Atlas.X) :=
  4 / radialRate a p (W x)^2 +
    8 * z x^2 * deriv (radialRate a p) (W x) / radialRate a p (W x)^3

theorem omega_eta (a p : ℝ) (x u : Atlas.X) :
    omega a p x u = -2 * i x u + weightZ a p x * eta x u := by
  unfold omega weightZ rho radialRate eta
  ring

theorem radialRate_pos (a p w : ℝ) : 0 < radialRate a p w :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem radialRate_smooth (a p : ℝ) (n : ℕ) : ContDiff ℝ n (radialRate a p) :=
  contDiff_const.add (contDiff_const.mul (cap_smooth a n))

variable {a : ℝ}

theorem rho_smooth (ha : 0 < a) (p : ℝ) (n : ℕ) : ContDiff ℝ n (rho a p) :=
  (contDiff_const.mul (quotient_smooth ha n)).div (radialRate_smooth _ _ n)
    (fun _ => (radialRate_pos _ _ _).ne')

theorem rho_mul (ha : 0 < a) (p w : ℝ) :
    w * rho a p w = 2 - 2 / radialRate a p w := by
  have hh : quotient a w * w = cap a w := by
    by_cases h : w = 0
    · rw [h,cap_zero ha (by linarith),mul_zero]
    exact div_mul_cancel₀ _ h
  have hd := radialRate_pos a p w
  unfold rho
  field_simp
  unfold radialRate
  linear_combination p^2 * hh

theorem rho_deriv (ha : 0 < a) (p w : ℝ) :
    rho a p w + w * deriv (rho a p) w =
      2 * deriv (radialRate a p) w / radialRate a p w ^ 2 := by
  have hr := ((rho_smooth ha p 1).differentiable (by simp) w).hasDerivAt
  have hA := ((radialRate_smooth a p 1).differentiable (by simp) w).hasDerivAt
  have hx := (hasDerivAt_id' w).fun_mul hr
  have hy := ((hasDerivAt_const w (2:ℝ)).fun_div hA (radialRate_pos a p w).ne').const_sub 2
  have he := (hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
    (rho_mul ha p x).symm)).unique hy
  simpa only [one_mul,zero_mul,zero_sub,neg_div,neg_neg] using he

theorem dir_W (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    HasDerivAt (fun s : ℝ => W (q.val + s • u)) (-4*z q.val*radialZ q.val u) 0 := by
  apply (((dir_y q.val u).fun_pow 2).fun_add ((dir_m q.val u).fun_pow 2)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_smul,add_zero,Y q u hu,M q u hu,Z q u hu]
  ring

theorem dir_weightZ (ha : 0 < a) (p : ℝ) (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    HasDerivAt (fun s : ℝ => weightZ a p (q.val + s • u))
      ((2*rho a p (W q.val) - 4*z q.val^2 * deriv (rho a p) (W q.val))*radialZ q.val u) 0 := by
  have hr := ((rho_smooth ha p 1).differentiable (by simp)
    (W (q.val+(0:ℝ) • u))).hasDerivAt.comp 0 (dir_W q u hu)
  apply (hr.fun_mul (dir_z q.val u)).congr_deriv
  simp
  ring

theorem dir_I (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => i (x + s • u) v) (i u v) 0 := by
  have he (s : ℝ) : End8.generatorI (x + s • u) =
      End8.generatorI x + s • End8.generatorI u := by
    funext r
    fin_cases r <;> simp [End8.generatorI] <;> ring
  simp_rw [i,he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (End8.generatorI u ⬝ᵥ v)).const_add
      (End8.generatorI x ⬝ᵥ v)

def etaPrime (x u v : Atlas.X) :=
  2*radialM x u*k x v + m x*k u v + (2*radialY x u*j x v + y x*j u v)

theorem dir_eta (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => eta (x + s • u) v) (etaPrime x u v) 0 := by
  apply (((dir_m x u).fun_mul (dir_K x u v)).fun_add
    ((dir_y x u).fun_mul (dir_J x u v))).congr_deriv
  simp [etaPrime,j,k]

theorem dir_omega (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) :
    deriv (fun s : ℝ => omega a p (q.val + s • u) v) 0 =
      -2 * i u v + ((2*rho a p (W q.val) - 4*z q.val^2 * deriv (rho a p) (W q.val)) *
        radialZ q.val u * eta q.val v + weightZ a p q.val * etaPrime q.val u v) := by
  simp_rw [omega_eta]
  apply HasDerivAt.deriv
  apply (((dir_I q.val u v).const_mul (-2)).fun_add
    ((dir_weightZ ha p q u hu).fun_mul (dir_eta q.val u v))).congr_deriv
  simp


def area (x u v : Atlas.X) := k x u*j x v - k x v*j x u

theorem i_area (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    i u v = area q.val u v := by
  calc
    _ = (∑ r, q.val r^2) * i u v - (q.val ⬝ᵥ u)*i q.val v + i q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; ring
    _ = _ := by
      simp [area,j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      ring

theorem dEta (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    etaPrime q.val u v - etaPrime q.val v u = -4 * z q.val * area q.val u v := by
  have hk : k u v = _ := K q u v hu hv
  have hk' : k v u = _ := K q v u hv hu
  have hj : j u v = _ := J q u v hu hv
  have hj' : j v u = _ := J q v u hv hu
  rw [etaPrime,etaPrime,M q _ hu,M q _ hv,Y q _ hu,Y q _ hv,hk,hk',hj,hj',area]
  ring

theorem radialZ_eta (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    radialZ q.val u * eta q.val v - radialZ q.val v * eta q.val u =
      W q.val * area q.val u v := by
  rw [Z q _ hu,Z q _ hv,eta,eta,W,area]
  ring

theorem gauss_coefficient (ha : 0 < a) (p : ℝ) (x : Atlas.X) :
    -4 + (2*rho a p (W x) - 4*z x^2*deriv (rho a p) (W x))*W x -
      4*z x*weightZ a p x = -gauss a p x * radialRate a p (W x) := by
  have hd := radialRate_pos a p (W x)
  unfold weightZ
  calc
    _ = -4/radialRate a p (W x) -
        8*z x^2*deriv (radialRate a p) (W x) / radialRate a p (W x)^2 := by
      linear_combination 2 * rho_mul ha p (W x) - 4*z x^2 * rho_deriv ha p (W x)
    _ = _ := by
      unfold gauss
      field_simp
      ring

theorem cartan_omega (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dOmega a p q.val u v = -gauss a p q.val *
      (alpha a p q.val u * beta a p q.val v - alpha a p q.val v * beta a p q.val u) := by
  rw [coframe_area ha p q u v hu hv]
  change _ = -gauss a p q.val * (radialRate a p (W q.val) * area q.val u v)
  rw [← mul_assoc,← gauss_coefficient ha,dOmega,dir_omega ha p q u v hu, dir_omega ha p q v u hv,
    i_area q u v hu hv, i_area q v u hv hu]
  have h : area q.val v u = -area q.val u v := by unfold area; ring
  rw [h]
  linear_combination
    (2*rho a p (W q.val) - 4*z q.val^2*deriv (rho a p) (W q.val)) *
      radialZ_eta q u v hu hv + weightZ a p q.val * dEta q u v hu hv


theorem radialRate_deriv (a p w : ℝ) :
    deriv (radialRate a p) w = p^2 * deriv (cap a) w := by
  exact ((((cap_smooth a 1).differentiable (by simp) w).hasDerivAt.const_mul
    (p^2)).const_add 1).deriv

theorem gauss_pos (ha : 0 < a) (p : ℝ) (x : Atlas.X) : 0 < gauss a p x := by
  have hc : Monotone (cap a) := by
    intro u v huv
    apply Real.smoothTransition.monotone
    exact sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv (by norm_num : (0:ℝ) ≤ 2)) ha.le) le_rfl
  have hd := radialRate_pos a p (W x)
  have hr : 0 ≤ deriv (cap a) (W x) := hc.deriv_nonneg
  rw [gauss,radialRate_deriv]
  positivity

theorem gauss_round (a : ℝ) (x : Atlas.X) : gauss a 0 x = 4 := by
  simp [gauss,radialRate_deriv,radialRate]

theorem gauss_smooth (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun r : Params => gauss a r.1 r.2) := by
  have hc : ContDiff ℝ n (deriv (cap a)) := by
    apply ContDiff.deriv'
    simpa using cap_smooth a (n+1)
  have hw : ContDiff ℝ n (fun r : Params => W r.2) := (smooth_W n).comp contDiff_snd
  have hr : ContDiff ℝ n (fun r : Params => radialRate a r.1 (W r.2)) :=
    contDiff_const.add ((show ContDiff ℝ n (fun r : Params => r.1^2) by fun_prop).mul
      ((cap_smooth a n).comp hw))
  have he : ContDiff ℝ n (fun r : Params => deriv (cap a) (W r.2)) := hc.comp hw
  have hn (r : Params) : 0 < radialRate a r.1 (W r.2) := radialRate_pos _ _ _
  simp_rw [gauss,radialRate_deriv]
  unfold z
  fun_prop (disch := first | intro r; exact pow_ne_zero _ (hn r).ne' | exact pow_ne_zero _ (hn _).ne')

end Twisted.Glide
end

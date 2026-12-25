import FamAdaptive
import FamCartan

/-! The four cylinder covectors before the normal-angle perturbations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Glide.Mix
open Hopf

def T (_a _p : ℝ) (_z : Params) : Params →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ Atlas.X

def K (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := alpha a p z.2 u.2
  map_add' u v := by simp [alpha,dotProduct_add,radialZ]; ring
  map_smul' c u := by simp [alpha,dotProduct_smul,radialZ]; ring

def I (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := -omega a p z.2 u.2 / 2
  map_add' u v := by simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; ring
  map_smul' c u := by simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_smul]; ring

def J (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := beta a p z.2 u.2
  map_add' u v := by simp [beta,dotProduct_add,radialZ]; ring
  map_smul' c u := by simp [beta,dotProduct_smul,radialZ]; ring

theorem T_apply (a p : ℝ) (z v : Params) : T a p z v = v.1 := rfl
theorem K_apply (a p : ℝ) (z v : Params) : K a p z v = alpha a p z.2 v.2 := rfl
theorem I_apply (a p : ℝ) (z v : Params) : I a p z v = -omega a p z.2 v.2 / 2 := rfl
theorem J_apply (a p : ℝ) (z v : Params) : J a p z v = beta a p z.2 v.2 := rfl

theorem T_time (a p : ℝ) (z : Params) : T a p z (1,0) = 1 := rfl
theorem K_time (a p : ℝ) (z : Params) : K a p z (1,0) = 0 := by
  simp [K_apply,alpha,radialZ]
theorem I_time (a p : ℝ) (z : Params) : I a p z (1,0) = 0 := by
  simp [I_apply,omega,Coframe.i,Coframe.j,Coframe.k]
theorem J_time (a p : ℝ) (z : Params) : J a p z (1,0) = 0 := by
  simp [J_apply,beta,radialZ]

theorem T_field (a p t : ℝ) (q : Label) : T a p (t,q.val) (0,field a p q.val) = 0 := rfl
theorem K_field {a : ℝ} (ha : 0 < a) (p t : ℝ) (q : Label) :
    K a p (t,q.val) (0,field a p q.val) = 1 := alpha_field ha p q
theorem I_field (a p t : ℝ) (q : Label) : I a p (t,q.val) (0,field a p q.val) = 0 := by
  simp [I_apply,omega_field]
theorem J_field (a p t : ℝ) (q : Label) : J a p (t,q.val) (0,field a p q.val) = 0 :=
  beta_field a p q

theorem T_smooth {a : ℝ} (_ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => T a p z.1 z.2) := by
  simp only [T_apply]
  fun_prop

theorem K_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => K a p z.1 z.2) :=
  (smooth_alpha ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2)) (by fun_prop)

theorem I_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => I a p z.1 z.2) :=
  ((smooth_omega ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2))
    (by fun_prop)).neg.div_const 2

theorem J_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => J a p z.1 z.2) :=
  (smooth_beta ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2)) (by fun_prop)

theorem I_round (a : ℝ) (z v : Params) : I a 0 z v = σ₁ z.2 v.2 := by
  simp [I_apply,omega,Coframe.i,dotProduct,Fin.sum_univ_succ,End8.generatorI,σ₁]
  ring

theorem J_round (a : ℝ) (z v : Params) : J a 0 z v = σ₂ z.2 v.2 := by
  simp [J_apply,beta,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ,σ₂]
  ring

theorem K_round (a : ℝ) (z v : Params) : K a 0 z v = σ₃ z.2 v.2 := by
  simp [K_apply,alpha,dotProduct,Fin.sum_univ_succ,σ₃]
  ring

end Twisted.Glide.Mix
end

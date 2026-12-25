import FamTautological

/-! The base metric in latitude-longitude coordinates, including the scale 1/4. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Glide.Base
open Real

def polar (θ l : ℝ) : V :=
  ![sin θ * cos l / 2, sin θ * sin l / 2, cos θ / 2]
def dθ (θ l : ℝ) : V :=
  ![cos θ * cos l / 2, cos θ * sin l / 2, -sin θ / 2]
def dl (θ l : ℝ) : V :=
  ![-sin θ * sin l / 2, sin θ * cos l / 2, 0]

theorem polar_dθ (θ l : ℝ) : HasDerivAt (fun u => polar u l) (dθ θ l) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((hasDerivAt_sin θ).mul_const (cos l)).div_const 2
  · exact ((hasDerivAt_sin θ).mul_const (sin l)).div_const 2
  · exact (hasDerivAt_cos θ).div_const 2

theorem polar_dl (θ l : ℝ) : HasDerivAt (polar θ) (dl θ l) l := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((hasDerivAt_cos l).const_mul (sin θ)).div_const 2).congr_deriv
    simp [dl]
  · exact ((hasDerivAt_sin l).const_mul (sin θ)).div_const 2
  · exact hasDerivAt_const l (cos θ/2)

theorem polar_unit (θ l : ℝ) : polar θ l ⬝ᵥ polar θ l = 1/4 := by
  simp [polar,dotProduct,Fin.sum_univ_succ]
  linear_combination (sin θ ^ 2 / 4) * sin_sq_add_cos_sq l + (1/4) * sin_sq_add_cos_sq θ

theorem meridian_polar (θ l : ℝ) :
    meridian ((2:ℝ) • polar θ l) = (-2 * sin θ) • dθ θ l := by
  funext i
  fin_cases i <;> simp [meridian,polar,dθ]
  · ring
  · ring
  linear_combination -sin_sq_add_cos_sq θ

theorem stretch_dθ {a : ℝ} (ha : 0 < a) (p θ l : ℝ) :
    stretch a p ((2:ℝ) • polar θ l) (dθ θ l) =
      (1 + p^2 * cap a (sin θ ^ 2)) • dθ θ l := by
  have hs : 1 - (((2:ℝ) • polar θ l) 2)^2 = sin θ^2 := by
    simp [polar]
    nlinarith [sin_sq_add_cos_sq θ]
  have hr := scale_rate ha p ((2:ℝ) • polar θ l)
  rw [rate,hs] at hr
  rw [stretch,meridian_polar,smul_smul,←hr,add_smul,one_smul]
  have h : dθ θ l 2 = -sin θ/2 := rfl
  rw [h]
  congr 2
  ring

theorem stretch_dl (a p θ l : ℝ) :
    stretch a p ((2:ℝ) • polar θ l) (dl θ l) = dl θ l :=
  stretch_orthogonal _ _ _ _ rfl

theorem polar_metric {a : ℝ} (ha : 0 < a) (p θ l : ℝ) :
    let b := polar θ l
    let u := deriv (fun t => polar t l) θ
    let w := deriv (polar θ) l
    metric a p b u u = (1 + p^2 * cap a (sin θ ^ 2))^2 / 4 ∧
    metric a p b u w = 0 ∧ metric a p b w w = sin θ ^ 2 / 4 := by
  have hθ : dθ θ l ⬝ᵥ dθ θ l = 1/4 := by
    simp [dθ,dotProduct,Fin.sum_univ_succ]
    linear_combination (cos θ ^ 2 / 4) * sin_sq_add_cos_sq l + (1/4) * sin_sq_add_cos_sq θ
  have hm : dθ θ l ⬝ᵥ dl θ l = 0 := by
    simp [dθ,dl,dotProduct,Fin.sum_univ_succ]
    ring
  have hl : dl θ l ⬝ᵥ dl θ l = sin θ ^ 2 / 4 := by
    simp [dl,dotProduct,Fin.sum_univ_succ]
    linear_combination (sin θ ^ 2 / 4) * sin_sq_add_cos_sq l
  dsimp only
  rw [(polar_dθ θ l).deriv,(polar_dl θ l).deriv]
  simp only [metric,stretch_dθ ha,stretch_dl,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hθ,hm,hl,mul_zero,and_self,and_true]
  ring

end Twisted.Glide.Base
end

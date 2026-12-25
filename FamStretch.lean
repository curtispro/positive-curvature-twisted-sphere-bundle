import FamHopfBase

/-! The meridional rescaling on the actual radius-1/2 sphere. At a point b
    its outward unit normal is n = 2b. The rescaling acts by 1 + p²χ in
    the meridian direction and by 1 on its orthogonal complement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Glide.Base

def meridian (n : V) : V := ![0,0,1] - n 2 • n

def scale (a p : ℝ) (n : V) := p^2 * quotient a (1 - n 2 ^ 2)
def rate (a p : ℝ) (n : V) := 1 + p^2 * cap a (1 - n 2 ^ 2)
def stretch (a p : ℝ) (n u : V) := u + (scale a p n * u 2) • meridian n
def shrink (a p : ℝ) (n u : V) := u - (scale a p n / rate a p n * u 2) • meridian n

def metric (a p : ℝ) (b u w : V) :=
  stretch a p ((2:ℝ) • b) u ⬝ᵥ stretch a p ((2:ℝ) • b) w

theorem metric_project (a p : ℝ) (x : Atlas.X) (u w : V) :
    metric a p (project x) u w =
    stretch a p (normal x) u ⬝ᵥ stretch a p (normal x) w := by
  rw [metric, project, smul_smul]
  norm_num

theorem meridian_dot (n u : V) : u ⬝ᵥ meridian n = u 2 - n 2 * (u ⬝ᵥ n) := by
  simp [meridian,dotProduct,Fin.sum_univ_succ]
  ring

theorem meridian_height (n : V) : meridian n 2 = 1 - n 2 ^ 2 := by
  simp [meridian,sq]

theorem meridian_tangent {n : V} (hn : n ⬝ᵥ n = 1) : n ⬝ᵥ meridian n = 0 := by
  rw [meridian_dot,hn,mul_one,sub_self]

theorem rate_pos (a p : ℝ) (n : V) : 0 < rate a p n :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

variable {a : ℝ}

theorem scale_rate (ha : 0 < a) (p : ℝ) (n : V) :
    1 + scale a p n * (1 - n 2 ^ 2) = rate a p n := by
  unfold rate scale quotient
  by_cases h : 1 - n 2 ^ 2 = 0
  · rw [h,cap_zero ha (by linarith)]
    ring
  · rw [mul_assoc,div_mul_cancel₀ _ h]

theorem stretch_height (ha : 0 < a) (p : ℝ) (n u : V) :
    stretch a p n u 2 = rate a p n * u 2 := by
  simp only [stretch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,meridian_height]
  rw [← scale_rate ha]
  ring

theorem stretch_shrink (ha : 0 < a) (p : ℝ) (n u : V) :
    stretch a p n (shrink a p n u) = u := by
  have hh : shrink a p n u 2 = u 2 / rate a p n := by
    simp only [shrink,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,meridian_height]
    have h := rate_pos a p n
    field_simp
    linear_combination -u 2 * scale_rate ha p n
  rw [stretch,hh,shrink,mul_div_assoc',div_mul_eq_mul_div,sub_add_cancel]

theorem shrink_stretch (ha : 0 < a) (p : ℝ) (n u : V) :
    shrink a p n (stretch a p n u) = u := by
  rw [shrink,stretch_height ha,← mul_assoc,div_mul_cancel₀ _ (rate_pos a p n).ne',
    stretch,add_sub_cancel_right]

theorem shrink_tangent (a p : ℝ) {n u : V} (hn : n ⬝ᵥ n = 1) (hu : n ⬝ᵥ u = 0) :
    n ⬝ᵥ shrink a p n u = 0 := by
  simp only [shrink,dotProduct_sub,dotProduct_smul,hu,meridian_tangent hn,smul_zero,sub_zero]

theorem stretch_tangent (a p : ℝ) {n u : V} (hn : n ⬝ᵥ n = 1) (hu : n ⬝ᵥ u = 0) :
    n ⬝ᵥ stretch a p n u = 0 := by
  simp only [stretch,dotProduct_add,dotProduct_smul,hu,meridian_tangent hn,smul_zero,add_zero]

theorem stretch_eigen (ha : 0 < a) (p : ℝ) (n : V) :
    stretch a p n (meridian n) = rate a p n • meridian n := by
  rw [stretch,meridian_height,← scale_rate ha,add_smul,one_smul]

theorem stretch_orthogonal (a p : ℝ) (n u : V) (hu : u 2 = 0) :
    stretch a p n u = u := by simp [stretch,hu]

theorem stretch_add (a p : ℝ) (n u v : V) : stretch a p n (u+v) =
    stretch a p n u + stretch a p n v := by
  simp only [stretch,Pi.add_apply,mul_add,add_smul]
  abel

theorem stretch_smul (a p : ℝ) (n u : V) (t : ℝ) : stretch a p n (t • u) =
    t • stretch a p n u := by
  simp only [stretch,Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]
  rw [mul_left_comm]

theorem metric_pos (ha : 0 < a) (p : ℝ) (b : V) {u : V} (hu : u ≠ 0) :
    0 < metric a p b u u := by
  unfold metric
  apply lt_of_le_of_ne (by unfold dotProduct; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  apply Ne.symm
  rw [Ne,dotProduct_self_eq_zero]
  intro he
  have h := shrink_stretch ha p ((2:ℝ) • b) u
  rw [he] at h
  exact hu (by simpa [shrink] using h.symm)

theorem metric_symm (a p : ℝ) (b u w : V) : metric a p b u w = metric a p b w u :=
  dotProduct_comm _ _

theorem metric_add (a p : ℝ) (b u v w : V) :
    metric a p b (u+v) w = metric a p b u w + metric a p b v w := by
  simp only [metric,stretch_add,add_dotProduct]

theorem metric_smul (a p : ℝ) (b u w : V) (t : ℝ) :
    metric a p b (t • u) w = t * metric a p b u w := by
  simp only [metric,stretch_smul,smul_dotProduct,smul_eq_mul]

theorem stretch_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × V × V => stretch a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × V × V => quotient a (1 - r.2.1 2 ^ 2)) :=
    (quotient_smooth ha n).comp (f := fun r : ℝ × V × V => 1 - r.2.1 2 ^ 2) (by fun_prop)
  unfold stretch scale meridian
  fun_prop

theorem metric_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × V × V × V => metric a r.1 r.2.1 r.2.2.1 r.2.2.2) := by
  have hu := (stretch_smooth ha n).comp (f := fun r : ℝ × V × V × V =>
    (r.1, (2:ℝ) • r.2.1, r.2.2.1)) (by fun_prop)
  have hw := (stretch_smooth ha n).comp (f := fun r : ℝ × V × V × V =>
    (r.1, (2:ℝ) • r.2.1, r.2.2.2)) (by fun_prop)
  simp only [Function.comp_def] at hu hw
  simp [metric,dotProduct,Fin.sum_univ_succ]
  fun_prop

end Twisted.Glide.Base
end

import FamVelocity
import FamCocycle

/-! The pulled-back geodesic contact form, expressed in ambient coordinates.
    We use the extension 1 − z² of W off the sphere, so the cap derivative
    cancels in the alternating derivative of the form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Glide
open Return7

/-- Half of the derivative of the height function. -/
def radialZ (x u : Atlas.X) : ℝ :=
  x 1*u 3 + x 3*u 1 - x 0*u 2 - x 2*u 0

def radialY (x u : Atlas.X) : ℝ :=
  x 2*u 3 + x 3*u 2 + x 0*u 1 + x 1*u 0

def radialM (x u : Atlas.X) : ℝ :=
  x 0*u 0 - x 1*u 1 - x 2*u 2 + x 3*u 3

def alpha (a p : ℝ) (x u : Atlas.X) : ℝ :=
  Hopf.generator x ⬝ᵥ u + p^2 * quotient a (1-z x^2) * y x * radialZ x u

def dAlpha (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => alpha a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => alpha a p (x + s • v) u) 0

theorem one_sub_z (q : Label) : 1-z q.val^2 = W q.val := by linarith only [unit q]

theorem quotient_mul_W {a : ℝ} (ha : 0 < a) (x : Atlas.X) :
    quotient a (W x) * W x = cap a (W x) := by
  unfold quotient
  by_cases h : W x = 0
  · rw [h,cap_zero ha (by linarith),mul_zero]
  · exact div_mul_cancel₀ _ h

theorem radialZ_field (a p : ℝ) (x : Atlas.X) :
    radialZ x (field a p x) = (1 + p^2 * cap a (W x))⁻¹ * y x := by
  simp [radialZ,field,y]
  ring

theorem radialY_field (a p : ℝ) (x : Atlas.X) :
    radialY x (field a p x) = -(1 + p^2 * cap a (W x))⁻¹ * z x := by
  simp [radialY,field,z]
  ring

theorem alpha_left (a p : ℝ) (x : Atlas.X) : alpha a p x (leftGen x) = m x := by
  simp [alpha,radialZ,m,dotProduct,Fin.sum_univ_succ]
  ring

theorem alpha_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    alpha a p q.val (field a p q.val) = 1 := by
  rw [alpha,one_sub_z,radialZ_field,dotProduct_comm,dot_K]
  have h := quotient_mul_W ha q.val
  unfold W at h
  have hd := velocity_rate_pos a p q.val
  field_simp
  unfold W
  linear_combination p^2 * h

theorem smooth_alpha {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => alpha a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X =>
      quotient a (1-z r.2.1^2)) :=
    (quotient_smooth ha n).comp (f := fun r : ℝ × Atlas.X × Atlas.X =>
      1-z r.2.1^2) (by unfold z; fun_prop)
  simp [alpha,dotProduct,Fin.sum_univ_succ]
  unfold y radialZ
  fun_prop

theorem dir_z (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => z (x + s • u)) (2*radialZ x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply ((((h 1).fun_mul (h 3)).fun_sub ((h 0).fun_mul (h 2))).const_mul 2).congr_deriv
  unfold radialZ
  ring

theorem dir_y (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => y (x + s • u)) (2*radialY x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply ((((h 2).fun_mul (h 3)).fun_add ((h 0).fun_mul (h 1))).const_mul 2).congr_deriv
  unfold radialY
  ring

theorem dir_K (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => Hopf.generator (x + s • u) ⬝ᵥ v)
      (Hopf.generator u ⬝ᵥ v) 0 := by
  have he (s : ℝ) : Hopf.generator (x + s • u) = Hopf.generator x + s • Hopf.generator u := by
    funext i
    fin_cases i <;> simp <;> ring
  simp_rw [he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (Hopf.generator u ⬝ᵥ v)).const_add
      (Hopf.generator x ⬝ᵥ v)

theorem dir_radialZ (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => radialZ (x + s • u) v) (radialZ u v) 0 := by
  have he (s : ℝ) : radialZ (x + s • u) v = radialZ x v + s * radialZ u v := by
    simp [radialZ]
    ring
  simp_rw [he]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (radialZ u v)).const_add (radialZ x v)

theorem dir_alpha {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    deriv (fun s : ℝ => alpha a p (x + s • u) v) 0 =
      Hopf.generator u ⬝ᵥ v + p^2 * (deriv (quotient a) (1-z x^2) *
      (-2*z x*(2*radialZ x u))*y x*radialZ x v + quotient a (1-z x^2) *
      (2*radialY x u*radialZ x v+y x*radialZ u v)) := by
  have hz := ((dir_z x u).fun_pow 2).const_sub 1
  have hq := ((quotient_smooth ha 1).differentiable (by simp)
    (1-z (x+(0:ℝ) • u)^2)).hasDerivAt.comp 0 hz
  have hd := (dir_K x u v).fun_add
    (((hq.const_mul (p^2)).fun_mul (dir_y x u)).fun_mul (dir_radialZ x u v))
  apply HasDerivAt.deriv
  apply hd.congr_deriv
  simp
  ring


theorem dAlpha_formula {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    dAlpha a p x u v =
      2 * (Hopf.generator u ⬝ᵥ v + p^2 * quotient a (1-z x^2) *
        (radialY x u * radialZ x v - radialY x v * radialZ x u)) := by
  have hk : Hopf.generator v ⬝ᵥ u = -(Hopf.generator u ⬝ᵥ v) := by
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  have hr : radialZ v u = radialZ u v := by unfold radialZ; ring
  rw [dAlpha,dir_alpha ha,dir_alpha ha,hk,hr]
  ring

theorem radial_energy (q : Label) (v : Atlas.X) :
    z q.val * radialZ q.val v + y q.val * radialY q.val v + m q.val * radialM q.val v =
      q.val ⬝ᵥ v := by
  calc
    _ = (∑ i, q.val i ^ 2) * (q.val ⬝ᵥ v) := by
      simp [z,y,m,radialZ,radialY,radialM,dotProduct,Fin.sum_univ_succ]
      ring
    _ = _ := by rw [q.property,one_mul]

theorem generator_field (a p : ℝ) (x v : Atlas.X) :
    Hopf.generator (field a p x) ⬝ᵥ v =
      -(1 + p^2 * cap a (W x))⁻¹ *
        (x ⬝ᵥ v + p^2 * m x * quotient a (W x) * radialM x v) := by
  simp [field,radialM,dotProduct,Fin.sum_univ_succ]
  ring

/-- The velocity annihilates the derivative of the 1-form on tangent vectors. -/
theorem dAlpha_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label)
    (v : Atlas.X) (hv : q.val ⬝ᵥ v = 0) :
    dAlpha a p q.val (field a p q.val) v = 0 := by
  rw [dAlpha_formula ha,one_sub_z,radialY_field,radialZ_field,generator_field,hv]
  have h := radial_energy q v
  rw [hv] at h
  linear_combination -2*(1+p^2*cap a (W q.val))⁻¹*p^2*quotient a (W q.val) * h

theorem reeb {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    HasDerivAt (fun s => (flow a p s q).val) (field a p q.val) 0 ∧
    field a p q.val ⬝ᵥ q.val = 0 ∧ alpha a p q.val (field a p q.val) = 1 ∧
    ∀ v : Atlas.X, q.val ⬝ᵥ v = 0 → dAlpha a p q.val (field a p q.val) v = 0 :=
  ⟨flow_deriv ha p q, field_tangent a p q.val, alpha_field ha p q, dAlpha_field ha p q⟩


theorem dAlpha_IJ {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    dAlpha a p q.val (End8.generatorI q.val) (Gauge9.generatorJ q.val) =
      -2 * (1 + p^2 * quotient a (W q.val) * m q.val ^ 2) := by
  have hk : Hopf.generator (End8.generatorI q.val) ⬝ᵥ Gauge9.generatorJ q.val = -1 := by
    calc
      _ = -(∑ i, q.val i ^ 2) := by
        simp [dotProduct,End8.generatorI,Gauge9.generatorJ,Fin.sum_univ_succ]
        ring
      _ = _ := by rw [q.property]
  have hi : radialY q.val (End8.generatorI q.val) = m q.val := by
    simp [radialY,End8.generatorI,m]
    ring
  have hj : radialZ q.val (Gauge9.generatorJ q.val) = -m q.val := by
    simp [radialZ,Gauge9.generatorJ,m]
    ring
  have hz : radialZ q.val (End8.generatorI q.val) = 0 := by
    simp [radialZ,End8.generatorI]
    ring
  rw [dAlpha_formula ha,one_sub_z,hk,hi,hj,hz]
  ring

/-- The contact volume evaluated on the velocity and two tangent vectors. -/
theorem contact {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    let x := q.val
    let f := field a p x
    let i := End8.generatorI x
    let j := Gauge9.generatorJ x
    x ⬝ᵥ f = 0 ∧ x ⬝ᵥ i = 0 ∧ x ⬝ᵥ j = 0 ∧
      alpha a p x f * dAlpha a p x i j - alpha a p x i * dAlpha a p x f j +
        alpha a p x j * dAlpha a p x f i < 0 := by
  have hi : q.val ⬝ᵥ End8.generatorI q.val = 0 := by
    simp [dotProduct,End8.generatorI,Fin.sum_univ_succ]
    ring
  have hj : q.val ⬝ᵥ Gauge9.generatorJ q.val = 0 := by
    simp [dotProduct,Gauge9.generatorJ,Fin.sum_univ_succ]
    ring
  have hw : 0 ≤ W q.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq : 0 ≤ quotient a (W q.val) :=
    div_nonneg (Real.smoothTransition.nonneg _) hw
  refine ⟨(dotProduct_comm _ _).trans (field_tangent _ _ _),hi,hj,?_⟩
  rw [alpha_field ha,dAlpha_field ha p q _ hi,dAlpha_field ha p q _ hj,dAlpha_IJ ha]
  simp only [mul_zero, sub_zero, add_zero, one_mul]
  exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem flow_deriv_at {a : ℝ} (ha : 0 < a) (p t : ℝ) (q : Label) :
    HasDerivAt (fun s => (flow a p s q).val) (field a p (flow a p t q).val) t := by
  have hd : HasDerivAt (fun s => (flow a p s (flow a p t q)).val)
      (field a p (flow a p t q).val) (t-t) := by
    rw [sub_self]
    exact flow_deriv ha p _
  have he := hd.scomp t (h := fun s => s - t) ((hasDerivAt_id' t).sub_const t)
  rw [one_smul] at he
  apply he.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by
    simp only [Function.comp_apply, ← flow_add ha, sub_add_cancel]

end Twisted.Glide
end

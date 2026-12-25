import Twisted
import Section6

/-!
# Sections 2 to 4 and 13. A fixed-frame argument.
All comparisons are with real coefficients of the atlas metric. This is a
conditional theorem. The specific global coframes and the identities with
the cylinder and spin-flow data are separate geometric obligations.
-/

/-! ## Sec3Round -/

/-! The unflattened round reference in Section 3.

The variable z is tan²(t/2). The adjusted off-diagonal entry is C₁ − C₃.
The computations start from the cyclic curvature block formulas and use
ordinary derivatives of the rational profile functions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundBlocks

def U (z : ℝ) := z * (z + 4)
def V (z : ℝ) := 4*z + 1
def L (z : ℝ) := z^2 + 4*z + 1
def w (z : ℝ) := z * (1+z)^2
def E (z : ℝ) := U z * L z
def u (z : ℝ) := U z / L z
def v (z : ℝ) := V z / L z
def F (z : ℝ) := Real.sqrt (u z * v z)
def J (z : ℝ) := 6*z*(2*z^3 + 11*z^2 + 18*z + 4)
def S (z : ℝ) :=
  -2*w z*(E z - (z+2)*deriv E z + (z+2)^2) - deriv w z*(z+2)*E z
def p (z : ℝ) :=
  4 + 146*z + 958*z^2 + 2258*z^3 + 2266*z^4 + 1232*z^5 + 336*z^6

theorem pos {z : ℝ} (hz : 0 < z) :
    0 < U z ∧ 0 < V z ∧ 0 < L z ∧ 0 < w z ∧ 0 < E z ∧
    0 < u z ∧ 0 < v z ∧ 0 < F z ∧ 0 < p z := by
  unfold F u v E U V L w p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> positivity

private theorem mul4 (z : ℝ) : deriv (HMul.hMul (4:ℝ)) z = 4 := by
  simpa using ((hasDerivAt_id' z).const_mul 4).deriv

private theorem add1 (z : ℝ) : deriv (HAdd.hAdd (1:ℝ)) z = 1 :=
  ((hasDerivAt_id' z).const_add 1).deriv

theorem deriv_E (z : ℝ) : deriv E z = 4*z^3 + 24*z^2 + 34*z + 4 := by
  unfold E U L
  simp (disch := fun_prop) only [mul4, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    deriv_const, deriv_id'']
  norm_num
  ring

theorem deriv_w (z : ℝ) : deriv w z = (1+z)*(1+3*z) := by
  unfold w
  simp (disch := fun_prop) only [add1, deriv_fun_mul, deriv_fun_pow,
    deriv_id'']
  norm_num
  ring

/-- The cleared identity holds on the entire real line. -/
theorem cleared (z : ℝ) :
    4*z*(4+5*z)*(V z)^2*S z - 2*w z*(J z)^2 =
      2*(1+z)*p z*z^3*(z+4) := by
  rw [S, deriv_E, deriv_w]
  unfold E U V L w J p
  ring

/-- Differentiation with respect to the increasing radial parameter. -/
def dot (f : ℝ → ℝ) (z : ℝ) := Real.sqrt (w z) * deriv f z
def p₁ (z : ℝ) := Real.sqrt (w z)*(z+2)/E z
def p₂ (z : ℝ) := -Real.sqrt (w z)*z*(2*z+1)/(V z * L z)
def R₁ (z : ℝ) := -dot p₁ z - (p₁ z)^2

theorem p₁_formula {z : ℝ} (hz : 0 < z) : p₁ z = dot u z / (2*u z) := by
  unfold p₁ dot u E U L
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [mul4, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    deriv_const, deriv_id'']
  norm_num
  field_simp
  ring

theorem p₂_formula {z : ℝ} (hz : 0 < z) : p₂ z = dot v z / (2*v z) := by
  unfold p₂ dot v V L
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [mul4, deriv_fun_add, deriv_fun_pow,
    deriv_const, deriv_id'']
  norm_num
  field_simp
  ring

theorem R₁_formula {z : ℝ} (hz : 0 < z) : R₁ z = S z / (2*(E z)^2) := by
  obtain ⟨_,_,_,hw,hE,_⟩ := pos hz
  have hwd := (show DifferentiableAt ℝ w z by unfold w; fun_prop).hasDerivAt
  have hEd := (show DifferentiableAt ℝ E z by unfold E U L; fun_prop).hasDerivAt
  have hd := (((hwd.sqrt hw.ne').fun_mul ((hasDerivAt_id' z).add_const 2)).fun_div hEd hE.ne').deriv
  unfold R₁ dot p₁ S
  rw [hd]
  have hs := Real.sqrt_pos.mpr hw
  field_simp
  rw [Real.sq_sqrt hw.le]
  ring

/-- Cyclic curvature formulas for (i,j,k), writing λᵢ = dⱼ + dₖ − dᵢ. -/
def cyclicA (di dj dk pj pk : ℝ) :=
  2*di*(dj+dk-di) - (dk+di-dj)*(di+dj-dk) - pj*pk

def cyclicC (di dj dk pi pj pk : ℝ) :=
  2*di*pi - (di+dj-dk)*pj - (dk+di-dj)*pk

/-- When the squared orbit lengths are a, b, 1, each dᵢ is the
corresponding squared length divided by their common product √(ab). -/
def tangential (a b D q : ℝ) := cyclicA (a/D) (b/D) (1/D) q 0
def adjusted (a b D r q : ℝ) :=
  cyclicC (a/D) (b/D) (1/D) r q 0 - cyclicC (1/D) (a/D) (b/D) 0 r q

def A₁ (z : ℝ) := tangential (u z) (v z) (F z) (p₂ z)
def A₃ (z : ℝ) := cyclicA (1/F z) (u z/F z) (v z/F z) (p₁ z) (p₂ z)
def B₁ (z : ℝ) := adjusted (u z) (v z) (F z) (p₁ z) (p₂ z)

private theorem F_square {z : ℝ} (hz : 0 < z) :
    (F z)^2 = u z * v z := by
  obtain ⟨_,_,_,_,_,hu,hv,_⟩ := pos hz
  exact Real.sq_sqrt (mul_pos hu hv).le

theorem A₁_formula {z : ℝ} (hz : 0 < z) :
    A₁ z = 4*z*(4+5*z)/(U z * V z) := by
  obtain ⟨hU,hV,hL,_,_,_,_,hF,_⟩ := pos hz
  have he : A₁ z = (4*u z - 2*u z*(1-v z) - 3*(u z)^2 + (1-v z)^2)/(F z)^2 := by
    unfold A₁ tangential cyclicA
    field_simp
    ring
  rw [he, F_square hz]
  unfold u v
  field_simp
  unfold U V L
  ring

theorem A₃_formula {z : ℝ} (hz : 0 < z) :
    A₃ z = 12*z^2/(U z * V z) - p₁ z*p₂ z := by
  obtain ⟨hU,hV,hL,_,_,_,_,hF,_⟩ := pos hz
  have he : A₃ z = ((u z + (1-v z))^2 - 4*(1-v z))/(F z)^2 - p₁ z*p₂ z := by
    unfold A₃ cyclicA
    field_simp
    ring
  rw [he, F_square hz]
  congr 1
  unfold u v
  field_simp
  unfold U V L
  ring

theorem B₁_formula {z : ℝ} (hz : 0 < z) :
    B₁ z = (Real.sqrt (w z) * J z / (U z * V z * (L z)^2)) / F z := by
  obtain ⟨hU,hV,hL,_,_,_,_,hF,_⟩ := pos hz
  have he : B₁ z = ((3*u z + 1 - v z)*p₁ z + 2*(1-u z)*p₂ z)/F z := by
    unfold B₁ adjusted cyclicC
    field_simp
    ring
  rw [he]
  congr 1
  unfold u v p₁ p₂ E
  field_simp
  unfold U V L J
  ring

theorem B₁_square {z : ℝ} (hz : 0 < z) :
    (B₁ z)^2 = w z * (J z)^2 / ((U z)^3 * (V z)^3 * (L z)^2) := by
  obtain ⟨hU,hV,hL,hw,_⟩ := pos hz
  rw [B₁_formula hz, div_pow, div_pow, mul_pow, Real.sq_sqrt hw.le, F_square hz]
  unfold u v
  field_simp

theorem determinant {z : ℝ} (hz : 0 < z) :
    A₁ z * R₁ z - (B₁ z)^2 = (1+z)*p z/((z+4)^2 * (4*z+1)^3 * (L z)^2) := by
  obtain ⟨hU,hV,hL,_⟩ := pos hz
  rw [A₁_formula hz, R₁_formula hz, B₁_square hz]
  unfold E
  calc
    _ = (4*z*(4+5*z)*(V z)^2*S z - 2*w z*(J z)^2) /
        (2*(U z)^3*(V z)^3*(L z)^2) := by field_simp
    _ = _ := by
      rw [cleared]
      unfold U V
      field_simp

theorem positive_entries {z : ℝ} (hz : 0 < z) :
    0 < A₁ z ∧ 0 < A₁ z * R₁ z - (B₁ z)^2 ∧ 0 < A₃ z := by
  obtain ⟨hU,hV,hL,hw,hE,_,_,_,hp⟩ := pos hz
  rw [determinant hz, A₁_formula hz, A₃_formula hz]
  have h₁ : 0 < p₁ z := by unfold p₁; positivity
  have h₂ : p₂ z < 0 := by
    unfold p₂
    rw [neg_mul, neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  exact ⟨by positivity, by positivity, sub_pos.mpr ((mul_neg_of_pos_of_neg h₁ h₂).trans
    (by positivity))⟩

def form (A B R x y : ℝ) := A*x^2 + 2*B*x*y + R*y^2

theorem form_pos {A B R x y : ℝ} (ha : 0 < A) (hd : 0 < A*R - B^2)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < form A B R x y := by
  have he : A * form A B R x y = (A*x + B*y)^2 + (A*R-B^2)*y^2 := by
    unfold form
    ring
  by_cases hy : y = 0
  · have hx := hne.resolve_right (not_not.mpr hy)
    simpa only [form, hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      mul_pos ha (sq_pos_of_ne_zero hx)
  · apply pos_of_mul_pos_right _ ha.le
    rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

theorem first_block_positive {z x y : ℝ} (hz : 0 < z) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < form (A₁ z) (B₁ z) (R₁ z) x y :=
  form_pos (positive_entries hz).1 (positive_entries hz).2.1 hne

/-! Reflection of the radial parameter. -/

open Filter Topology

def A₂ (z : ℝ) := tangential (v z) (u z) (F z) (p₁ z)
def B₂ (z : ℝ) := adjusted (v z) (u z) (F z) (p₂ z) (p₁ z)
def R₂ (z : ℝ) := -dot p₂ z - (p₂ z)^2

theorem u_inv {z : ℝ} (hz : 0 < z) : u z⁻¹ = v z := by
  unfold u v U V L
  field_simp
  ring

theorem v_inv {z : ℝ} (hz : 0 < z) : v z⁻¹ = u z := by
  rw [← u_inv (inv_pos.mpr hz), inv_inv]

theorem speed {z : ℝ} (hz : 0 < z) :
    Real.sqrt (w z) = Real.sqrt z * (1+z) := by
  rw [w, Real.sqrt_mul hz.le, Real.sqrt_sq (by positivity : 0 ≤ 1+z)]

theorem speed_inv {z : ℝ} (hz : 0 < z) :
    Real.sqrt (w z⁻¹) = Real.sqrt (w z) / z^2 := by
  have he : w z⁻¹ = w z / (z^2)^2 := by
    unfold w
    field_simp
    ring
  rw [he, Real.sqrt_div (by unfold w; positivity), Real.sqrt_sq (sq_nonneg z)]

theorem p₁_inv {z : ℝ} (hz : 0 < z) : p₁ z⁻¹ = -p₂ z := by
  unfold p₁ p₂ E U V L
  rw [speed_inv hz]
  field_simp
  ring

theorem p₂_inv {z : ℝ} (hz : 0 < z) : p₂ z⁻¹ = -p₁ z := by
  have he := p₁_inv (inv_pos.mpr hz)
  rw [inv_inv] at he
  rw [he, neg_neg]

theorem p₁_diff {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ p₁ z := by
  obtain ⟨_,_,_,hw,hE,_⟩ := pos hz
  have hwd : DifferentiableAt ℝ w z := by unfold w; fun_prop
  have hEd : DifferentiableAt ℝ E z := by unfold E U L; fun_prop
  exact ((hwd.sqrt hw.ne').mul (differentiableAt_id.add_const 2)).div hEd hE.ne'

theorem R₁_inv {z : ℝ} (hz : 0 < z) : R₁ z⁻¹ = R₂ z := by
  have he : -p₂ =ᶠ[𝓝 z] p₁ ∘ (fun t : ℝ => t⁻¹) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact (p₁_inv ht).symm
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1 / z^2) z :=
    (hasDerivAt_id' z).inv hz.ne'
  have hd := ((p₁_diff (inv_pos.mpr hz)).hasDerivAt.comp z hi).congr_of_eventuallyEq he
  have h₂ : deriv p₂ z = deriv p₁ z⁻¹ / z^2 := by
    have hh := hd.deriv
    rw [deriv.neg] at hh
    have hn := congrArg Neg.neg hh
    rw [neg_neg] at hn
    rw [hn]
    ring
  unfold R₁ R₂ dot
  rw [p₁_inv hz, speed_inv hz, h₂]
  ring

theorem reflection {z : ℝ} (hz : 0 < z) :
    A₁ z⁻¹ = A₂ z ∧ B₁ z⁻¹ = -B₂ z ∧ R₁ z⁻¹ = R₂ z := by
  have hF : F z⁻¹ = F z := by unfold F; rw [u_inv hz, v_inv hz, mul_comm]
  refine ⟨?_,?_,R₁_inv hz⟩
  · unfold A₁ A₂ tangential cyclicA
    rw [u_inv hz, v_inv hz, hF]
    ring
  · unfold B₁ B₂ adjusted cyclicC
    rw [u_inv hz, v_inv hz, hF, p₁_inv hz, p₂_inv hz]
    ring

theorem second_block_positive {z x y : ℝ} (hz : 0 < z) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < form (A₂ z) (B₂ z) (R₂ z) x y := by
  obtain ⟨ha,hb,hr⟩ := reflection hz
  obtain ⟨hp,hd,_⟩ := positive_entries (inv_pos.mpr hz)
  rw [ha, hb, hr, neg_sq] at hd
  rw [ha] at hp
  exact form_pos hp hd hne

/-- All five coefficients on the complement of the distinguished plane.
The order is (e₂∧e₃, T∧e₁, e₃∧e₁, T∧e₂, e₁∧e₂). -/
def complement (z x y a b c : ℝ) :=
  form (A₁ z) (B₁ z) (R₁ z) x y + form (A₂ z) (B₂ z) (R₂ z) a b + A₃ z*c^2

theorem complement_positive {z x y a b c : ℝ} (hz : 0 < z)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < complement z x y a b c := by
  have hh := (positive_entries hz).2.2
  have h₁ : 0 ≤ form (A₁ z) (B₁ z) (R₁ z) x y := by
    by_cases h : x ≠ 0 ∨ y ≠ 0
    · exact (first_block_positive hz h).le
    push Not at h
    simp [form, h.1, h.2]
  have h₂ : 0 ≤ form (A₂ z) (B₂ z) (R₂ z) a b := by
    by_cases h : a ≠ 0 ∨ b ≠ 0
    · exact (second_block_positive hz h).le
    push Not at h
    simp [form, h.1, h.2]
  unfold complement
  have h₃ := mul_nonneg hh.le (sq_nonneg c)
  rcases hne with h | h | h | h | h
  · linarith only [first_block_positive hz (Or.inl h : x ≠ 0 ∨ y ≠ 0),h₂,h₃]
  · linarith only [first_block_positive hz (Or.inr h : x ≠ 0 ∨ y ≠ 0),h₂,h₃]
  · linarith only [second_block_positive hz (Or.inl h : a ≠ 0 ∨ b ≠ 0),h₁,h₃]
  · linarith only [second_block_positive hz (Or.inr h : a ≠ 0 ∨ b ≠ 0),h₁,h₃]
  · exact add_pos_of_nonneg_of_pos (add_nonneg h₁ h₂) (mul_pos hh (sq_pos_of_ne_zero h))

/-! Identification of the rational parameter with the original radial
coordinate and of the two orbit lengths with the reference profile. -/

def coord (t : ℝ) := Real.tan (t/2)^2
def profile (t : ℝ) :=
  Real.sqrt (1 - Real.cos (t/2)^4 / (1 + (1:ℝ)/2 * Real.sin t^2))

theorem coord_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) : 0 < coord t :=
  sq_pos_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1)
    (div_lt_div_of_pos_right ht.2 (by norm_num)))

private theorem half_cos_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    0 < Real.cos (t/2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private theorem half_ratio {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    1 + coord t = 1 / Real.cos (t/2)^2 := by
  have hc := half_cos_pos ht
  rw [coord, Real.tan_eq_sin_div_cos]
  field_simp
  linarith [Real.sin_sq_add_cos_sq (t/2)]

theorem coord_deriv {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    HasDerivAt coord (Real.sqrt (w (coord t))) t := by
  have h := (Real.hasDerivAt_tan (half_cos_pos ht).ne').comp t ((hasDerivAt_id' t).div_const 2)
  apply (h.fun_pow 2).congr_deriv
  rw [speed (coord_pos ht), half_ratio ht, coord,
    Real.sqrt_sq (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1)
      (div_lt_div_of_pos_right ht.2 (by norm_num))).le]
  simp only [Function.comp_apply]
  ring

theorem coord_reflect (t : ℝ) : coord (Real.pi - t) = (coord t)⁻¹ := by
  rw [coord, coord, sub_div, Real.tan_pi_div_two_sub, inv_pow]

theorem profile_eq {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    profile t = Real.sqrt (u (coord t)) := by
  have hz := coord_pos ht
  have hc := half_cos_pos ht
  have hcos : Real.cos (t/2)^2 = 1/(1+coord t) := by
    rw [half_ratio ht, one_div, one_div, inv_inv]
  have hsin : Real.sin t^2 = 4*coord t/(1+coord t)^2 := by
    have hdouble : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
      simpa only [show 2*(t/2) = t by ring] using Real.sin_two_mul (t/2)
    rw [hdouble, mul_pow, mul_pow, hcos,
      show Real.sin (t/2)^2 = 1 - 1/(1+coord t) by
        rw [← hcos]; linarith [Real.sin_sq_add_cos_sq (t/2)]]
    field_simp
    ring
  unfold profile
  rw [show Real.cos (t/2)^4 = (Real.cos (t/2)^2)^2 by ring, hcos, hsin]
  congr 1
  unfold u U L
  field_simp
  ring

theorem profile_reflected {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    profile (Real.pi-t) = Real.sqrt (v (coord t)) := by
  have hr : Real.pi - t ∈ Set.Ioo (0:ℝ) Real.pi :=
    ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  rw [profile_eq hr, coord_reflect, u_inv (coord_pos ht)]

private theorem length_deriv {f a r : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo (0:ℝ) Real.pi, f t = Real.sqrt (a (coord t)))
    (ha : ∀ z : ℝ, 0 < z → 0 < a z)
    (hd : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ a z)
    (hr : ∀ z : ℝ, 0 < z → r z = dot a z / (2*a z))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    HasDerivAt f (r (coord t) * f t) t := by
  have hz := coord_pos ht
  have hp := ha _ hz
  have hs := Real.sqrt_pos.mpr hp
  have he : f =ᶠ[𝓝 t] (fun y => Real.sqrt (a (coord y))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact hf y hy
  have h := ((hd _ hz).hasDerivAt.comp t (coord_deriv ht)).sqrt hp.ne'
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp only [Function.comp_apply, hf t ht, hr _ hz, dot]
  field_simp
  rw [Real.sq_sqrt hp.le]

private theorem length_jet {f a r : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo (0:ℝ) Real.pi, f t = Real.sqrt (a (coord t)))
    (ha : ∀ z : ℝ, 0 < z → 0 < a z)
    (hd : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ a z)
    (hr : ∀ z : ℝ, 0 < z → r z = dot a z / (2*a z))
    (hdr : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ r z)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    0 < f t ∧ deriv f t / f t = r (coord t) ∧
    -deriv (deriv f) t / f t = -dot r (coord t) - (r (coord t))^2 := by
  have hz := coord_pos ht
  have hpos : 0 < f t := by rw [hf t ht]; exact Real.sqrt_pos.mpr (ha _ hz)
  have h := length_deriv hf ha hd hr ht
  have he : deriv f =ᶠ[𝓝 t] fun y => r (coord y) * f y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (length_deriv hf ha hd hr hy).deriv
  have h₂ := (((hdr _ hz).hasDerivAt.comp t (coord_deriv ht)).fun_mul h).congr_of_eventuallyEq he
  refine ⟨hpos, by rw [h.deriv, mul_div_cancel_right₀ _ hpos.ne'], ?_⟩
  rw [h₂.deriv]
  simp only [dot, Function.comp_apply]
  field_simp
  ring

theorem first_length_jet {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    0 < profile t ∧ deriv profile t / profile t = p₁ (coord t) ∧
    -deriv (deriv profile) t / profile t = R₁ (coord t) := by
  refine length_jet (a := u) (r := p₁) (fun _ h => profile_eq h)
    (fun _ h => (pos h).2.2.2.2.2.1) ?_ (fun _ h => p₁_formula h) (fun _ h => p₁_diff h) ht
  intro z hz
  unfold u U L
  fun_prop (disch := positivity)

def reflected (t : ℝ) := profile (Real.pi - t)

theorem second_length_jet {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) :
    0 < reflected t ∧ deriv reflected t / reflected t = p₂ (coord t) ∧
    -deriv (deriv reflected) t / reflected t = R₂ (coord t) := by
  refine length_jet (a := v) (r := p₂) (fun _ h => profile_reflected h)
    (fun _ h => (pos h).2.2.2.2.2.2.1) ?_ (fun _ h => p₂_formula h) ?_ ht
  · intro z hz
    unfold v V L
    fun_prop (disch := positivity)
  · intro z hz
    have hw := (pos hz).2.2.2.1
    unfold p₂ V L
    have hwd : DifferentiableAt ℝ w z := by unfold w; fun_prop
    fun_prop (disch := positivity)

/-- Evaluation of the three adjusted cyclic blocks on the complement of
T∧e₃, directly in the two lengths and their radial derivatives. -/
def referenceForm (t x y a b c : ℝ) : ℝ :=
  let d₁ := profile t / reflected t
  let d₂ := reflected t / profile t
  let d₃ := 1 / (profile t * reflected t)
  let r := deriv profile t / profile t
  let q := deriv reflected t / reflected t
  let C₃ := cyclicC d₃ d₁ d₂ 0 r q
  form (cyclicA d₁ d₂ d₃ q 0) (cyclicC d₁ d₂ d₃ r q 0 - C₃)
      (-deriv (deriv profile) t / profile t) x y +
    form (cyclicA d₂ d₃ d₁ 0 r) (cyclicC d₂ d₃ d₁ q 0 r - C₃)
      (-deriv (deriv reflected) t / reflected t) a b +
    cyclicA d₃ d₁ d₂ r q * c^2

theorem referenceForm_eq {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi) (x y a b c : ℝ) :
    referenceForm t x y a b c = complement (coord t) x y a b c := by
  obtain ⟨hf,h₁,hR₁⟩ := first_length_jet ht
  obtain ⟨hg,h₂,hR₂⟩ := second_length_jet ht
  obtain ⟨_,_,_,_,_,hu,hv,_⟩ := pos (coord_pos ht)
  have huv : profile t * reflected t = F (coord t) := by
    rw [profile_eq ht, reflected, profile_reflected ht, F, Real.sqrt_mul hu.le]
  have hd₁ : profile t / reflected t = u (coord t) / F (coord t) := by
    have hs : profile t ^ 2 = u (coord t) := by rw [profile_eq ht, Real.sq_sqrt hu.le]
    rw [← huv, ← hs]
    field_simp
  have hd₂ : reflected t / profile t = v (coord t) / F (coord t) := by
    have hs : reflected t ^ 2 = v (coord t) := by
      rw [reflected, profile_reflected ht, Real.sq_sqrt hv.le]
    rw [← huv, ← hs]
    field_simp
  simp only [referenceForm, hd₁, hd₂, huv, h₁, h₂, hR₁, hR₂, complement,
    A₁, A₂, B₁, B₂, A₃, adjusted, tangential]
  have hA (i j k m n : ℝ) : cyclicA i j k m n = cyclicA i k j n m := by
    unfold cyclicA
    ring
  have hC (i j k l m n : ℝ) : cyclicC i j k l m n = cyclicC i k j l n m := by
    unfold cyclicC
    ring
  rw [hA _ _ _ 0 (p₁ (coord t)), hC _ _ _ (p₂ (coord t)) 0 (p₁ (coord t))]
  have he := hC (1/F (coord t)) (u (coord t)/F (coord t))
    (v (coord t)/F (coord t)) 0 (p₁ (coord t)) (p₂ (coord t))
  rw [he]

/-- Pointwise positive definiteness for the full five-dimensional
complement in the open unflattened reference cylinder. -/
theorem reference_positive {t x y a b c : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < referenceForm t x y a b c := by
  rw [referenceForm_eq ht]
  exact complement_positive (coord_pos ht) hne

/-! A uniform lower bound on every fixed compact interior band. -/

private theorem trace_pos {A B R : ℝ} (ha : 0 < A) (hd : 0 < A*R-B^2) :
    0 < A+R :=
  add_pos ha (pos_of_mul_pos_right ((sq_nonneg B).trans_lt (sub_pos.mp hd)) ha.le)

theorem form_lower {A B R : ℝ} (ha : 0 < A) (hd : 0 < A*R-B^2) (x y : ℝ) :
    (A*R-B^2)/(A+R) * (x^2+y^2) ≤ form A B R x y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (trace_pos ha hd)]
  unfold form
  linarith only [sq_nonneg (A*x+B*y), sq_nonneg (B*x+R*y)]

def rate (z : ℝ) := (A₁ z * R₁ z - (B₁ z)^2)/(A₁ z + R₁ z)
def lower (z : ℝ) := min (rate z) (min (rate z⁻¹) (A₃ z))

theorem lower_pos {z : ℝ} (hz : 0 < z) : 0 < lower z := by
  have hr {x : ℝ} (hx : 0 < x) : 0 < rate x := by
    obtain ⟨ha,hd,_⟩ := positive_entries hx
    exact div_pos hd (trace_pos ha hd)
  exact lt_min (hr hz) (lt_min (hr (inv_pos.mpr hz)) (positive_entries hz).2.2)

theorem complement_lower {z : ℝ} (hz : 0 < z) (x y a b c : ℝ) :
    lower z * (x^2+y^2+a^2+b^2+c^2) ≤ complement z x y a b c := by
  obtain ⟨ha,hd,_⟩ := positive_entries hz
  obtain ⟨ha',hd',_⟩ := positive_entries (inv_pos.mpr hz)
  obtain ⟨he,hf,hg⟩ := reflection hz
  have h₁ : lower z * (x^2+y^2) ≤ form (A₁ z) (B₁ z) (R₁ z) x y :=
    (mul_le_mul_of_nonneg_right (show lower z ≤ rate z from min_le_left _ _)
      (by positivity)).trans (form_lower ha hd x y)
  have h₂ : lower z * (a^2+b^2) ≤ form (A₂ z) (B₂ z) (R₂ z) a b := by
    have hh : lower z ≤ rate z⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ a^2+b^2)).trans
    unfold rate
    rw [he,hf,hg,neg_sq]
    rw [he,hf,hg,neg_sq] at hd'
    rw [he] at ha'
    exact form_lower ha' hd' a b
  have h₃ : lower z ≤ A₃ z := (min_le_right _ _).trans (min_le_right _ _)
  unfold complement
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg c)]

theorem rate_continuous {z : ℝ} (hz : 0 < z) : ContinuousAt rate z := by
  have ht := trace_pos (positive_entries hz).1 (positive_entries hz).2.1
  have hD : ContinuousAt (fun x => A₁ x*R₁ x - (B₁ x)^2) z := by
    have h : ContinuousAt
        (fun x => (1+x)*p x/((x+4)^2 * (4*x+1)^3 * (L x)^2)) z := by
      unfold p L
      fun_prop (disch := positivity)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact determinant hx
  have hA : ContinuousAt A₁ z := by
    have h : ContinuousAt (fun x => 4*x*(4+5*x)/(U x * V x)) z := by
      unfold U V
      fun_prop (disch := positivity)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact A₁_formula hx
  have hR : ContinuousAt R₁ z := by
    have h : ContinuousAt (fun x => S x / (2*(E x)^2)) z := by
      simp only [S, deriv_w, deriv_E]
      unfold E w U L
      fun_prop (disch := positivity)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact R₁_formula hx
  exact hD.div (hA.add hR) ht.ne'

theorem lower_continuous {z : ℝ} (hz : 0 < z) : ContinuousAt lower z := by
  have h₃ : ContinuousAt A₃ z := by
    have h : ContinuousAt (fun x => 12*x^2/(U x * V x) - p₁ x*p₂ x) z := by
      unfold p₁ p₂ E w U V L
      fun_prop (disch := positivity)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact A₃_formula hx
  have hi : ContinuousAt (fun x : ℝ => rate x⁻¹) z :=
    (rate_continuous (inv_pos.mpr hz)).comp (continuousAt_id.inv₀ hz.ne')
  exact (rate_continuous hz).inf (hi.inf h₃)

/-- The unflattened estimate is uniform on a compact interior band,
with a constant allowed to depend on the band. -/
theorem interior_band {K : Set ℝ} (hc : IsCompact K) (hs : K ⊆ Set.Ioo 0 Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ x y a b c : ℝ,
      δ * (x^2+y^2+a^2+b^2+c^2) ≤ referenceForm t x y a b c := by
  by_cases hn : K.Nonempty
  · have h : ContinuousOn (lower ∘ coord) K := by
      intro t ht
      exact ((lower_continuous (coord_pos (hs ht))).comp
        (coord_deriv (hs ht)).continuousAt).continuousWithinAt
    obtain ⟨t₀,h₀,hmin⟩ := hc.exists_isMinOn hn h
    refine ⟨lower (coord t₀), lower_pos (coord_pos (hs h₀)), ?_⟩
    intro t ht x y a b c
    rw [referenceForm_eq (hs ht)]
    exact (mul_le_mul_of_nonneg_right (hmin ht) (by positivity)).trans
      (complement_lower (coord_pos (hs ht)) x y a b c)
  · exact ⟨1,zero_lt_one,fun t ht => (hn ⟨t,ht⟩).elim⟩

end Twisted.RoundBlocks

/-! ## Sec3Trace -/

/-!
# Normal trace and the pure curvature block at a core

Fix orthonormal coordinates with the two normal directions first. For an
orthonormal frame spanning a plane, its normal trace is the squared norm
of the projection of both frame vectors onto the normal plane. The trace
minus one equals the difference of the two squared pure minors. This
gives a quantitative estimate for planes of small curvature.

The curvature block inequalities below are hypotheses on the curvature
at the point. No formula for the curvature of a metric is assumed by the
linear algebra identity.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.PureTrace

abbrev V := Fin 4 → ℝ

def normSq (x : V) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
def dot (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
def normalMinor (x y : V) : ℝ := x 0 * y 1 - x 1 * y 0
def baseMinor (x y : V) : ℝ := x 2 * y 3 - x 3 * y 2
def trace (x y : V) : ℝ := x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2

variable {x y : V} {c K : ℝ}

theorem normSq_sum (x : V) : normSq x = ∑ i : Fin 4, x i ^ 2 := by
  simp [Fin.sum_univ_succ]
  change normSq x = x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2))
  unfold normSq
  ring

theorem dot_sum (x y : V) : dot x y = ∑ i : Fin 4, x i * y i := by
  simp [Fin.sum_univ_succ]
  change dot x y = x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3))
  unfold dot
  ring

/-- Complementary two by two Gram determinants before normalization. -/
theorem pure_identity (x y : V) :
    normalMinor x y ^ 2 - baseMinor x y ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * normSq y + (y 0 ^ 2 + y 1 ^ 2) * normSq x -
      normSq x * normSq y - 2 * (x 0 * y 0 + x 1 * y 1) * dot x y + dot x y ^ 2 := by
  unfold normalMinor baseMinor normSq dot
  ring

theorem trace_identity (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0) :
    trace x y - 1 = normalMinor x y ^ 2 - baseMinor x y ^ 2 := by
  rw [pure_identity,hx,hy,hxy,trace]
  ring

theorem trace_of_minors (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hn : normalMinor x y = 0) (hb : baseMinor x y = 0) :
    trace x y = 1 := by
  apply sub_eq_zero.mp
  rw [trace_identity hx hy hxy,hn,hb,sub_self]

theorem trace_estimate (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0) :
    |trace x y - 1| ≤ normalMinor x y ^ 2 + baseMinor x y ^ 2 := by
  rw [trace_identity hx hy hxy,abs_le]
  constructor <;> linarith only [sq_nonneg (normalMinor x y),sq_nonneg (baseMinor x y)]

theorem trace_curvature_bound (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hc : 0 < c) (hl : c * (normalMinor x y ^ 2 + baseMinor x y ^ 2) ≤ K) :
    |trace x y - 1| ≤ K / c := by
  rw [le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_left (trace_estimate hx hy hxy) hc.le).trans hl

theorem minors_of_nonpos (hc : 0 < c)
    (hl : c * (normalMinor x y ^ 2 + baseMinor x y ^ 2) ≤ K) (hk : K ≤ 0) :
    normalMinor x y = 0 ∧ baseMinor x y = 0 := by
  have h := nonpos_of_mul_nonpos_right (hl.trans hk) hc
  exact ⟨by nlinarith only [h,sq_nonneg (baseMinor x y)],
    by nlinarith only [h,sq_nonneg (normalMinor x y)]⟩

theorem trace_of_nonpos (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hc : 0 < c) (hl : c * (normalMinor x y ^ 2 + baseMinor x y ^ 2) ≤ K)
    (hk : K ≤ 0) : trace x y = 1 := by
  obtain ⟨hn,hb⟩ := minors_of_nonpos hc hl hk
  exact trace_of_minors hx hy hxy hn hb

/-- The determinant divided by the trace bounds the smaller eigenvalue.
The proof applies to arbitrary real arguments and uses two squares. -/
theorem block_lower {A B D : ℝ} (htr : 0 < A + D) (s t : ℝ) :
    ((A * D - B ^ 2) / (A + D)) * (s ^ 2 + t ^ 2) ≤
      A * s ^ 2 + 2 * B * s * t + D * t ^ 2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ htr]
  have e : (A * s ^ 2 + 2 * B * s * t + D * t ^ 2) * (A + D) -
      (A * D - B ^ 2) * (s ^ 2 + t ^ 2) =
      (A * s + B * t) ^ 2 + (B * s + D * t) ^ 2 := by ring
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem trace_of_block_nonpos {A B D : ℝ}
    (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hA : 0 < A) (hdet : 0 < A * D - B ^ 2)
    (hl : A * normalMinor x y ^ 2 + 2 * B * normalMinor x y * baseMinor x y +
      D * baseMinor x y ^ 2 ≤ K) (hk : K ≤ 0) : trace x y = 1 := by
  have hD : 0 < D :=
    pos_of_mul_pos_right (by linarith only [hdet,sq_nonneg B] : 0 < A * D) hA.le
  have ht := add_pos hA hD
  exact trace_of_nonpos hx hy hxy (div_pos hdet ht) ((block_lower ht _ _).trans hl) hk

/-- The limiting pure block in the round collar has determinant 1/4.
Changing the sign of either oriented area changes the sign of B. -/
theorem round_block_lower {B : ℝ} (hB : |B| = 3) (s t : ℝ) :
    (4 / 101) * (s ^ 2 + t ^ 2) ≤ 4 * s ^ 2 + 2 * B * s * t + (37 / 16) * t ^ 2 := by
  have hB' : B ^ 2 = 9 := by rw [← sq_abs, hB]; norm_num
  have h := block_lower (A := 4) (B := B) (D := 37 / 16) (by norm_num) s t
  rw [hB'] at h
  norm_num at h
  exact h

theorem round_trace_bound {B : ℝ}
    (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0) (hB : |B| = 3)
    (hl : 4 * baseMinor x y ^ 2 + 2 * B * baseMinor x y * normalMinor x y +
      (37 / 16) * normalMinor x y ^ 2 ≤ K) :
    |trace x y - 1| ≤ (101 / 4) * K := by
  have h := (round_block_lower hB _ _).trans hl
  rw [add_comm (baseMinor x y ^ 2)] at h
  have hh := trace_curvature_bound hx hy hxy (by norm_num : (0:ℝ) < 4/101) h
  convert hh using 1
  ring

/-! An alternative formulation uses only the restrictions of the normal
and base quadratic forms to the plane. It applies in any orthonormal
basis of the plane, without choosing coordinates adapted to the core. -/

def gramDet (a b d : ℝ) : ℝ := a * d - b ^ 2

theorem gramDet_nonneg {a b d : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + d * t ^ 2) :
    0 ≤ gramDet a b d := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hd : 0 ≤ d := by simpa using h 0 1
  have h₁ : 0 ≤ a * gramDet a b d := by
    convert h (-b) a using 1
    unfold gramDet
    ring
  have h₂ : 0 ≤ d * gramDet a b d := by
    convert h d (-b) using 1
    unfold gramDet
    ring
  rcases ha.eq_or_lt with ha' | ha'
  · rcases hd.eq_or_lt with hd' | hd'
    · have hplus := h 1 1
      have hminus := h 1 (-1)
      have hb : b = 0 := by linarith
      simp [gramDet, ← ha',hb]
    · exact nonneg_of_mul_nonneg_right h₂ hd'
  · exact nonneg_of_mul_nonneg_right h₁ ha'

theorem complementary_gram {a b d A B D : ℝ}
    (hu : a + A = 1) (hv : d + D = 1) (huv : b + B = 0) :
    a + d - 1 = gramDet a b d - gramDet A B D := by
  have hA : A = 1 - a := by linarith
  have hD : D = 1 - d := by linarith
  have hB : B = -b := by linarith
  rw [gramDet,gramDet,hA,hD,hB]
  ring

theorem trace_of_gram_nonpos {a b d A B D : ℝ}
    (hu : a + A = 1) (hv : d + D = 1) (huv : b + B = 0)
    (hn : 0 ≤ gramDet a b d) (hb : 0 ≤ gramDet A B D)
    (hc : 0 < c) (hl : c * (gramDet a b d + gramDet A B D) ≤ K)
    (hk : K ≤ 0) : a + d = 1 := by
  have hz := nonpos_of_mul_nonpos_right (hl.trans hk) hc
  linarith only [complementary_gram hu hv huv, hn, hb, hz]

/-- The base form is the difference between the metric and the normal
form, so its entries on an orthonormal plane are determined. -/
theorem trace_of_complement_nonpos {a b d : ℝ}
    (hn : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + d * t ^ 2)
    (hb : ∀ s t : ℝ, a * s ^ 2 + 2 * b * s * t + d * t ^ 2 ≤ s ^ 2 + t ^ 2)
    (hc : 0 < c)
    (hl : c * (gramDet a b d + gramDet (1-a) (-b) (1-d)) ≤ K)
    (hk : K ≤ 0) : a + d = 1 := by
  have hB : 0 ≤ gramDet (1-a) (-b) (1-d) := by
    apply gramDet_nonneg
    intro s t
    linarith only [hb s t]
  exact trace_of_gram_nonpos (by ring) (by ring) (by ring) (gramDet_nonneg hn) hB hc hl hk

/-- Some rotation of the frame consists of one pure normal vector
and one pure base vector, in this order. -/
def IsMixed (x y : V) : Prop :=
  ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    a * x 2 + b * y 2 = 0 ∧ a * x 3 + b * y 3 = 0 ∧
    a * y 0 - b * x 0 = 0 ∧ a * y 1 - b * x 1 = 0

private theorem align_base (hn : normalMinor x y = 0) (ht : trace x y = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      a * y 0 - b * x 0 = 0 ∧ a * y 1 - b * x 1 = 0 := by
  unfold normalMinor at hn
  unfold trace at ht
  by_cases h0 : x 0 ^ 2 + y 0 ^ 2 = 0
  · exact ⟨x 1,y 1,by linarith,by linarith,by ring⟩
  · let r := Real.sqrt (x 0 ^ 2 + y 0 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have he : r ^ 2 = x 0 ^ 2 + y 0 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨x 0 / r, y 0 / r, ?_, ?_, ?_⟩
    · rw [div_pow,div_pow,← add_div,← he,div_self (pow_ne_zero 2 hr.ne')]
    · field_simp
      ring
    · field_simp
      linarith only [hn]

theorem mixed_of_minors (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hn : normalMinor x y = 0) (hb : baseMinor x y = 0) : IsMixed x y := by
  have ht := trace_of_minors hx hy hxy hn hb
  obtain ⟨a,b,hu,h0,h1⟩ := align_base hn ht
  have he : (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 = 0 := by
    calc
      _ = a ^ 2 * normSq x + b ^ 2 * normSq y + 2*a*b * dot x y -
          (a ^ 2 + b ^ 2) * trace x y + (a * y 0 - b * x 0) ^ 2 +
          (a * y 1 - b * x 1) ^ 2 := by unfold normSq dot trace; ring
      _ = 0 := by rw [hx,hy,hxy,ht,h0,h1,hu]; linarith
  refine ⟨a,b,hu,?_,?_,h0,h1⟩
  · nlinarith only [he,sq_nonneg (a * x 3 + b * y 3)]
  · nlinarith only [he,sq_nonneg (a * x 2 + b * y 2)]

theorem IsMixed.minors (hm : IsMixed x y) :
    normalMinor x y = 0 ∧ baseMinor x y = 0 := by
  obtain ⟨a,b,hu,h2,h3,h0,h1⟩ := hm
  unfold normalMinor baseMinor
  constructor
  · linear_combination
      (a * x 0 + b * y 0) * h1 - (a * x 1 + b * y 1) * h0 -
      (x 0 * y 1 - x 1 * y 0) * hu
  · linear_combination
      (a * y 3 - b * x 3) * h2 - (a * y 2 - b * x 2) * h3 -
      (x 2 * y 3 - x 3 * y 2) * hu

/-- The algebraic core classification when the curvature is bounded
below by the pure block and vanishes on mixed planes. -/
theorem nonpos_iff_mixed (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hc : 0 < c) (hl : c * (normalMinor x y ^ 2 + baseMinor x y ^ 2) ≤ K)
    (hm : IsMixed x y → K = 0) : K ≤ 0 ↔ IsMixed x y := by
  refine ⟨fun hk => ?_, fun h => (hm h).le⟩
  obtain ⟨hn,hb⟩ := minors_of_nonpos hc hl hk
  exact mixed_of_minors hx hy hxy hn hb

/-- A common error bound for the three entries of the limiting block.
For errors smaller than 2/101 this still controls both pure minors. -/
theorem nearby_block_lower {r A B D : ℝ} (hr : 0 ≤ r)
    (hA : 4 - r ≤ A) (hB : |B| ≤ 3 + r) (hD : 37 / 16 - r ≤ D) (s t : ℝ) :
    (4 / 101 - 2 * r) * (s ^ 2 + t ^ 2) ≤
      A * s ^ 2 + 2 * B * s * t + D * t ^ 2 := by
  have h := round_block_lower (B := -3) (by norm_num) |s| |t|
  rw [sq_abs,sq_abs] at h
  have hcross : -(3 + r) * |s| * |t| ≤ B * s * t := by
    have h' : |B * s * t| ≤ (3 + r) * |s| * |t| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
        (abs_nonneg s)) (abs_nonneg t)
    simpa only [neg_mul] using (abs_le.mp h').1
  have herr := mul_nonneg hr (sq_nonneg (|s| - |t|))
  rw [sub_sq,sq_abs,sq_abs] at herr
  linarith only [h,hcross,herr,mul_le_mul_of_nonneg_right hA (sq_nonneg s),
    mul_le_mul_of_nonneg_right hD (sq_nonneg t)]

theorem nearby_trace_of_nonpos {r A B D : ℝ}
    (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hr : 0 ≤ r) (hr' : r < 2 / 101)
    (hA : 4 - r ≤ A) (hB : |B| ≤ 3 + r) (hD : 37 / 16 - r ≤ D)
    (hl : A * baseMinor x y ^ 2 + 2 * B * baseMinor x y * normalMinor x y +
      D * normalMinor x y ^ 2 ≤ K) (hk : K ≤ 0) : trace x y = 1 := by
  have h := (nearby_block_lower hr hA hB hD _ _).trans hl
  rw [add_comm (baseMinor x y ^ 2)] at h
  exact trace_of_nonpos hx hy hxy (by linarith : 0 < 4 / 101 - 2 * r) h hk

end Twisted.PureTrace
end

/-! ## Sec3Reversal -/

/-!
# Signed radial bounds at a collapsing orbit

In an adapted basis a mixed bivector is a 2-by-2 array. The first part
classifies the quadratic forms on these arrays that vanish on every rank-one
array. The second part gives signed-ray bounds with constants independent
of the choice of frame or background whenever the derivative bounds are.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Reversal
open Filter Topology Set MeasureTheory

abbrev Mixed := Matrix (Fin 2) (Fin 2) ℝ
abbrev Form := QuadraticForm ℝ Mixed

def box (a b c d : ℝ) : Mixed := !![a,b;c,d]

/-- The radial normal paired with the distinguished horizontal direction. -/
def radial : Mixed := box 1 0 0 0

/-- The complementary mixed bivector. -/
def opposite : Mixed := box 0 0 0 1

private def upper : Mixed := box 0 1 0 0
private def lower : Mixed := box 0 0 1 0

private theorem rank_zero {m : Mixed} (h : m.rank = 0) : m = 0 := by
  rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at h
  ext i j
  have hj : m.col j ∈ Submodule.span ℝ (Set.range m.col) :=
    Submodule.subset_span ⟨j,rfl⟩
  rw [h,Submodule.mem_bot] at hj
  exact congrFun hj i

private theorem box_outer {Q : Form} (h : ∀ m : Mixed, m.rank = 1 → Q m = 0)
    (r s x y : ℝ) : Q (box (r*x) (r*y) (s*x) (s*y)) = 0 := by
  have he : box (r*x) (r*y) (s*x) (s*y) = Matrix.vecMulVec ![r,s] ![x,y] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  have hr := Matrix.rank_vecMulVec_le ![r,s] ![x,y]
  rcases hr.eq_or_lt with hr|hr
  · exact h _ hr
  · rw [rank_zero (Nat.lt_one_iff.mp hr),Q.map_zero]

private theorem box_expansion {Q : Form} (h : ∀ m : Mixed, m.rank = 1 → Q m = 0)
    (a b c d : ℝ) :
    Q (box a b c d) =
      a*(c*Q.polarBilin radial lower + d*Q.polarBilin radial opposite) +
      b*(c*Q.polarBilin upper lower + d*Q.polarBilin upper opposite) := by
  have h₁ : a • radial + b • upper = box a b 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [box,radial,upper]
  have h₂ : c • lower + d • opposite = box 0 0 c d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [box,lower,opposite]
  have he : box a b c d = (a • radial + b • upper) + (c • lower + d • opposite) := by
    rw [h₁,h₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [box]
  have hz : Q (a • radial + b • upper) = 0 := by
    rw [h₁]
    simpa using box_outer h 1 0 a b
  have hw : Q (c • lower + d • opposite) = 0 := by
    rw [h₂]
    simpa using box_outer h 0 1 c d
  rw [he,QuadraticMap.map_add Q,hz,hw]
  simp only [zero_add, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right,smul_eq_mul]
  ring

/-- A quadratic form vanishing on all rank-one matrices is a multiple
of the determinant. In these coordinates one polar entry is the multiplier. -/
theorem multiple_of_det {Q : Form} (h : ∀ m : Mixed, m.rank = 1 → Q m = 0) (m : Mixed) :
    Q m = Q.polarBilin radial opposite * m.det := by
  have hc : Q.polarBilin radial lower = 0 := by
    have ht := box_outer h 1 1 1 0
    rw [box_expansion h] at ht
    simpa using ht
  have hd : Q.polarBilin upper opposite = 0 := by
    have ht := box_outer h 1 1 0 1
    rw [box_expansion h] at ht
    simpa using ht
  have he : Q.polarBilin upper lower = - Q.polarBilin radial opposite := by
    have ht := box_outer h 1 1 1 1
    rw [box_expansion h] at ht
    simp only [hc,hd,one_mul,zero_add,add_zero] at ht
    linarith only [ht]
  have hm : m = box (m 0 0) (m 0 1) (m 1 0) (m 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_fin_two]
  conv_lhs => rw [hm,box_expansion h,hc,hd,he]
  ring

theorem mixed_form_zero {Q : Form} (h : ∀ m : Mixed, m.rank = 1 → Q m = 0)
    (hk : Q.polarBilin radial opposite = 0) : Q = 0 := by
  apply QuadraticMap.ext
  intro m
  rw [multiple_of_det h,hk,zero_mul]
  rfl

/-- The determinant pairing has trivial radical. This uses a complementary
matrix for which polarization yields the sum of the four entry squares. -/
theorem zero_of_nonzero_radical {Q : Form} (h : ∀ m : Mixed, m.rank = 1 → Q m = 0)
    {m : Mixed} (hm : m ≠ 0) (hk : ∀ n, Q.polarBilin m n = 0) : Q = 0 := by
  let n := box (m 1 1) (-(m 1 0)) (-(m 0 1)) (m 0 0)
  have hsum : (m+n).det - m.det - n.det =
      m 0 0 ^ 2 + m 0 1 ^ 2 + m 1 0 ^ 2 + m 1 1 ^ 2 := by
    simp [Matrix.det_fin_two,n,box]
    ring
  have hn : (m+n).det - m.det - n.det ≠ 0 := by
    rw [hsum]
    intro hz
    apply hm
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply,Fin.zero_eta,Fin.mk_one]
      <;> nlinarith only [hz,sq_nonneg (m 0 0),sq_nonneg (m 0 1),
        sq_nonneg (m 1 0),sq_nonneg (m 1 1)]
  apply mixed_form_zero h
  have hf := hk n
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, multiple_of_det h,
    multiple_of_det h, multiple_of_det h] at hf
  exact (mul_eq_zero.mp (show Q.polarBilin radial opposite *
    ((m+n).det - m.det - n.det) = 0 by simp only [mul_sub]; linarith only [hf])).resolve_right hn

/-- For the symmetric adjusted operator it suffices that the radial row
vanish. Polarization then kills all mixed entries, including off-diagonals. -/
theorem mixed_block_zero {B : LinearMap.BilinForm ℝ Mixed} (hs : B.IsSymm)
    (h : ∀ m : Mixed, m.rank = 1 → B m m = 0) (hk : ∀ m, B radial m = 0)
    (m n : Mixed) : B m n = 0 := by
  let Q : Form := B.toQuadraticMap
  have hp (u v : Mixed) : Q.polarBilin u v = B u v + B v u :=
    LinearMap.BilinMap.polar_toQuadraticMap u v
  have hz : Q = 0 := mixed_form_zero (Q:=Q) h (by rw [hp, hs.eq opposite radial,hk,add_zero])
  have ht := hp m n
  rw [hz,hs.eq n m,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar] at ht
  change 0 - 0 - 0 = B m n + B m n at ht
  linarith only [ht]

/-! ## Signed-ray estimates -/

variable {R C : ℝ} {f : ℝ → ℝ}

def OddOn (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, f (-x) = -f x

def EvenOn (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, f (-x) = f x

private theorem zero_mem (hR : 0 < R) : (0:ℝ) ∈ Icc (-R) R :=
  ⟨neg_nonpos.mpr hR.le,hR.le⟩

theorem OddOn.zero (h : OddOn R f) (hR : 0 < R) : f 0 = 0 := by
  have hh := h 0 (zero_mem hR)
  rw [neg_zero] at hh
  linarith only [hh]

theorem EvenOn.deriv_zero (h : EvenOn R f) (hR : 0 < R) (hd : DifferentiableAt ℝ f 0) :
    deriv f 0 = 0 := by
  have he : f =ᶠ[𝓝 0] f ∘ (fun t => -t) := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hR) hR] with t ht
    exact (h t ht).symm
  have hd' : HasDerivAt f (deriv f 0) (-0) := by rw [neg_zero]; exact hd.hasDerivAt
  have ht := (hd'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg).congr_of_eventuallyEq he
  linarith only [ht.deriv]

theorem linear_bound (hR : 0 < R) (hz : f 0 = 0)
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc (-R) R, |deriv f x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (-R) R) : |f x| ≤ C * |x| := by
  have ht := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le hd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) (zero_mem hR) hx
  simpa only [hz, sub_zero, Real.norm_eq_abs] using ht

/-- Pure-to-mixed curvature entries and mixed-to-mixed entries of the
first variation have this parity. -/
theorem OddOn.bound (h : OddOn R f) (hR : 0 < R)
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc (-R) R, |deriv f x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (-R) R) : |f x| ≤ C * |x| :=
  linear_bound hR (h.zero hR) hd hb x hx

/-- The quadratic bound has the Taylor factor 1/2. No third derivative
and no positive lower bound for the flattening function are needed. -/
theorem EvenOn.bound (h : EvenOn R f) (hR : 0 < R) (hz : f 0 = 0)
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ f x)
    (hd' : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ∈ Icc (-R) R, |deriv (deriv f) x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (-R) R) : |f x| ≤ C/2 * x^2 := by
  have hz' := h.deriv_zero hR (hd 0 (zero_mem hR))
  have he := linear_bound hR hz' hd' hb
  have sub : Icc (0:ℝ) R ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hR.le) le_rfl
  have hb' (t : ℝ) : HasDerivAt (fun y : ℝ => C/2*y^2) (C*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (C/2) using 1
    ring
  have hc : ContinuousOn f (Icc 0 R) :=
    fun t ht => (hd t (sub ht)).continuousAt.continuousWithinAt
  have est (t : ℝ) (ht : t ∈ Icc 0 R) : |f t| ≤ C/2 * t^2 := by
    rw [← Real.norm_eq_abs]
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f':=deriv f) hc _ (by simp [hz]) hb' _ ht
    · exact fun y hy => (hd y (sub ⟨hy.1,hy.2.le⟩)).hasDerivAt.hasDerivWithinAt
    · intro y hy
      rw [Real.norm_eq_abs]
      simpa only [abs_of_nonneg hy.1] using he y (sub ⟨hy.1,hy.2.le⟩)
  by_cases hp : 0 ≤ x
  · exact est x ⟨hp,hx.2⟩
  · have hh := est (-x) ⟨by linarith only [hp],by linarith only [hx.1]⟩
    rwa [h x hx, neg_sq] at hh

/-! ## Continuous extensions after scaling -/

private theorem along_mem (hR : 0 < R) {x t : ℝ} (hx : x ∈ Icc (-R) R)
    (ht : t ∈ Icc 0 1) : t*x ∈ Icc (-R) R :=
  (convex_Icc (-R) R).smul_mem_of_zero_mem (zero_mem hR) hx ht

private theorem along_continuous (hR : 0 < R) {x : ℝ} (hx : x ∈ Icc (-R) R)
    (hc : ContinuousOn f (Icc (-R) R)) :
    ContinuousOn (fun t => f (t*x)) (Icc 0 1) :=
  hc.comp (continuous_id.mul continuous_const).continuousOn
    (fun _ ht => along_mem hR hx ht)

/-- Signed first-order quotient, defined also at the origin. -/
def firstQuotient (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, deriv f (t*x)

/-- Signed second-order quotient, defined also at the origin. -/
def secondQuotient (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, (1-t)*deriv (deriv f) (t*x)

theorem firstQuotient_zero (f : ℝ → ℝ) : firstQuotient f 0 = deriv f 0 := by
  simp [firstQuotient]

theorem secondQuotient_zero (f : ℝ → ℝ) :
    secondQuotient f 0 = deriv (deriv f) 0 / 2 := by
  simp only [secondQuotient,mul_zero]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun t : ℝ => t)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  ring

theorem OddOn.factor (h : OddOn R f) (hR : 0 < R)
    (hd : ∀ t ∈ Icc (-R) R, DifferentiableAt ℝ f t)
    (hc : ContinuousOn (deriv f) (Icc (-R) R))
    (x : ℝ) (hx : x ∈ Icc (-R) R) :
    f x = x * firstQuotient f x := by
  have ht (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun y => f (y*x)) (x*deriv f (t*x)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hf := (hd (t*x) (along_mem hR hx ht)).hasDerivAt
    exact (hf.comp t ((hasDerivAt_id' t).mul_const x)).congr_deriv (by ring)
  have hi := (along_continuous hR hx hc).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  rw [firstQuotient, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt ht (hi.const_mul x)]
  simp [h.zero hR]

theorem EvenOn.factor (h : EvenOn R f) (hR : 0 < R) (hz : f 0 = 0)
    (hd : ∀ t ∈ Icc (-R) R, DifferentiableAt ℝ f t)
    (hd' : ∀ t ∈ Icc (-R) R, DifferentiableAt ℝ (deriv f) t)
    (hc : ContinuousOn (deriv (deriv f)) (Icc (-R) R))
    (x : ℝ) (hx : x ∈ Icc (-R) R) :
    f x = x^2 * secondQuotient f x := by
  let G (t : ℝ) := f (t*x) + (1-t)*x*deriv f (t*x)
  have ht (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt G (x^2*((1-t)*deriv (deriv f) (t*x))) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have htx := along_mem hR hx ht
    have hl := (hasDerivAt_id' t).mul_const x
    have h₁ := (hd _ htx).hasDerivAt.comp t hl
    have h₂ := (hd' _ htx).hasDerivAt.comp t hl
    have hp := ((hasDerivAt_id' t).const_sub 1).mul_const x
    exact (h₁.fun_add (hp.fun_mul h₂)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hi : IntervalIntegrable (fun t => (1-t)*deriv (deriv f) (t*x)) volume 0 1 :=
    ((((continuous_const (y:=(1:ℝ))).sub continuous_id).continuousOn).mul
    (along_continuous hR hx hc)).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  rw [secondQuotient, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt ht (hi.const_mul (x^2))]
  simp [G,hz,h.deriv_zero hR (hd _ (zero_mem hR))]

variable {P : Type*} [TopologicalSpace P] {S : Set P} {F : P → ℝ → ℝ}

private theorem average_continuous (hR : 0 < R) {w : ℝ → ℝ} (hw : Continuous w)
    (hc : ContinuousOn (fun z : P × ℝ => F z.1 z.2) (S ×ˢ Icc (-R) R)) :
    ContinuousOn (fun z : P × ℝ => ∫ t in (0:ℝ)..1, w t * F z.1 (t*z.2))
      (S ×ˢ Icc (-R) R) := by
  let U := S ×ˢ Icc (-R) R
  let clamp (t : ℝ) : ℝ := (Set.projIcc 0 1 zero_le_one t).val
  have ht : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  let path (z : U × ℝ) : P × ℝ := (z.1.val.1,clamp z.2 * z.1.val.2)
  have hp : Continuous path := by
    have hu : Continuous (fun z : U × ℝ => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact hu.fst.prodMk ((ht.comp continuous_snd).mul hu.snd)
  have hm (z : U × ℝ) : path z ∈ U :=
    ⟨z.1.property.1, along_mem hR z.1.property.2 (Set.projIcc 0 1 zero_le_one z.2).property⟩
  let g (z : U) (t : ℝ) := w t * F z.val.1 (clamp t * z.val.2)
  have hg : Continuous (Function.uncurry g) :=
    (hw.comp continuous_snd).mul (hc.comp_continuous hp hm)
  rw [continuousOn_iff_continuous_restrict]
  have he : (fun z : U => ∫ t in (0:ℝ)..1, g z t) =
      (fun z : U => ∫ t in (0:ℝ)..1, w t * F z.val.1 (t*z.val.2)) := by
    funext z
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    simp only [g,clamp,Set.projIcc_of_mem zero_le_one ht']
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=g) hg 0 1
  rw [he] at h
  exact h

theorem firstQuotient_continuous (hR : 0 < R)
    (hc : ContinuousOn (fun z : P × ℝ => deriv (F z.1) z.2) (S ×ˢ Icc (-R) R)) :
    ContinuousOn (fun z : P × ℝ => firstQuotient (F z.1) z.2) (S ×ˢ Icc (-R) R) := by
  simpa only [firstQuotient,one_mul] using
    average_continuous (F:=fun p => deriv (F p)) hR (continuous_const (y:=(1:ℝ))) hc

theorem secondQuotient_continuous (hR : 0 < R)
    (hc : ContinuousOn (fun z : P × ℝ => deriv (deriv (F z.1)) z.2) (S ×ˢ Icc (-R) R)) :
    ContinuousOn (fun z : P × ℝ => secondQuotient (F z.1) z.2) (S ×ˢ Icc (-R) R) :=
  average_continuous (F:=fun p => deriv (deriv (F p))) hR
    ((continuous_const (y:=(1:ℝ))).sub continuous_id) hc

/-! ## Uniform estimates for families of signed rays -/

/-- A single bound includes every parameter and both signs of x. -/
theorem compact_odd_bound (hR : 0 < R) (hS : IsCompact S)
    (ho : ∀ p ∈ S, OddOn R (F p))
    (hd : ∀ p ∈ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (F p) x)
    (hc : ContinuousOn (fun z : P × ℝ => deriv (F z.1) z.2) (S ×ˢ Icc (-R) R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ x ∈ Icc (-R) R, |F p x| ≤ C * |x| := by
  obtain ⟨c,hc'⟩ := (hS.prod isCompact_Icc).bddAbove_image hc.abs
  refine ⟨max 0 c,le_max_left _ _,?_⟩
  intro p hp
  exact (ho p hp).bound hR (hd p hp) fun x hx =>
    (hc' ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_max_right _ _)

theorem compact_even_bound (hR : 0 < R) (hS : IsCompact S)
    (he : ∀ p ∈ S, EvenOn R (F p)) (hz : ∀ p ∈ S, F p 0 = 0)
    (hd : ∀ p ∈ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (F p) x)
    (hd' : ∀ p ∈ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (deriv (F p)) x)
    (hc : ContinuousOn (fun z : P × ℝ => deriv (deriv (F z.1)) z.2) (S ×ˢ Icc (-R) R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ x ∈ Icc (-R) R, |F p x| ≤ C/2 * x^2 := by
  obtain ⟨c,hc'⟩ := (hS.prod isCompact_Icc).bddAbove_image hc.abs
  refine ⟨max 0 c,le_max_left _ _,?_⟩
  intro p hp
  exact (he p hp).bound hR (hz p hp) (hd p hp) (hd' p hp) fun x hx =>
    (hc' ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_max_right _ _)

/-- The rank-one calculation supplies the vanishing jet needed for
the entire mixed block of Section 3. The two arguments can vary with p. -/
theorem mixed_family_bound (hR : 0 < R) (hS : IsCompact S)
    (B : P → ℝ → LinearMap.BilinForm ℝ Mixed) (u v : P → Mixed)
    (hs : ∀ p ∈ S, (B p 0).IsSymm)
    (hr : ∀ p ∈ S, ∀ m : Mixed, m.rank = 1 → B p 0 m m = 0)
    (hk : ∀ p ∈ S, ∀ m, B p 0 radial m = 0)
    (he : ∀ p ∈ S, EvenOn R (fun x => B p x (u p) (v p)))
    (hd : ∀ p ∈ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (fun y => B p y (u p) (v p)) x)
    (hd' : ∀ p ∈ S, ∀ x ∈ Icc (-R) R,
      DifferentiableAt ℝ (deriv (fun y => B p y (u p) (v p))) x)
    (hc : ContinuousOn (fun z : P × ℝ =>
      deriv (deriv (fun y => B z.1 y (u z.1) (v z.1))) z.2) (S ×ˢ Icc (-R) R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ x ∈ Icc (-R) R,
      |B p x (u p) (v p)| ≤ C/2 * x^2 :=
  compact_even_bound (F:=fun p x => B p x (u p) (v p)) hR hS he
    (fun p hp => mixed_block_zero (hs p hp) (hr p hp) (hk p hp) (u p) (v p)) hd hd' hc

/-- Section 4. If an invariant family reverses the perturbation
parameter with the physical normal, its linearization is odd. -/
theorem variation_odd (G : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Icc (-R) R, ∀ᶠ s in 𝓝 (0:ℝ), G (-x) s = G x (-s))
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (G x) 0) :
    OddOn R (fun x => deriv (G x) 0) := by
  intro x hx
  have he : G (-x) =ᶠ[𝓝 0] (G x) ∘ (fun s => -s) := h x hx
  have hd' : HasDerivAt (G x) (deriv (G x) 0) (-0) := by
    rw [neg_zero]
    exact (hd x hx).hasDerivAt
  have ht := (hd'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg).congr_of_eventuallyEq he
  exact ht.deriv.trans (by ring)

/-- Passing from the connection metric to the flattened metric costs
at most D x² W. This preserves the linear estimate with explicit loss. -/
theorem first_variation_bound {G : ℝ → ℝ → ℝ} {A W : ℝ → ℝ} {D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc (-R) R, ∀ᶠ s in 𝓝 (0:ℝ), G (-x) s = G x (-s))
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (G x) 0)
    (hd' : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (fun t => deriv (G t) 0) x)
    (hb : ∀ x ∈ Icc (-R) R, |deriv (fun t => deriv (G t) 0) x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (-R) R) (hw : W x ≤ 2)
    (ha : |A x - deriv (G x) 0| ≤ D * x^2 * W x) :
    |A x| ≤ (C + 2*D*R) * |x| := by
  have hg := (variation_odd G h hd).bound hR hd' hb x hx
  have hxr := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (mul_nonneg hD (abs_nonneg x))
  have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hD (sq_nonneg x))
  have ht := abs_add_le (A x - deriv (G x) 0) (deriv (G x) 0)
  rw [sub_add_cancel] at ht
  rw [mul_assoc, ← sq, sq_abs] at hxr
  linarith only [ht,ha,hw',hg,hxr]

/-! ## Stability after dividing out the radial factors -/

variable {A : Type*} [TopologicalSpace A]

private theorem scaled_change (hS : IsCompact S) (a₀ : A)
    {U V : A × P → ℝ → ℝ} {w : ℝ → ℝ}
    (hc : ContinuousOn (fun z : (A × P) × ℝ => V z.1 z.2)
      ((univ ×ˢ S) ×ˢ Icc (-R) R))
    (hf : ∀ z ∈ univ ×ˢ S, ∀ x ∈ Icc (-R) R, U z x = w x * V z x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ p ∈ S, ∀ x ∈ Icc (-R) R,
      |U (a,p) x - U (a₀,p) x| ≤ ε * |w x| := by
  let K := S ×ˢ Icc (-R) R
  have hk : IsCompact K := hS.prod isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let G := fun z : A × K => V (z.1,z.2.val.1) z.2.val.2
  have hG : Continuous G := by
    have h₂ : Continuous (fun z : A × K => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact hc.comp_continuous ((continuous_fst.prodMk h₂.fst).prodMk h₂.snd)
      (fun z => ⟨⟨mem_univ _,z.2.property.1⟩,z.2.property.2⟩)
  let good := {z : A × K | |G z - G (a₀,z.2)| < ε}
  have ho : IsOpen good :=
    isOpen_lt (hG.sub (hG.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hs : ({a₀} : Set A) ×ˢ (univ : Set K) ⊆ good := by
    rintro ⟨a,k⟩ ⟨ha,_⟩
    change a = a₀ at ha
    simp [good,ha,hε]
  obtain ⟨W,T,hW,_,ha,ht,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  filter_upwards [hW.mem_nhds (ha (mem_singleton a₀))] with a haw
  intro p hp x hx
  let k : K := ⟨(p,x),hp,hx⟩
  have he : |V (a,p) x - V (a₀,p) x| < ε :=
    hsub (show (a,k) ∈ W ×ˢ T from ⟨haw,ht (mem_univ k)⟩)
  rw [hf (a,p) ⟨mem_univ _,hp⟩ x hx,hf (a₀,p) ⟨mem_univ _,hp⟩ x hx,
    ← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

/-- Uniform stability of the pure-to-mixed block, with no lower cutoff
on the distance to the core. The parameter a may range over backgrounds. -/
theorem odd_scaled_stability (hR : 0 < R) (hS : IsCompact S) (a₀ : A)
    {U : A × P → ℝ → ℝ}
    (ho : ∀ z ∈ univ ×ˢ S, OddOn R (U z))
    (hd : ∀ z ∈ univ ×ˢ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (U z) x)
    (hc : ContinuousOn (fun z : (A × P) × ℝ => deriv (U z.1) z.2)
      ((univ ×ˢ S) ×ˢ Icc (-R) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ p ∈ S, ∀ x ∈ Icc (-R) R,
      |U (a,p) x - U (a₀,p) x| ≤ ε * |x| := by
  apply scaled_change (w:=fun t => t) (V:=fun z => firstQuotient (U z))
    hS a₀ (firstQuotient_continuous hR hc) _ hε
  intro z hz
  apply (ho z hz).factor hR (hd z hz)
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨hz,hx⟩)

/-- Uniform stability of the mixed-to-mixed block through the core.
The bound is simultaneous over all of the compact set S. -/
theorem even_scaled_stability (hR : 0 < R) (hS : IsCompact S) (a₀ : A)
    {U : A × P → ℝ → ℝ}
    (he : ∀ z ∈ univ ×ˢ S, EvenOn R (U z))
    (hz : ∀ z ∈ univ ×ˢ S, U z 0 = 0)
    (hd : ∀ z ∈ univ ×ˢ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (U z) x)
    (hd' : ∀ z ∈ univ ×ˢ S, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (deriv (U z)) x)
    (hc : ContinuousOn (fun z : (A × P) × ℝ => deriv (deriv (U z.1)) z.2)
      ((univ ×ˢ S) ×ˢ Icc (-R) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ p ∈ S, ∀ x ∈ Icc (-R) R,
      |U (a,p) x - U (a₀,p) x| ≤ ε * x^2 := by
  have hf (z : A × P) (hz' : z ∈ univ ×ˢ S) (x : ℝ) (hx : x ∈ Icc (-R) R) :
      U z x = x^2 * secondQuotient (U z) x := by
    apply (he z hz').factor hR (hz z hz') (hd z hz') (hd' z hz') _ x hx
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hz',ht⟩)
  have ht := scaled_change (w:=fun t => t^2) (V:=fun z => secondQuotient (U z))
    hS a₀ (secondQuotient_continuous hR hc) hf hε
  simpa only [abs_pow,sq_abs] using ht

end Twisted.Reversal
end

/-! ## Sec3Scaled -/

/-!
# Scaled collar estimates in Section 3

Here χ, d and e denote the cutoff and its first two logarithmic
derivatives at the point in question. The second block and the last
diagonal entry have already been divided by x². All constants below
are independent of the cutoff width and of how small W is.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.ScaledBlocks

def W (χ d e : ℝ) := χ + d + |e|

structure Cutoff (χ d e : ℝ) : Prop where
  nonneg : 0 ≤ χ
  upper : χ ≤ 1
  increasing : 0 ≤ d
  slow : d ≤ 1 / 100
  convexity : -χ / 10 ≤ e
  bounded : W χ d e ≤ 2

def a (χ : ℝ) := 1 + χ / 4
def r (χ d e : ℝ) := (12 * χ + 7 * d + e) / 32
def b (χ d : ℝ) := -(3 * χ + d) / 8
def a₃ (χ d : ℝ) := 1 - χ / 8 + d / 32

def det (A B R : ℝ) := A * R - B ^ 2
def form (A B R u v : ℝ) := A * u ^ 2 + 2 * B * u * v + R * v ^ 2

variable {χ d e δ A B R : ℝ}

theorem Cutoff.weight_nonneg (h : Cutoff χ d e) : 0 ≤ W χ d e :=
  add_nonneg (add_nonneg h.nonneg h.increasing) (abs_nonneg e)

theorem Cutoff.radial_lower (h : Cutoff χ d e) :
    (11 * χ + 7 * d + |e|) / 32 ≤ r χ d e := by
  unfold r
  rcases le_total 0 e with hp | hn
  · rw [abs_of_nonneg hp]
    linarith only [h.nonneg]
  · rw [abs_of_nonpos hn]
    linarith only [h.convexity,h.nonneg]

theorem Cutoff.radial_bounds (h : Cutoff χ d e) :
    0 ≤ r χ d e ∧ r χ d e ≤ W χ d e / 2 := by
  constructor
  · exact le_trans (by linarith only [h.nonneg,h.increasing,abs_nonneg e]) h.radial_lower
  · unfold r W
    linarith only [h.nonneg,h.increasing,le_abs_self e,abs_nonneg e]

theorem Cutoff.coupling_bound (h : Cutoff χ d e) :
    (3 * χ + d)^2 ≤ 18 * χ + 2 * d := by
  have hχ : χ^2 ≤ χ := by nlinarith only [h.nonneg,h.upper]
  have hd : d^2 ≤ d := by nlinarith only [h.increasing,h.slow]
  nlinarith only [hχ,hd,sq_nonneg (3*χ-d)]

theorem Cutoff.abs_b (h : Cutoff χ d e) : |b χ d| ≤ 1 / 2 := by
  rw [abs_le]
  unfold b
  constructor <;> linarith only [h.nonneg,h.increasing,h.upper,h.slow]

def lower (χ d e : ℝ) := (4 * χ + 12 * d + 2 * |e|) / 64

theorem Cutoff.lower_weight (h : Cutoff χ d e) : W χ d e / 32 ≤ lower χ d e := by
  unfold W lower
  linarith only [h.nonneg,h.increasing]

theorem Cutoff.leading_det (h : Cutoff χ d e) :
    lower χ d e ≤ det (a χ) (b χ d) (r χ d e) := by
  have hp : r χ d e ≤ a χ * r χ d e :=
    le_mul_of_one_le_left h.radial_bounds.1 (by unfold a; linarith only [h.nonneg])
  unfold det b lower
  linarith only [hp,h.radial_lower,h.coupling_bound]

/-- δ is the common absolute error after removing the factors W where
they occur in the second block. In the collar one takes δ = C x². -/
structure Second (χ d e δ A B R : ℝ) : Prop where
  diagonal : |A - a χ| ≤ δ
  mixed : |B - b χ d| ≤ δ * W χ d e
  radial : |R - r χ d e| ≤ δ * W χ d e

namespace Second
variable (s : Second χ d e δ A B R) (h : Cutoff χ d e)
include s

theorem error_nonneg : 0 ≤ δ := (abs_nonneg _).trans s.diagonal

include h

theorem diagonal_bounds (hδ : δ ≤ 1 / 4) : 3 / 4 ≤ A ∧ A ≤ 2 := by
  have hd := abs_le.mp s.diagonal
  unfold a at hd
  constructor <;> linarith only [hd.1,hd.2,hδ,h.nonneg,h.upper]

theorem mixed_bound (hδ : δ ≤ 1 / 4) : |B| ≤ 1 := by
  have he : δ * W χ d e ≤ 1 / 2 := by
    refine (mul_le_mul hδ h.bounded h.weight_nonneg (by norm_num)).trans ?_
    norm_num
  calc
    |B| = |B - b χ d + b χ d| := by rw [sub_add_cancel]
    _ ≤ |B - b χ d| + |b χ d| := abs_add_le _ _
    _ ≤ 1 := by linarith only [s.mixed,h.abs_b,he]

theorem radial_bounds (hδ : δ ≤ 1 / 256) :
    W χ d e / 64 ≤ R ∧ R ≤ W χ d e := by
  have he := mul_le_mul_of_nonneg_right hδ h.weight_nonneg
  have hl : W χ d e / 32 ≤ r χ d e := by
    refine le_trans ?_ h.radial_lower
    unfold W
    linarith only [h.nonneg,h.increasing]
  obtain ⟨hn,hp⟩ := abs_le.mp s.radial
  constructor <;> linarith only [h.weight_nonneg,he,hl,hn,hp,h.radial_bounds.2]

theorem product_error (hδ : δ ≤ 1 / 4) :
    |A * R - a χ * r χ d e| ≤ 5 / 2 * δ * W χ d e := by
  have hA : |A| ≤ 2 := by
    obtain ⟨hl,hu⟩ := s.diagonal_bounds h hδ
    rw [abs_of_nonneg (by linarith : 0 ≤ A)]
    exact hu
  have hr : |r χ d e| ≤ W χ d e / 2 := by
    rw [abs_of_nonneg h.radial_bounds.1]
    exact h.radial_bounds.2
  rw [show A * R - a χ * r χ d e = A * (R - r χ d e) + (A - a χ) * r χ d e by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hA s.radial (abs_nonneg _) (by norm_num))
    (mul_le_mul s.diagonal hr (abs_nonneg _) s.error_nonneg)).trans ?_
  exact le_of_eq (by ring)

theorem square_error (hδ : δ ≤ 1 / 4) :
    |B ^ 2 - b χ d ^ 2| ≤ 3 / 2 * δ * W χ d e := by
  have hs : |B + b χ d| ≤ 3 / 2 :=
    (abs_add_le _ _).trans (by linarith only [s.mixed_bound h hδ,h.abs_b])
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul hs s.mixed (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

theorem determinant_error (hδ : δ ≤ 1 / 4) :
    |det A B R - det (a χ) (b χ d) (r χ d e)| ≤ 4 * δ * W χ d e := by
  rw [det,det, show A*R-B^2-(a χ*r χ d e-b χ d^2) =
    A*R-a χ*r χ d e-(B^2-b χ d^2) by ring]
  apply (abs_sub _ _).trans
  linarith only [s.product_error h hδ,s.square_error h hδ]

theorem determinant_lower (hδ : δ ≤ 1 / 4) :
    lower χ d e - 4 * δ * W χ d e ≤ det A B R := by
  linarith only [(abs_le.mp (s.determinant_error h hδ)).1, h.leading_det]

theorem determinant_weight (hδ : δ ≤ 1 / 256) : W χ d e / 64 ≤ det A B R := by
  refine le_trans ?_ (s.determinant_lower h (by linarith only [hδ]))
  linarith only [h.lower_weight, mul_le_mul_of_nonneg_right hδ h.weight_nonneg]


/-- In the original unscaled entries the determinant gains a factor x⁴. -/
theorem actual_determinant (hδ : δ ≤ 1 / 256) (x : ℝ) :
    x^4 * W χ d e / 64 ≤ det (x^2*A) (x^2*B) (x^2*R) := by
  have hp := mul_le_mul_of_nonneg_left (s.determinant_weight h hδ) (show 0 ≤ x^4 by positivity)
  unfold det at hp ⊢
  linarith only [hp]

/-- Divide the second row and column by √W. No positive lower bound
uniform in the collar width is imposed on W. -/
theorem rescaled (hδ : δ ≤ 1 / 256) (hw : 0 < W χ d e) :
    3 / 4 ≤ A ∧ A ≤ 2 ∧ |B / Real.sqrt (W χ d e)| ≤ 2 ∧
    1 / 64 ≤ R / W χ d e ∧ R / W χ d e ≤ 1 ∧
    1 / 64 ≤ det A (B / Real.sqrt (W χ d e)) (R / W χ d e) := by
  obtain ⟨ha,ha'⟩ := s.diagonal_bounds h (by linarith only [hδ])
  obtain ⟨hr,hr'⟩ := s.radial_bounds h hδ
  have hd := s.determinant_weight h hδ
  have hb : B^2 ≤ 2 * W χ d e := by
    have hprod := mul_le_mul ha' hr' (by linarith only [hw,hr]) (by norm_num)
    unfold det at hd
    linarith only [hprod,hd,hw]
  refine ⟨ha,ha',?_,?_,(div_le_one hw).mpr hr',?_⟩
  · rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hw), div_le_iff₀ (Real.sqrt_pos.mpr hw)]
    nlinarith only [sq_abs B,Real.sq_sqrt hw.le,hb,hw,abs_nonneg B,Real.sqrt_nonneg (W χ d e)]
  · rw [le_div_iff₀ hw]
    linarith only [hr]
  · rw [det,div_pow,Real.sq_sqrt hw.le,← mul_div_assoc,← sub_div,le_div_iff₀ hw]
    unfold det at hd
    linarith only [hd]

end Second

/-- The shifted determinant criterion in weighted coordinates, proved
by completing the square. The weight may vanish. -/
theorem form_lower {c w : ℝ} (hw : 0 ≤ w) (hA : c < A)
    (hd : c * (A*w + R) ≤ det A B R) (u v : ℝ) :
    c * (u^2 + w*v^2) ≤ form A B R u v := by
  have hp : 0 ≤ (A-c) * (form A B R u v - c * (u^2 + w*v^2)) := by
    calc
      0 ≤ ((A-c)*u + B*v)^2 + (det A B R - c*(A*w+R) + c^2*w)*v^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg
          (add_nonneg (sub_nonneg.mpr hd) (mul_nonneg (sq_nonneg _) hw)) (sq_nonneg _))
      _ = _ := by unfold det form; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (sub_pos.mpr hA))

theorem Second.coercive (s : Second χ d e δ A B R) (h : Cutoff χ d e)
    (hδ : δ ≤ 1 / 256) (u v : ℝ) :
    1 / 256 * (u^2 + W χ d e * v^2) ≤ form A B R u v := by
  obtain ⟨ha,ha'⟩ := s.diagonal_bounds h (by linarith only [hδ])
  apply form_lower h.weight_nonneg (by linarith only [ha])
  linarith only [s.determinant_weight h hδ, (s.radial_bounds h hδ).2,
    mul_le_mul_of_nonneg_right ha' h.weight_nonneg,h.weight_nonneg]

/-- The first block may converge to either sign of the off-diagonal. -/
structure First (A B R : ℝ) : Prop where
  diagonal : |A - 4| ≤ 1 / 128
  mixed : |B| ≤ 3 + 1 / 128
  radial : |R - 37 / 16| ≤ 1 / 128

theorem First.determinant_lower (h : First A B R) : 1 / 8 ≤ det A B R := by
  have hA : 4 - 1 / 128 ≤ A := by linarith only [(abs_le.mp h.diagonal).1]
  have hR : 37 / 16 - 1 / 128 ≤ R := by linarith only [(abs_le.mp h.radial).1]
  have hp := mul_le_mul hA hR (by norm_num) (by linarith only [hA])
  have hb := pow_le_pow_left₀ (abs_nonneg B) h.mixed 2
  rw [sq_abs] at hb
  unfold det
  linarith only [hp,hb]

theorem First.coercive (h : First A B R) (u v : ℝ) :
    1 / 256 * (u^2 + v^2) ≤ form A B R u v := by
  obtain ⟨ha,ha'⟩ := abs_le.mp h.diagonal
  have hr := (abs_le.mp h.radial).2
  have hs : 1 / 256 * (A*1 + R) ≤ det A B R := by
    linarith only [ha',hr,h.determinant_lower]
  simpa only [one_mul] using
    form_lower zero_le_one (by linarith only [ha] : 1 / 256 < A) hs u v

theorem third_lower {D : ℝ} (h : Cutoff χ d e) (hδ : δ ≤ 1 / 256)
    (hD : |D - a₃ χ d| ≤ δ) : 1 / 2 ≤ D := by
  unfold a₃ at hD
  linarith only [(abs_le.mp hD).1,h.upper,h.increasing,hδ]


/-- Ordered as T∧E_c, E_s∧X, X∧E_c, E_c∧E_s, T∧E_s. -/
abbrev Vec := Fin 5 → ℝ

def mass (x w : ℝ) (ξ : Vec) : ℝ :=
  (ξ 0)^2 + (ξ 1)^2 + x^2 * ((ξ 2)^2 + (ξ 3)^2) + x^2 * w * (ξ 4)^2

/-- Entries before dividing by any powers of x. -/
structure Blocks where
  A₁ : ℝ
  B₁ : ℝ
  R₁ : ℝ
  A₂ : ℝ
  B₂ : ℝ
  R₂ : ℝ
  A₃ : ℝ

def Blocks.value (β : Blocks) (ξ : Vec) : ℝ :=
  form β.A₁ β.B₁ β.R₁ (ξ 1) (ξ 0) +
  form β.A₂ β.B₂ β.R₂ (ξ 2) (ξ 4) + β.A₃ * (ξ 3)^2

/-- The frame expansion estimates assumed at one point. The first block
uses fixed tolerances, while the other errors are controlled by δ. -/
structure Expansion (χ d e δ x : ℝ) (β : Blocks) : Prop where
  cutoff : Cutoff χ d e
  first : First β.A₁ β.B₁ β.R₁
  second : Second χ d e δ (β.A₂ / x^2) (β.B₂ / x^2) (β.R₂ / x^2)
  third : |β.A₃ / x^2 - a₃ χ d| ≤ δ

variable {β : Blocks} {x : ℝ}

theorem Expansion.det_lower (h : Expansion χ d e δ x β) (hx : 0 < x)
    (hδ : δ ≤ 1 / 256) : x^4 * W χ d e / 64 ≤ det β.A₂ β.B₂ β.R₂ := by
  simpa only [mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')] using
    h.second.actual_determinant h.cutoff hδ x

theorem Expansion.coercive (h : Expansion χ d e δ x β) (hx : 0 < x)
    (hδ : δ ≤ 1 / 256) (ξ : Vec) :
    1 / 256 * mass x (W χ d e) ξ ≤ β.value ξ := by
  have h₁ := h.first.coercive (ξ 1) (ξ 0)
  have h₂ := mul_le_mul_of_nonneg_left
    (h.second.coercive h.cutoff hδ (ξ 2) (ξ 4)) (sq_nonneg x)
  have h₃ := (le_div_iff₀ (sq_pos_of_pos hx)).mp (third_lower h.cutoff hδ h.third)
  have he (u v : ℝ) :
      x^2 * form (β.A₂ / x^2) (β.B₂ / x^2) (β.R₂ / x^2) u v =
        form β.A₂ β.B₂ β.R₂ u v := by
    unfold form
    field_simp
  rw [he] at h₂
  unfold mass Blocks.value
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (ξ 3)),
    mul_nonneg (sq_nonneg x) (sq_nonneg (ξ 3))]

/-- Stability when a bound in the scaled operator norm is available. -/
theorem Expansion.stable (h : Expansion χ d e δ x β) (hx : 0 < x)
    (hδ : δ ≤ 1 / 256) {Q : Vec → ℝ}
    (hQ : ∀ ξ, |Q ξ - β.value ξ| ≤ 1 / 512 * mass x (W χ d e) ξ) (ξ : Vec) :
    1 / 512 * mass x (W χ d e) ξ ≤ Q ξ := by
  linarith only [h.coercive hx hδ ξ, (abs_le.mp (hQ ξ)).1]

def scale (x w : ℝ) (ξ : Vec) : Vec :=
  ![ξ 0, ξ 1, x*ξ 2, x*ξ 3, x*Real.sqrt w*ξ 4]

theorem mass_scale {w : ℝ} (hw : 0 ≤ w) (x : ℝ) (ξ : Vec) :
    (∑ i, (scale x w ξ i)^2) = mass x w ξ := by
  simp [Fin.sum_univ_succ,scale,mass,mul_pow,Real.sq_sqrt hw]
  ring

def perturbation (E : Matrix (Fin 5) (Fin 5) ℝ) (v : Vec) : ℝ :=
  ∑ i, ∑ j, E i j * v i * v j

theorem perturbation_bound (E : Matrix (Fin 5) (Fin 5) ℝ)
    (hE : ∀ i j, |E i j| ≤ 1 / 2560) (v : Vec) :
    |perturbation E v| ≤ 1 / 512 * ∑ i, (v i)^2 := by
  unfold perturbation
  calc
    _ ≤ ∑ i, ∑ j, ((v i)^2 + (v j)^2) / 5120 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul]
      have ht := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (v i))) (abs_nonneg (v j))
      nlinarith only [ht, sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    _ = _ := by simp [Fin.sum_univ_succ]; ring

/-- The full five-dimensional estimate allows every entry of the
scaled matrix to change, including entries between the three blocks. -/
theorem Expansion.stable_entries (h : Expansion χ d e δ x β) (hx : 0 < x)
    (hδ : δ ≤ 1 / 256) (E : Matrix (Fin 5) (Fin 5) ℝ)
    (hE : ∀ i j, |E i j| ≤ 1 / 2560) (ξ : Vec) :
    1 / 512 * mass x (W χ d e) ξ ≤
      β.value ξ + perturbation E (scale x (W χ d e) ξ) := by
  have he := perturbation_bound E hE (scale x (W χ d e) ξ)
  rw [mass_scale h.cutoff.weight_nonneg] at he
  linarith only [h.coercive hx hδ ξ, (abs_le.mp he).1]


/-! ## Stability under the two different error estimates in the collar -/

/-- Diagonal entries of the rescaling matrix. -/
def axis (x w : ℝ) : Vec := ![1,1,x,x,x*Real.sqrt w]

theorem axis_pos {w : ℝ} (hx : 0 < x) (hw : 0 < w) (i : Fin 5) :
    0 < axis x w i := by
  fin_cases i <;> simp [axis,hx,mul_pos hx (Real.sqrt_pos.mpr hw)]

theorem axis_scale (x w : ℝ) (ξ : Vec) (i : Fin 5) :
    scale x w ξ i = axis x w i * ξ i := by
  fin_cases i <;> simp [scale,axis]

theorem axis_nonlast (x w : ℝ) (i : Fin 5) (hi : i ≠ 4) :
    axis x w i = axis x 1 i := by
  fin_cases i <;> simp_all [axis]

theorem axis_sq {w : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 2)
    (i : Fin 5) : x^2 * w ≤ 2 * (axis x w i)^2 := by
  have ht := mul_le_mul_of_nonneg_left hw' (sq_nonneg x)
  have hp := mul_nonneg (sq_nonneg x) hw
  have hs : x^2 ≤ 1 := by nlinarith only [hx,hx']
  fin_cases i <;> simp [axis, mul_pow, Real.sq_sqrt hw] <;>
    linarith only [ht,hp,hs]

/-- Hence an error of order x²W costs a factor at most two in the
rescaled entries, including in the last row and column. -/
theorem axis_product {w : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hw : 0 < w) (hw' : w ≤ 2)
    (i j : Fin 5) : x^2 * w ≤ 2 * (axis x w i * axis x w j) := by
  rcases le_total (axis x w i) (axis x w j) with h | h
  · exact (axis_sq hx hx' hw.le hw' i).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (axis_pos hx hw i).le) (by norm_num))
  · exact (axis_sq hx hx' hw.le hw' j).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (axis_pos hx hw j).le) (by norm_num))

abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

theorem Expansion.stable_unscaled (h : Expansion χ d e δ x β) (hx : 0 < x)
    (hδ : δ ≤ 1 / 256) (hw : 0 < W χ d e) (E : Mat)
    (hE : ∀ i j, |E i j| ≤ 1 / 2560 * (axis x (W χ d e) i * axis x (W χ d e) j))
    (ξ : Vec) : 1 / 512 * mass x (W χ d e) ξ ≤ β.value ξ + perturbation E ξ := by
  let D := axis x (W χ d e)
  let H : Mat := Matrix.of fun i j => E i j / (D i * D j)
  have hd (i : Fin 5) : 0 < D i := axis_pos hx hw i
  have hh (i j : Fin 5) : |H i j| ≤ 1 / 2560 := by
    change |E i j / (D i * D j)| ≤ _
    rw [abs_div, abs_of_pos (mul_pos (hd i) (hd j)), div_le_iff₀ (mul_pos (hd i) (hd j))]
    exact hE i j
  have he : perturbation H (scale x (W χ d e) ξ) = perturbation E ξ := by
    unfold perturbation
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [axis_scale,axis_scale]
    change E i j / (D i * D j) * (D i * ξ i) * (D j * ξ j) = _
    field_simp [(hd i).ne',(hd j).ne']
  rw [← he]
  exact h.stable_entries hx hδ H hh ξ

/-- The connection part has no last row or column. Its remaining entries
are estimated independently of W. The added term has size O(x²W)
in all the entries, and the proof needs no derivatives of W. -/
structure Errors (x w : ℝ) (P H : Mat) : Prop where
  last : ∀ i j, i = 4 ∨ j = 4 → P i j = 0
  connection : ∀ i j, i ≠ 4 → j ≠ 4 →
    |P i j| ≤ 1 / 5120 * (axis x 1 i * axis x 1 j)
  cutoff : ∀ i j, |H i j| ≤ 1 / 10240 * (x^2 * w)

theorem Expansion.stable_split (h : Expansion χ d e δ x β) (hx : 0 < x) (hx' : x ≤ 1)
    (hδ : δ ≤ 1 / 256) (hw : 0 < W χ d e) {P H : Mat} (he : Errors x (W χ d e) P H)
    (ξ : Vec) : 1 / 512 * mass x (W χ d e) ξ ≤ β.value ξ + perturbation (P + H) ξ := by
  apply h.stable_unscaled hx hδ hw
  intro i j
  have hp : |P i j| ≤ 1 / 5120 * (axis x (W χ d e) i * axis x (W χ d e) j) := by
    by_cases hi : i = 4 ∨ j = 4
    · rw [he.last _ _ hi, abs_zero]
      exact mul_nonneg (by norm_num) (mul_pos (axis_pos hx hw i) (axis_pos hx hw j)).le
    obtain ⟨hi,hj⟩ := not_or.mp hi
    rw [axis_nonlast x _ i hi, axis_nonlast x _ j hj]
    exact he.connection i j hi hj
  rw [Matrix.add_apply]
  apply (abs_add_le _ _).trans
  linarith only [hp,he.cutoff i j,axis_product hx hx' hw h.cutoff.bounded i j]


theorem mass_pos {w : ℝ} (hx : 0 < x) (hw : 0 < w) {ξ : Vec} (hξ : ξ ≠ 0) :
    0 < mass x w ξ := by
  rw [← mass_scale hw.le]
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra! h
    exact hξ (funext h)
  refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,?_⟩
  rw [axis_scale]
  exact sq_pos_of_ne_zero (mul_ne_zero (axis_pos hx hw i).ne' hi)

theorem Cutoff.weight_pos (h : Cutoff χ d e) (hχ : 0 < χ) : 0 < W χ d e :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hχ h.increasing) (abs_nonneg e)

/-- An explicit radius for the error terms bounded by C x². The
inequalities at the first block are accounted for separately. -/
def radius (C : ℝ) := 1 / (256 * (C + 1))

theorem radius_pos {C : ℝ} (hC : 0 ≤ C) : 0 < radius C := by
  unfold radius
  positivity

theorem small_error {C : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hr : x ≤ radius C) :
    x ≤ 1 ∧ C*x^2 ≤ 1 / 256 := by
  have hp : 0 < 256 * (C+1) := by positivity
  have ht := (le_div_iff₀ hp).mp hr
  have hx' : x ≤ 1 := by nlinarith only [ht,mul_nonneg hC hx.le]
  refine ⟨hx',?_⟩
  have hu : x^2 ≤ x := by nlinarith only [hx,hx']
  linarith only [ht,hx,mul_le_mul_of_nonneg_left hu hC]

/-- Uniform quantitative collar statement. Its analytic inputs are the
entry expansions and the two entrywise perturbation estimates. Neither
the radius nor the coercivity constant depends on the cutoff width. -/
theorem uniform (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x χ d e : ℝ} {β : Blocks} {P H : Mat},
      0 < x → x ≤ x₀ → 0 < χ →
      Expansion χ d e (C*x^2) x β → Errors x (W χ d e) P H →
      x^4 * W χ d e / 64 ≤ det β.A₂ β.B₂ β.R₂ ∧
      (∀ ξ, 1 / 512 * mass x (W χ d e) ξ ≤ β.value ξ + perturbation (P + H) ξ) ∧
      ∀ ξ, ξ ≠ 0 → 0 < β.value ξ + perturbation (P + H) ξ := by
  refine ⟨radius C,radius_pos hC,?_⟩
  intro x χ d e β P H hx hr hχ h he
  obtain ⟨hx',hδ⟩ := small_error hC hx hr
  have hw := h.cutoff.weight_pos hχ
  have hl := h.stable_split hx hx' hδ hw he
  exact ⟨h.det_lower hx hδ,hl,fun ξ hξ =>
    lt_of_lt_of_le (mul_pos (by norm_num) (mass_pos hx hw hξ)) (hl ξ)⟩


/-! ## Uniform passage from the normalized profile variables

The cutoff variables are k = (W, χ/W, d/W, e/W). Their range stays in
one fixed compact set. For the radial profile, use the nine quantities

* t = x², U = f₁²/x², h = x p₁,
* Δ = δ₀/x⁴ and its first two logarithmic derivatives,
* J = 1/√(U v), V = 1/v and R₁, where v = f₂².

In these variables the curvature expressions after scaling are
polynomials. Uniform continuity suffices to obtain a fixed tolerance
without requiring an asymptotic error bound for each matrix entry.
-/
namespace Profile

abbrev K := Fin 4 → ℝ
abbrev P := Fin 9 → ℝ
abbrev Output := Fin 7 → ℝ

def base : P := ![0,1,1,1/16,0,0,1,1,37/16]

/-- The entries are A₁, B₁, R₁, A₂/x², B₂/(x² W), R₂/(x² W), A₃/x².
The inward orientation fixes the displayed sign of B₁. -/
def entries (k : K) (p : P) : Output :=
  let t := p 0
  let U := p 1
  let h := p 2
  let Δ := p 3
  let J := p 6
  let w := k 0
  let α := k 1 * Δ
  let η := ((4*k 1+k 2)*Δ + k 1*p 4) * p 7 / 2
  let γ := ((12*k 1+7*k 2+k 3)*Δ + (7*k 1+2*k 2)*p 4 + k 1*p 5) * p 7 / 2
  let v := 1 - t^2*w*α
  ![(4*U-2*t^2*U*w*α-3*t*U^2+t^3*(w*α)^2)*J^2,
    ((3*U+t*w*α)*h-2*t*(1-t*U)*w*η)*J,
    p 8,
    (U^2+4*w*α-2*t*w*α*U-3*t^2*(w*α)^2)*J^2,
    (2*α*h-(3*v+1-t*U)*η)*J,
    γ+t^2*w*η^2,
    ((U+t*w*α)^2-4*w*α)*J^2+h*w*η]

theorem at_base (k : K) :
    entries k base = ![4,3,37/16,a (k 0*k 1),b (k 1) (k 2),
      r (k 1) (k 2) (k 3),a₃ (k 0*k 1) (k 0*k 2)] := by
  funext i
  fin_cases i <;> simp [entries,base,a,b,r,a₃] <;> ring

set_option maxHeartbeats 1600000 in
theorem continuous_entries : Continuous (fun z : K × P => entries z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [entries] <;> fun_prop

/-- The radius in profile space is independent of all four cutoff variables. -/
theorem uniform_entries (F : K → P → Output)
    (hF : Continuous (fun z : K × P => F z.1 z.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ Metric.closedBall (0 : K) 2, ∀ p ∈ Metric.ball base ε,
      ∀ i, |F k p i - F k base i| ≤ 1 / 256 := by
  let G := {z : K × P | ‖F z.1 z.2 - F z.1 base‖ < 1 / 256}
  have ho : IsOpen G := isOpen_lt
    (hF.sub (hF.comp
      (continuous_fst.prodMk (continuous_const (y := base))))).norm continuous_const
  have hi : Metric.closedBall (0 : K) 2 ×ˢ ({base} : Set P) ⊆ G := by
    rintro ⟨k,p⟩ ⟨_,hp⟩
    change p = base at hp
    subst p
    simp [G]
  obtain ⟨U,V,_,hV,h₁,h₂,hs⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton ho hi
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₂ (Set.mem_singleton base)))
  refine ⟨ε,hε,?_⟩
  intro k hk p hp i
  have hl : ‖F k p - F k base‖ < 1 / 256 :=
    hs (show (k,p) ∈ U ×ˢ V from ⟨h₁ hk,he hp⟩)
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using
    (norm_le_pi_norm (F k p - F k base) i).trans hl.le


def params (χ d e : ℝ) : K := ![W χ d e, χ/W χ d e, d/W χ d e, e/W χ d e]

theorem variables_mem (h : Cutoff χ d e) (hw : 0 < W χ d e) :
    params χ d e ∈ Metric.closedBall (0 : K) 2 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hn (z : ℝ) (hz : |z| ≤ W χ d e) : |z / W χ d e| ≤ 2 := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    linarith only [hw,hz]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_of_pos hw).trans_le h.bounded
  · exact hn χ (by rw [abs_of_nonneg h.nonneg]; unfold W; linarith only [h.increasing,abs_nonneg e])
  · exact hn d (by rw [abs_of_nonneg h.increasing]; unfold W; linarith only [h.nonneg,abs_nonneg e])
  · exact hn e (by unfold W; linarith only [h.nonneg,h.increasing])

def assemble (x w : ℝ) (v : Output) : Blocks :=
  ⟨v 0,v 1,v 2,x^2*v 3,x^2*(w*v 4),x^2*(w*v 5),x^2*v 6⟩

theorem expansion_of_entries (h : Cutoff χ d e) (hw : 0 < W χ d e) (hx : 0 < x)
    {v : Output} (hv : ∀ i, |v i - entries (params χ d e) base i| ≤ 1 / 256) :
    Expansion χ d e (1/256) x (assemble x (W χ d e) v) := by
  let w := W χ d e
  have hB : w * b (χ/w) (d/w) = b χ d := by
    have hn : w ≠ 0 := hw.ne'
    unfold b
    field_simp
  have hR : w * r (χ/w) (d/w) (e/w) = r χ d e := by
    have hn : w ≠ 0 := hw.ne'
    unfold r
    field_simp
  have hl (y z : ℝ) (hy : |y-z| ≤ 1 / 256) : |w*y-w*z| ≤ 1 / 256 * w := by
    rw [← mul_sub, abs_mul, abs_of_pos (show 0 < w from hw), mul_comm w]
    exact mul_le_mul_of_nonneg_right hy hw.le
  simp only [at_base] at hv
  have ha : |v 0 - 4| ≤ 1 / 256 := hv 0
  have hb : |v 1 - 3| ≤ 1 / 256 := hv 1
  have hr : |v 2 - 37/16| ≤ 1 / 256 := hv 2
  have ha' : |v 3 - a (w*(χ/w))| ≤ 1 / 256 := hv 3
  have hb' := hl (v 4) (b (χ/w) (d/w)) (hv 4)
  have hr' := hl (v 5) (r (χ/w) (d/w) (e/w)) (hv 5)
  have hd : |v 6 - a₃ (w*(χ/w)) (w*(d/w))| ≤ 1 / 256 := hv 6
  have hn : w ≠ 0 := hw.ne'
  rw [hB] at hb'
  rw [hR] at hr'
  simp only [mul_div_cancel₀ _ hn] at ha' hd
  refine ⟨h,⟨?_,?_,?_⟩,?_,?_⟩
  · exact ha.trans (by norm_num)
  · change |v 1| ≤ _
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2])
  · exact hr.trans (by norm_num)
  · simp only [assemble,mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne')]
    exact ⟨ha',hb',hr'⟩
  · simpa only [assemble,mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne')] using hd

/-- It suffices for the nine normalized profile variables to approach
their limiting values uniformly. No derivative of the quotient by W
is needed, even at arbitrarily small positive W. -/
theorem uniform_profile :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {x χ d e : ℝ} {p : P}, 0 < x → 0 < χ →
      Cutoff χ d e → p ∈ Metric.ball base ε →
      Expansion χ d e (1/256) x (assemble x (W χ d e) (entries (params χ d e) p)) := by
  obtain ⟨ε,hε,he⟩ := uniform_entries entries continuous_entries
  refine ⟨ε,hε,?_⟩
  intro x χ d e p hx hχ h hp
  have hw := h.weight_pos hχ
  exact expansion_of_entries h hw hx (he _ (variables_mem h hw) p hp)


/-- The final estimate directly in normalized profile variables. -/
theorem uniform_coercive :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {x χ d e : ℝ} {p : P} {C H : Mat},
      0 < x → x ≤ 1 → 0 < χ → Cutoff χ d e → p ∈ Metric.ball base ε →
      Errors x (W χ d e) C H →
      let β := assemble x (W χ d e) (entries (params χ d e) p)
      x^4 * W χ d e / 64 ≤ det β.A₂ β.B₂ β.R₂ ∧
      (∀ ξ, 1 / 256 * mass x (W χ d e) ξ ≤ β.value ξ) ∧
      (∀ ξ, 1 / 512 * mass x (W χ d e) ξ ≤ β.value ξ + perturbation (C + H) ξ) ∧
      ∀ ξ, ξ ≠ 0 → 0 < β.value ξ + perturbation (C + H) ξ := by
  obtain ⟨ε,hε,hp⟩ := uniform_profile
  refine ⟨ε,hε,?_⟩
  intro x χ d e p C H hx hx' hχ h hm he
  have hw := h.weight_pos hχ
  have hb := hp hx hχ h hm
  have hl := hb.stable_split hx hx' le_rfl hw he
  exact ⟨hb.det_lower hx le_rfl, hb.coercive hx le_rfl, hl,
    fun ξ hξ => lt_of_lt_of_le (mul_pos (by norm_num) (mass_pos hx hw hξ)) (hl ξ)⟩

end Profile
end Twisted.ScaledBlocks
end

/-! ## Sec2Cutoff -/

/-!
# Section 2. A profile with uniform logarithmic derivative estimates

The parameter threshold is chosen before the collar width. The constants
come from a compact transition interval and explicit estimates on the
Gaussian tail. The expression in Background.flatten is used only at
positive radii. Its extension at the core is a separate function.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Profile
open Filter Set Topology
open scoped ContDiff
open Background ScaledBlocks

structure Admissible (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  mono : Monotone ψ
  left : ∀ s ≤ 0, ψ s = 0
  right : ∀ s ≥ 2, ψ s = s ^ 2

/-- A concrete profile, already quadratic from 1 onwards. -/
def psi (s : ℝ) : ℝ := Real.smoothTransition s * s ^ 2

theorem psi_admissible : Admissible psi := by
  constructor
  · exact Real.smoothTransition.contDiff.mul (show ContDiff ℝ ∞ (fun s : ℝ => s^2) by fun_prop)
  · intro s t h
    unfold psi
    rcases le_total s 0 with hs | hs
    · rw [Real.smoothTransition.zero_of_nonpos hs, zero_mul]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
    · exact mul_le_mul (Real.smoothTransition.monotone h)
        (pow_le_pow_left₀ hs h _) (sq_nonneg _) (Real.smoothTransition.nonneg _)
  · intro s hs
    simp [psi,Real.smoothTransition.zero_of_nonpos hs]
  · intro s hs
    simp [psi,Real.smoothTransition.one_of_one_le (show 1 ≤ s by linarith)]

variable {ψ : ℝ → ℝ} {ε r x s : ℝ}

theorem Admissible.nonneg (h : Admissible ψ) (s : ℝ) : 0 ≤ ψ s := by
  rcases le_total s 0 with hs | hs
  · exact (h.left s hs).ge
  · exact (h.left 0 le_rfl).ge.trans (h.mono hs)

theorem Admissible.deriv_smooth (h : Admissible ψ) : ContDiff ℝ ∞ (deriv ψ) :=
  (contDiff_infty_iff_deriv.mp h.smooth).2

theorem Admissible.left_jet (h : Admissible ψ) (hs : s < 0) :
    deriv ψ s = 0 ∧ deriv (deriv ψ) s = 0 := by
  have he : ψ =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact h.left t ht.le
  have hd : deriv ψ =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [he.deriv] with t ht
    exact ht.trans (deriv_const _ _)
  exact ⟨hd.self_of_nhds,hd.deriv_eq.trans (deriv_const _ _)⟩

theorem Admissible.right_jet (h : Admissible ψ) (hs : 2 < s) :
    deriv ψ s = 2*s ∧ deriv (deriv ψ) s = 2 := by
  have he : ψ =ᶠ[𝓝 s] (fun t => t^2) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact h.right t ht.le
  have hd : deriv ψ =ᶠ[𝓝 s] (fun t => 2*t) := by
    filter_upwards [he.deriv] with t ht
    rw [ht,deriv_pow_field]
    norm_num
  refine ⟨hd.self_of_nhds, hd.deriv_eq.trans ?_⟩
  simpa using ((hasDerivAt_id' s).const_mul (2:ℝ)).deriv

/-- This controls both exponentially weighted powers of the first
derivative and the unweighted second derivative needed for convexity. -/
theorem Admissible.bounds (h : Admissible ψ) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ s : ℝ,
      deriv ψ s * Real.exp (-ψ s) ≤ C ∧
      (deriv ψ s)^2 * Real.exp (-ψ s) ≤ C ∧
      |deriv (deriv ψ) s| ≤ C := by
  let J := fun s => (deriv ψ s + (deriv ψ s)^2) * Real.exp (-ψ s) + |deriv (deriv ψ) s|
  have hp := h.deriv_smooth.continuous
  have hq := h.deriv_smooth.continuous_deriv (by simp)
  have hc : Continuous J := ((hp.add (hp.pow 2)).mul h.smooth.continuous.neg.rexp).add hq.abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  let C := max (8:ℝ) M
  have h8 : 8 ≤ C := le_max_left _ _
  refine ⟨C,h8,?_⟩
  intro s
  have ht : J s ≤ C := by
    rcases lt_or_ge s 0 with hs | hs
    · obtain ⟨h₀,h₁⟩ := h.left_jet hs
      simp [J,h₀,h₁]
      linarith
    rcases le_or_gt s 2 with hr | hr
    · have hb := hM s ⟨hs,hr⟩
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans (hb.trans (le_max_right _ _))
    obtain ⟨h₀,h₁⟩ := h.right_jet hr
    have hb : (2*s+(2*s)^2) / Real.exp (s^2) ≤ 6 := by
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      nlinarith only [Real.add_one_le_exp (s^2),sq_nonneg (s-1)]
    unfold J
    rw [h₀,h₁,h.right s hr.le, Real.exp_neg, ← div_eq_mul_inv, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  unfold J at ht
  rw [add_mul] at ht
  have ha := mul_nonneg (h.mono.deriv_nonneg (x := s)) (Real.exp_pos (-ψ s)).le
  have hb := mul_nonneg (sq_nonneg (deriv ψ s)) (Real.exp_pos (-ψ s)).le
  exact ⟨by linarith [abs_nonneg (deriv (deriv ψ) s)],
    by linarith [abs_nonneg (deriv (deriv ψ) s)], by linarith⟩

/-- Logarithmic radial differentiation. -/
def dot (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

def argument (ε r x : ℝ) : ℝ := ε * Real.log (r / x)

theorem argument_deriv (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (argument ε r) (-ε/x) x := by
  have hd := (((Real.hasDerivAt_log hx.ne').const_sub (Real.log r)).const_mul ε)
  have he : argument ε r =ᶠ[𝓝 x] (fun t => ε * (Real.log r - Real.log t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact congrArg (ε * ·) (Real.log_div hr.ne' ht.ne')
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  ring

theorem Admissible.smooth_at (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (flatten ψ ε r) x := by
  have he : ContDiffAt ℝ ∞ (fun t => ε * Real.log (r/t)) x :=
    contDiffAt_const.mul ((contDiffAt_const.div contDiffAt_id hx.ne').log (div_pos hr hx).ne')
  exact (h.smooth.contDiffAt.comp x he).neg.exp

theorem Admissible.flatten_one (h : Admissible ψ) (hε : 0 ≤ ε) (hr : 0 < r) (hx : r ≤ x) :
    flatten ψ ε r x = 1 := by
  have hp := hr.trans_le hx
  have hl := Real.log_nonpos (div_nonneg hr.le hp.le) ((div_le_one hp).mpr hx)
  rw [flatten, h.left _ (mul_nonpos_of_nonneg_of_nonpos hε hl), neg_zero, Real.exp_zero]

theorem Admissible.first_deriv (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (flatten ψ ε r)
      (ε * deriv ψ (argument ε r x) * flatten ψ ε r x / x) x := by
  have hd := (h.smooth.differentiable (by simp) (argument ε r x)).hasDerivAt
  apply (hd.comp x (argument_deriv ε hr hx)).neg.exp.congr_deriv
  change flatten ψ ε r x * (-(deriv ψ (argument ε r x) * (-ε/x))) = _
  ring

theorem Admissible.dot_eq (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    dot (flatten ψ ε r) x = ε * deriv ψ (argument ε r x) * flatten ψ ε r x := by
  rw [dot,(h.first_deriv ε hr hx).deriv,mul_div_cancel₀ _ hx.ne']

theorem Admissible.dot_deriv (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (dot (flatten ψ ε r))
      (ε^2 * ((deriv ψ (argument ε r x))^2 - deriv (deriv ψ) (argument ε r x)) *
        flatten ψ ε r x / x) x := by
  have hd := (h.deriv_smooth.differentiable (by simp) (argument ε r x)).hasDerivAt
  have hp := (hd.comp x (argument_deriv ε hr hx)).const_mul ε
  have he : dot (flatten ψ ε r) =ᶠ[𝓝 x]
      (fun t => ε * deriv ψ (argument ε r t) * flatten ψ ε r t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact h.dot_eq ε hr ht
  apply ((hp.mul (h.first_deriv ε hr hx)).congr_of_eventuallyEq he).congr_deriv
  simp only [Function.comp_apply]
  ring

theorem Admissible.dot_dot_eq (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    dot (dot (flatten ψ ε r)) x =
      ε^2 * ((deriv ψ (argument ε r x))^2 - deriv (deriv ψ) (argument ε r x)) *
        flatten ψ ε r x := by
  rw [dot,(h.dot_deriv ε hr hx).deriv,mul_div_cancel₀ _ hx.ne']

/-- The lower bound on the second derivative is relative to χ even
when the cutoff is arbitrarily small. -/
theorem cutoff_of_bounds {χ p q C : ℝ} (hχ : 0 ≤ χ) (hu : χ ≤ 1) (hp : 0 ≤ p)
    (hC : 8 ≤ C) (h₁ : p*χ ≤ C) (h₂ : p^2*χ ≤ C) (h₃ : |q| ≤ C)
    (hε : 0 ≤ ε) (hs : ε ≤ (1/100)/C) :
    Cutoff χ (ε*p*χ) (ε^2*(p^2-q)*χ) := by
  have hc : 0 < C := by linarith
  have hsmall := (le_div_iff₀ hc).mp hs
  have hle : ε ≤ 1 :=
    (le_of_mul_le_mul_right (by linarith only [hsmall,hC] : ε*C ≤ 1*C) hc)
  have hsq : ε^2*C ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hε hle (by decide : (2:ℕ) ≠ 0)) hc.le).trans hsmall
  have hd : ε*p*χ ≤ 1/100 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hε).trans hsmall
  have he : -χ/10 ≤ ε^2*(p^2-q)*χ := by
    have ha := mul_le_mul_of_nonneg_right hsq hχ
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show -C ≤ p^2-q by
        linarith only [sq_nonneg p,(abs_le.mp h₃).2]) (sq_nonneg ε)) hχ
    linarith only [ha,hb,hχ]
  have het : |ε^2*(p^2-q)*χ| ≤ 1/50 := by
    have ha : |q| * χ ≤ C := (mul_le_of_le_one_right (abs_nonneg _) hu).trans h₃
    have hb : |p^2-q| * χ ≤ C + C := by
      apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hχ).trans
      rw [add_mul, abs_of_nonneg (sq_nonneg p)]
      exact add_le_add h₂ ha
    rw [abs_mul,abs_mul,abs_of_nonneg hχ,abs_of_nonneg (sq_nonneg ε),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg ε)).trans (by linarith only [hsq])
  refine ⟨hχ,hu,mul_nonneg (mul_nonneg hε hp) hχ,hd,he,?_⟩
  unfold W
  linarith only [hu,hd,het]

/-- The threshold works simultaneously for all radii and collar widths. -/
theorem Admissible.uniform_cutoff (h : Admissible ψ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ r x : ℝ, 0 < r → 0 < x →
      Cutoff (flatten ψ ε r x) (dot (flatten ψ ε r) x) (dot (dot (flatten ψ ε r)) x) := by
  obtain ⟨C,hC,hb⟩ := h.bounds
  have hc : 0 < C := by linarith
  refine ⟨(1/100)/C,by positivity,?_⟩
  intro ε hε hs r x hr hx
  rw [h.dot_dot_eq ε hr hx,h.dot_eq ε hr hx]
  obtain ⟨h₁,h₂,h₃⟩ := hb (argument ε r x)
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg (argument ε r x)))
  exact cutoff_of_bounds (Real.exp_pos _).le hu h.mono.deriv_nonneg hC h₁ h₂ h₃ hε hs

theorem cutoff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ r x : ℝ, 0 < r → 0 < x →
      Cutoff (flatten psi ε r x) (dot (flatten psi ε r) x) (dot (dot (flatten psi ε r)) x) := by
  obtain ⟨ε₀,h₀,hc⟩ := psi_admissible.uniform_cutoff
  exact ⟨ε₀,h₀,fun ε hε => hc ε hε.le⟩

/-! ## Extension through the core

The real logarithm in the raw formula is totalized in Lean. To express
the correct germ of the profile at the core we set it to zero on x ≤ 0.
The derivative calculation below treats every order at once using
polynomials in log(r/x).
-/

open Polynomial

def extend (ψ : ℝ → ℝ) (ε r x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else flatten ψ ε r x

theorem extend_pos (ψ : ℝ → ℝ) (ε r : ℝ) (hx : 0 < x) :
    extend ψ ε r x = flatten ψ ε r x := if_neg hx.not_ge

theorem log_ratio_top (hr : 0 < r) :
    Tendsto (fun x => Real.log (r/x)) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (Real.log r-b))] with x hx ht
  rw [Real.log_div hr.ne' (show 0 < x from hx).ne']
  linarith

def tail (ε r : ℝ) (n : ℕ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else P.eval (Real.log (r/x)) *
    Real.exp (n * Real.log (r/x) - (ε * Real.log (r/x))^2)

theorem gaussian_decay (hε : 0 < ε) (n : ℕ) (P : ℝ[X]) :
    Tendsto (fun t => P.eval t * Real.exp (n*t - (ε*t)^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => ‖P.eval t / Real.exp t‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using P.tendsto_div_exp_atTop.norm
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (((n:ℝ)+1)/ε^2), eventually_ge_atTop 0] with t h ht
  have hl : n*t - (ε*t)^2 ≤ -t := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hε)).mp h) ht
    linarith only [hm]
  rw [div_eq_mul_inv, ← Real.exp_neg,norm_mul,norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (norm_nonneg _)

theorem tail_limit (hε : 0 < ε) (hr : 0 < r) (n : ℕ) (P : ℝ[X]) :
    Tendsto (tail ε r n P) (𝓝 0) (𝓝 0) := by
  unfold tail
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  exact (gaussian_decay hε n P).comp (log_ratio_top hr)

theorem tail_step (ε : ℝ) (hr : 0 < r) (hx : 0 < x) (n : ℕ) :
    Real.exp (((n+1:ℕ):ℝ) * Real.log (r/x) - (ε * Real.log (r/x))^2) =
    Real.exp (n * Real.log (r/x) - (ε * Real.log (r/x))^2) * (r/x) := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_right_comm,
    Real.exp_add,Real.exp_log (div_pos hr hx)]

def next (ε r : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  C r⁻¹ * ((C (2*ε^2) * X - C (n:ℝ)) * P - derivative P)

theorem tail_deriv_zero (hε : 0 < ε) (hr : 0 < r) (n : ℕ) (P : ℝ[X]) :
    HasDerivAt (tail ε r n P) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := (tail_limit hε hr (n+1) (C r⁻¹ * P)).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  refine ht.congr' (Eventually.of_forall (fun x => ?_))
  rw [slope_def_field]
  rcases le_or_gt x 0 with hx | hx
  · simp [tail,hx]
  · simp only [tail,hx.not_ge,if_false,le_refl,if_true,sub_zero,eval_mul,eval_C,
      tail_step ε hr hx n]
    field_simp

theorem tail_deriv (hε : 0 < ε) (hr : 0 < r) (n : ℕ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (tail ε r n P) (tail ε r (n+1) (next ε r n P) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [show tail ε r (n+1) (next ε r n P) x = 0 from if_pos hx.le]
    apply (hasDerivAt_const x 0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact if_pos ht.le
  · simpa only [show tail ε r (n+1) (next ε r n P) 0 = 0 from if_pos le_rfl] using
      tail_deriv_zero hε hr n P
  · have hl : HasDerivAt (fun y => Real.log (r/y)) (-1/x) x := by
      have he : argument 1 r = (fun y => Real.log (r/y)) := by funext y; simp [argument]
      rw [← he]
      exact argument_deriv 1 hr hx
    have hd (t : ℝ) : HasDerivAt (fun t => n*t - (ε*t)^2)
        ((n:ℝ) - 2*ε^2*t) t := by
      apply (((hasDerivAt_id' t).const_mul (n:ℝ)).sub
        (((hasDerivAt_id' t).const_mul ε).fun_pow 2)).congr_deriv
      norm_num
      ring
    have hg := ((P.hasDerivAt (Real.log (r/x))).mul (hd (Real.log (r/x))).exp).comp x hl
    have he : tail ε r n P =ᶠ[𝓝 x] (fun t => P.eval t * Real.exp (n*t - (ε*t)^2)) ∘
        (fun y => Real.log (r/y)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact if_neg (not_le.mpr hy)
    apply (hg.congr_of_eventuallyEq he).congr_deriv
    simp only [tail,hx.not_ge,if_false,next,eval_mul,eval_C,eval_X,eval_sub,tail_step ε hr hx n]
    field_simp
    ring

theorem tail_smooth (hε : 0 < ε) (hr : 0 < r) (n : ℕ) (P : ℝ[X]) :
    ContDiff ℝ ∞ (tail ε r n P) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing n P with
  | zero =>
    have hd : Differentiable ℝ (tail ε r n P) :=
      fun x => (tail_deriv hε hr n P x).differentiableAt
    simpa using hd.continuous
  | succ k ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
    refine ⟨fun x => (tail_deriv hε hr n P x).differentiableAt, by simp, ?_⟩
    rw [show deriv (tail ε r n P) = tail ε r (n+1) (next ε r n P) from
      funext (fun x => (tail_deriv hε hr n P x).deriv)]
    exact ih _ _

theorem tail_flat (hε : 0 < ε) (hr : 0 < r) (n : ℕ) (P : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (tail ε r n P) 0 = 0 := by
  induction k generalizing n P with
  | zero => simp [tail]
  | succ k ih =>
    rw [iteratedDeriv_succ',show deriv (tail ε r n P) = tail ε r (n+1) (next ε r n P)
      from funext (fun x => (tail_deriv hε hr n P x).deriv)]
    exact ih _ _

theorem Admissible.extend_germ (h : Admissible ψ) (hε : 0 < ε) (hr : 0 < r) :
    extend ψ ε r =ᶠ[𝓝 0] tail ε r 0 1 := by
  have ht := ((log_ratio_top hr).const_mul_atTop hε).eventually (eventually_ge_atTop 2)
  have hp : ∀ᶠ x : ℝ in 𝓝 0, 0 < x → 2 ≤ argument ε r x :=
    eventually_nhdsWithin_iff.mp ht
  filter_upwards [hp] with x hx
  rcases le_or_gt x 0 with hz | hz
  · simp [extend,tail,hz]
  · rw [extend_pos ψ ε r hz,flatten,h.right (ε * Real.log (r/x)) (hx hz)]
    simp [tail,hz.not_ge]

theorem Admissible.extend_smooth (h : Admissible ψ) (hε : 0 < ε) (hr : 0 < r) :
    ContDiff ℝ ∞ (extend ψ ε r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_pos hy.le
  · exact (tail_smooth hε hr 0 1).contDiffAt.congr_of_eventuallyEq (h.extend_germ hε hr)
  · apply (h.smooth_at ε hr hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact extend_pos ψ ε r hy

theorem Admissible.extend_flat (h : Admissible ψ) (hε : 0 < ε) (hr : 0 < r) (k : ℕ) :
    iteratedDeriv k (extend ψ ε r) 0 = 0 :=
  ((h.extend_germ hε hr).iteratedDeriv_eq k).trans (tail_flat hε hr 0 1 k)

/-- Conversion to ordinary first and second radial derivatives, for the
curvature formulas that use x²χ″ rather than the second logarithmic derivative. -/
theorem Admissible.second_radial (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    x^2 * deriv (deriv (flatten ψ ε r)) x =
      dot (dot (flatten ψ ε r)) x - dot (flatten ψ ε r) x := by
  have hf : DifferentiableAt ℝ (deriv (flatten ψ ε r)) x := by
    have he : deriv (flatten ψ ε r) =ᶠ[𝓝 x]
        (fun t => dot (flatten ψ ε r) t / t) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (mul_div_cancel_left₀ _ ht.ne').symm
    exact ((h.dot_deriv ε hr hx).differentiableAt.div differentiableAt_id
      hx.ne').congr_of_eventuallyEq he
  have hd : HasDerivAt (dot (flatten ψ ε r))
      (1 * deriv (flatten ψ ε r) x + x * deriv (deriv (flatten ψ ε r)) x) x :=
    (hasDerivAt_id' x).mul hf.hasDerivAt
  rw [dot,hd.deriv,dot]
  ring

/-- The Section 2 choice with the threshold independent of the width.
The zero extension is smooth across the core, and agrees with the raw
formula at every positive radius. -/
theorem profile :
    Admissible psi ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ r : ℝ, 0 < r →
        ContDiff ℝ ∞ (extend psi ε r) ∧
        (∀ k : ℕ, iteratedDeriv k (extend psi ε r) 0 = 0) ∧
        (∀ x ≥ r, flatten psi ε r x = 1) ∧
        ∀ x > 0, extend psi ε r x = flatten psi ε r x ∧
          Cutoff (flatten psi ε r x) (dot (flatten psi ε r) x)
            (dot (dot (flatten psi ε r)) x) := by
  obtain ⟨ε₀,h₀,hc⟩ := cutoff
  refine ⟨psi_admissible,ε₀,h₀,?_⟩
  intro ε hε hs r hr
  exact ⟨psi_admissible.extend_smooth hε hr,psi_admissible.extend_flat hε hr,
    fun _ hx => psi_admissible.flatten_one hε.le hr hx,
    fun x hx => ⟨extend_pos psi ε r hx,hc ε hε hs r x hr hx⟩⟩

end Twisted.Profile
end

/-! ## Sec4Radial -/

/-!
# Section 4. The exceptional row of the radial curvature block

In an x-independent frame write G for the tangential metric, including
the unit radial entry as a constant fourth direction if desired. A
variation along the fixed ray is G(x) + s x H. The radial curvature
block is evaluated here as −G''/2 + G' G⁻¹ G'/4. Both radial derivatives
and the derivative with respect to the perturbation parameter are
ordinary derivatives. The matrix inverse is the ordinary nonsingular
inverse, with no assumed differentiation law.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.RadialBlock
open Matrix Filter Topology
open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Vec := Fin 4 → ℝ

def pair (M : Mat) (U V : Vec) : ℝ := U ⬝ᵥ (M *ᵥ V)

def entry (U V : Vec) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => pair M U V
    map_add' := fun A B => by simp [pair, add_mulVec, dotProduct_add]
    map_smul' := fun r A => by simp [pair, smul_mulVec, dotProduct_smul] }

theorem pair_symm {M : Mat} (hm : M.IsSymm) (U V : Vec) :
    pair M U V = pair M V U := by
  unfold pair
  rw [dotProduct_mulVec, ← mulVec_transpose, hm.eq, dotProduct_comm]

theorem pair_add (A B : Mat) (U V : Vec) :
    pair (A + B) U V = pair A U V + pair B U V :=
  map_add (entry U V) A B

theorem pair_smul (r : ℝ) (A : Mat) (U V : Vec) :
    pair (r • A) U V = r * pair A U V := map_smul (entry U V) r A

theorem pair_neg (A : Mat) (U V : Vec) : pair (-A) U V = -pair A U V :=
  map_neg (entry U V) A

theorem pair_mul_left (A B : Mat) (U V : Vec) :
    pair (A * B) U V = pair B (Aᵀ *ᵥ U) V := by
  unfold pair
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem pair_mul_right (A B : Mat) (U V : Vec) :
    pair (A * B) U V = pair A U (B *ᵥ V) := by
  unfold pair
  rw [mulVec_mulVec]

theorem inverse_derivative {M : ℝ → Mat} {A : Mat} {t : ℝ}
    (hd : HasDerivAt M A t) (hi : IsUnit (M t)) :
    HasDerivAt (fun s => (M s)⁻¹) (-(M t)⁻¹ * A * (M t)⁻¹) t := by
  have hh := hasFDerivAt_ringInverse (𝕜 := ℝ) hi.unit
  rw [hi.unit_spec] at hh
  have he : (↑(hi.unit⁻¹) : Mat) = (M t)⁻¹ := by
    rw [← Ring.inverse_unit, hi.unit_spec, Matrix.nonsing_inv_eq_ringInverse]
  rw [he] at hh
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    neg_mul] using hh.comp_hasDerivAt t hd

/-- A metric varying along a fixed physical ray. H is constant along that ray. -/
def deform (G : ℝ → Mat) (H : Mat) (s x : ℝ) : Mat := G x + s • (x • H)

def radial (G : ℝ → Mat) (x : ℝ) : Mat :=
  (-(1/2) : ℝ) • deriv (deriv G) x + (1/4 : ℝ) • (deriv G x * (G x)⁻¹ * deriv G x)

def radialEntry (G : ℝ → Mat) (H : Mat) (x : ℝ) (U V : Vec) (s : ℝ) : ℝ :=
  pair (radial (deform G H s) x) U V

variable {G : ℝ → Mat} {x : ℝ}

theorem deform_deriv (hG : DifferentiableAt ℝ G x) (H : Mat) (s : ℝ) :
    deriv (deform G H s) x = deriv G x + s • H := by
  simpa only [deform, one_smul] using (hG.hasDerivAt.fun_add
    (((hasDerivAt_id' x).smul_const H).fun_const_smul s)).deriv

theorem deform_second (hG : ContDiffAt ℝ 2 G x) (H : Mat) (s : ℝ) :
    deriv (deriv (deform G H s)) x = deriv (deriv G) x := by
  have he : deriv (deform G H s) =ᶠ[𝓝 x] fun y => deriv G y + s • H := by
    filter_upwards [hG.eventually (by simp)] with y hy
    exact deform_deriv (hy.differentiableAt (by norm_num)) H s
  have hd : ContDiffAt ℝ 1 (deriv G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  rw [he.deriv_eq]
  exact ((hd.differentiableAt le_rfl).hasDerivAt.add_const (s • H)).deriv

/-- The two differentiated outer factors and the differentiated inverse. -/
def matrixVariation (M D H : Mat) (x : ℝ) : Mat :=
  H * (M⁻¹ * D) + (D * M⁻¹) * H + -((D * M⁻¹) * (x • H) * (M⁻¹ * D))

theorem radial_derivative (hG : ContDiffAt ℝ 2 G x) (hi : IsUnit (G x)) (H : Mat) :
    HasDerivAt (fun s => radial (deform G H s) x)
      ((1/4 : ℝ) • matrixVariation (G x) (deriv G x) H x) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => deriv G x + s • H) H 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add (deriv G x))
  have h₂ : HasDerivAt (fun s : ℝ => deform G H s x) (x • H) 0 := by
    simpa only [one_smul, deform] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (x • H)).const_add (G x))
  have ht := inverse_derivative h₂ (by simp [deform, hi])
  simp only [radial, deform_deriv (hG.differentiableAt (by norm_num)), deform_second hG]
  have h := ((((h₁.fun_mul ht).fun_mul h₁).fun_const_smul (1/4 : ℝ)).const_add
    ((-(1/2) : ℝ) • deriv (deriv G) x))
  apply h.congr_deriv
  simp only [deform, zero_smul, add_zero, matrixVariation, add_mul, neg_mul, mul_neg, mul_assoc]
  abel_nf

theorem radialEntry_derivative (hG : ContDiffAt ℝ 2 G x) (hi : IsUnit (G x))
    (H : Mat) (U V : Vec) :
    HasDerivAt (radialEntry G H x U V)
      (pair (matrixVariation (G x) (deriv G x) H x) U V / 4) 0 := by
  have ht := (entry U V).hasFDerivAt.comp_hasDerivAt 0 (radial_derivative hG hi H)
  refine ht.congr_deriv ?_
  change pair ((1/4 : ℝ) • matrixVariation (G x) (deriv G x) H x) U V = _
  rw [pair_smul]
  ring

/-- The inverse term differentiates to a bilinear expression in the
two vectors with the index raised using the initial metric. -/
theorem matrixVariation_pair {M D : Mat} (hm : M.IsSymm) (hd : D.IsSymm)
    (H : Mat) (x : ℝ) (U V : Vec) :
    let S := M⁻¹ * D
    pair (matrixVariation M D H x) U V =
      pair H U (S *ᵥ V) + pair H (S *ᵥ U) V - x * pair H (S *ᵥ U) (S *ᵥ V) := by
  have he : D * M⁻¹ = (M⁻¹ * D)ᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, hm.eq, hd.eq]
  dsimp only
  rw [matrixVariation, he, pair_add, pair_add, pair_neg,
    pair_mul_right H, pair_mul_left _ H, pair_mul_right _ (M⁻¹ * D),
    pair_mul_left _ (x • H), transpose_transpose, pair_smul, sub_eq_add_neg]

private def transposeMap : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => Mᵀ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def applyMap (U : Vec) : Mat →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M *ᵥ U
    map_add' := fun A B => add_mulVec A B U
    map_smul' := fun r A => smul_mulVec r A U }

theorem symm_derivative (hd : DifferentiableAt ℝ G x)
    (hs : ∀ᶠ y in 𝓝 x, (G y).IsSymm) : (deriv G x).IsSymm := by
  have ht := transposeMap.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
  have he : G =ᶠ[𝓝 x] transposeMap ∘ G := hs.mono fun y hy => hy.eq.symm
  exact (ht.congr_of_eventuallyEq he).unique hd.hasDerivAt

/-- At the point in question the distinguished horizontal vector E
is dual to the covector b β. No diagonal assumption on the matrix is
needed. The covector β is represented by its four coefficients. -/
structure Ray (G : ℝ → Mat) (H : Mat) (b : ℝ → ℝ) (x : ℝ) (E β : Vec) : Prop where
  smooth : ContDiffAt ℝ 2 G x
  symmetric : ∀ᶠ y in 𝓝 x, (G y).IsSymm
  invertible : IsUnit (G x)
  Hsymm : H.IsSymm
  bdiff : DifferentiableAt ℝ b x
  bpos : 0 < b x
  dual : G x *ᵥ E = b x • β

/-- Along the fixed horizontal vector U the metric is the sum of an
x-independent covector and the rank-one term b β(U) β. This is a
statement about metric values near x, with no derivative hypotheses. -/
def Horizontal (G : ℝ → Mat) (b : ℝ → ℝ) (x : ℝ) (β U : Vec) : Prop :=
  ∃ A : Vec, ∀ᶠ y in 𝓝 x, G y *ᵥ U = A + (b y * (β ⬝ᵥ U)) • β

variable {H : Mat} {b : ℝ → ℝ} {E β U V : Vec}

theorem Horizontal.derivative (hu : Horizontal G b x β U)
    (hd : DifferentiableAt ℝ G x) (hb : DifferentiableAt ℝ b x) :
    deriv G x *ᵥ U = (deriv b x * (β ⬝ᵥ U)) • β := by
  obtain ⟨A,he⟩ := hu
  have hl := (applyMap U).hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
  have hr := ((hb.hasDerivAt.mul_const (β ⬝ᵥ U)).smul_const β).const_add A
  exact hl.unique (hr.congr_of_eventuallyEq he)

theorem Ray.raised (h : Ray G H b x E β) (hu : Horizontal G b x β U) :
    ((G x)⁻¹ * deriv G x) *ᵥ U = (deriv b x / b x * (β ⬝ᵥ U)) • E := by
  have hl : (G x)⁻¹ *ᵥ (G x *ᵥ E) = E := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.invertible),
      one_mulVec]
  have he : deriv G x *ᵥ U = (deriv b x / b x * (β ⬝ᵥ U)) • (G x *ᵥ E) := by
    rw [hu.derivative (h.smooth.differentiableAt (by norm_num)) h.bdiff, h.dual, smul_smul]
    congr 1
    field_simp [h.bpos.ne']
  rw [← mulVec_mulVec, he, mulVec_smul, hl]

/-- Section 4, including the negative contribution from the inverse matrix. -/
theorem Ray.exceptional (h : Ray G H b x E β)
    (hu : Horizontal G b x β U) (hv : Horizontal G b x β V) :
    4 * deriv (radialEntry G H x U V) 0 =
      deriv b x / b x * ((β ⬝ᵥ U) * pair H E V + (β ⬝ᵥ V) * pair H E U) -
      x * (deriv b x / b x) ^ 2 * pair H E E * (β ⬝ᵥ U) * (β ⬝ᵥ V) := by
  have hd := symm_derivative (h.smooth.differentiableAt (by norm_num)) h.symmetric
  rw [(radialEntry_derivative h.smooth h.invertible H U V).deriv,
    matrixVariation_pair h.symmetric.self_of_nhds hd, h.raised hu, h.raised hv,
    pair_symm h.Hsymm U]
  simp only [pair, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The X,X component vanishes for any horizontal X annihilated by β. -/
theorem Ray.xx_zero (h : Ray G H b x E β)
    (hu : Horizontal G b x β U) (hx : β ⬝ᵥ U = 0) :
    deriv (radialEntry G H x U U) 0 = 0 := by
  have he := h.exceptional hu hu
  simp [hx] at he
  exact he

/-- An explicit bound that retains the full weight W, including when W
is zero. The constant is independent of the flattening width. -/
theorem Ray.exceptional_bound (h : Ray G H b x E β)
    (hu : Horizontal G b x β U) (hv : Horizontal G b x β V)
    {W C M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hw : 0 ≤ W) (hw' : W ≤ 2)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hr : |deriv b x / b x| ≤ C * x^3 * W)
    (hu' : |β ⬝ᵥ U| ≤ 2) (hv' : |β ⬝ᵥ V| ≤ 2)
    (heu : |pair H E U| ≤ M) (hev : |pair H E V| ≤ M) (hee : |pair H E E| ≤ M) :
    |deriv (radialEntry G H x U V) 0| ≤ (C + 2*C^2) * M * x^3 * W := by
  let r := deriv b x / b x
  have hx₃ : x^3 ≤ 1 := pow_le_one₀ hx hx'
  have hr' : |r| ≤ C * 1 * 2 := hr.trans (by gcongr)
  have hr₂ : |r|^2 ≤ (C * x^3 * W) * (C * 1 * 2) := by
    rw [sq]
    exact mul_le_mul hr hr' (abs_nonneg _) (by positivity)
  have ha : |(β ⬝ᵥ U) * pair H E V + (β ⬝ᵥ V) * pair H E U| ≤ 2*M + 2*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have hb : |x * r^2 * pair H E E * (β ⬝ᵥ U) * (β ⬝ᵥ V)| ≤
      1 * ((C * x^3 * W) * (C * 1 * 2)) * M * 2 * 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hx]
    gcongr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← abs_of_pos (show (0:ℝ) < 4 by norm_num), ← abs_mul, h.exceptional hu hv]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hs := add_le_add (mul_le_mul hr ha (abs_nonneg _) (by positivity)) hb
  exact hs.trans (by norm_num; exact le_of_eq (by ring))

/-! ## The actual collar factor b -/

/-- The deficit δ₀ = 1 − f(π − x)². -/
def deficit (x : ℝ) : ℝ := Real.sin (x/2)^4 / (1 + Real.sin x ^ 2 / 2)

def collar (χ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - deficit x * χ x

theorem deficit_eq (x : ℝ) :
    deficit x = Real.cos ((Real.pi - x)/2)^4 / (1 + Real.sin (Real.pi - x)^2/2) := by
  rw [sub_div, Real.cos_pi_div_two_sub, Real.sin_pi_sub]
  rfl

private theorem sin_half_bound (hx : 0 ≤ x) : |Real.sin (x/2)| ≤ x/2 := by
  exact (show |Real.sin (x/2)| ≤ |x/2| from Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by positivity))

theorem deficit_bound (hx : 0 ≤ x) : 0 ≤ deficit x ∧ deficit x ≤ x^4/16 := by
  unfold deficit
  constructor
  · positivity
  calc
    _ ≤ Real.sin (x/2)^4 := div_le_self (by positivity) (by apply le_add_of_nonneg_right; positivity)
    _ = |Real.sin (x/2)|^4 := (Even.pow_abs (by decide : Even (4:ℕ)) _).symm
    _ ≤ (x/2)^4 := by gcongr; exact sin_half_bound hx
    _ = x^4/16 := by ring

theorem deficit_derivative (x : ℝ) :
    HasDerivAt deficit
      ((2 * Real.sin (x/2)^3 * Real.cos (x/2)) / (1 + Real.sin x ^ 2 / 2) -
       (Real.sin (x/2)^4 * (Real.sin x * Real.cos x)) / (1 + Real.sin x ^ 2 / 2)^2) x := by
  have hn := (((hasDerivAt_id' x).div_const 2).sin).fun_pow 4
  have hd := (((Real.hasDerivAt_sin x).fun_pow 2).div_const 2).const_add 1
  have hm : 1 + Real.sin x ^ 2 / 2 ≠ 0 := by positivity
  refine (hn.div hd hm).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem deficit_derivative_bound (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |deriv deficit x| ≤ x^3 := by
  let d := 1 + Real.sin x ^ 2 / 2
  have hd : 1 ≤ d := by unfold d; apply le_add_of_nonneg_right; positivity
  have hd₂ : 1 ≤ d^2 := one_le_pow₀ hd
  have hs := sin_half_bound hx
  have hc := Real.abs_cos_le_one (x/2)
  have h₁ : |2 * Real.sin (x/2)^3 * Real.cos (x/2)| ≤ 2 * (x/2)^3 * 1 := by
    simp only [abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    gcongr
  have h₂ : |Real.sin (x/2)^4 * (Real.sin x * Real.cos x)| ≤ (x/2)^4 * (1*1) := by
    simp only [abs_mul, abs_pow]
    gcongr
    · exact Real.abs_sin_le_one x
    · exact Real.abs_cos_le_one x
  have h₃ : x^4 ≤ x^3 := by
    rw [show 4 = 3 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hx'
  rw [(deficit_derivative x).deriv]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div]
  have hd' : 1 ≤ |d| := hd.trans (le_abs_self _)
  have hd₂' : 1 ≤ |d^2| := hd₂.trans (le_abs_self _)
  refine (add_le_add ((div_le_self (abs_nonneg _) hd').trans h₁)
    ((div_le_self (abs_nonneg _) hd₂').trans h₂)).trans ?_
  linarith [show 0 ≤ x^3 by positivity]

theorem collar_lower {χ : ℝ → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hχ : χ x ≤ 1) :
    1/2 ≤ collar χ x := by
  have hd := (mul_le_of_le_one_right (deficit_bound hx).1 hχ).trans (deficit_bound hx).2
  unfold collar
  linarith [show x^4 ≤ 1 from pow_le_one₀ hx hx']

theorem collar_differentiable {χ : ℝ → ℝ} (hd : DifferentiableAt ℝ χ x) :
    DifferentiableAt ℝ (collar χ) x :=
  (differentiableAt_const _).sub ((deficit_derivative x).differentiableAt.mul hd)

/-- The logarithmic derivative estimate only needs the first two terms
of the weight χ + xχ' + |(x∂ₓ)²χ|. -/
theorem collar_ratio {χ : ℝ → ℝ} {W : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hχ : 0 ≤ χ x) (hχ' : χ x ≤ 1) (hd : DifferentiableAt ℝ χ x)
    (hw : χ x + |x * deriv χ x| ≤ W) :
    |deriv (collar χ) x / collar χ x| ≤ 2 * x^3 * W := by
  have hb := collar_lower hx hx' hχ'
  have hb' : 0 < collar χ x := by linarith
  have h₀ : 0 ≤ W := (add_nonneg hχ (abs_nonneg _)).trans hw
  have h₁ : |deficit x| ≤ x^3 * x := by
    rw [abs_of_nonneg (deficit_bound hx).1, ← pow_succ]
    exact (deficit_bound hx).2.trans (div_le_self (by positivity) (by norm_num))
  have h₂ : |deriv (collar χ) x| ≤ x^3 * W := by
    have he := ((deficit_derivative x).differentiableAt.hasDerivAt.fun_mul hd.hasDerivAt).const_sub 1
    unfold collar
    rw [he.deriv, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hχ]
    calc
      _ ≤ x^3 * χ x + (x^3 * x) * |deriv χ x| :=
        add_le_add (mul_le_mul_of_nonneg_right (deficit_derivative_bound hx hx') hχ)
          (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      _ = x^3 * (χ x + |x * deriv χ x|) := by rw [abs_mul, abs_of_nonneg hx]; ring
      _ ≤ x^3 * W := mul_le_mul_of_nonneg_left hw (by positivity)
  rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * x^3 * W by positivity)
  exact h₂.trans (by linarith only [hmul])

theorem Ray.beta_bound (h : Ray G H b x E β) (hb : 1/2 ≤ b x)
    (he : β ⬝ᵥ E = 1) (hp : ∀ Y, 0 ≤ pair (G x) Y Y) (hu : pair (G x) U U ≤ 1) :
    |β ⬝ᵥ U| ≤ 2 := by
  have hu' : pair (G x) U E = b x * (β ⬝ᵥ U) := by
    unfold pair
    rw [h.dual, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have he' : pair (G x) E E = b x := by
    unfold pair
    rw [h.dual, dotProduct_smul, smul_eq_mul, dotProduct_comm, he, mul_one]
  have h₁ := hp (U - (β ⬝ᵥ U) • E)
  have h₂ : ∀ A B : Vec, ∀ t : ℝ, pair (G x) (A - t • B) (A - t • B) =
      pair (G x) A A - t * pair (G x) A B -
      t * pair (G x) B A + t^2 * pair (G x) B B := by
    intro A B t
    simp only [pair, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [h₂, pair_symm h.symmetric.self_of_nhds E U, hu', he'] at h₁
  have hs := mul_le_mul_of_nonneg_right hb (sq_nonneg (β ⬝ᵥ U))
  rw [abs_le]
  constructor <;> nlinarith

/-- Explicit uniform estimate for the exceptional horizontal row of
the prescribed collar metric. M bounds only the indicated evaluations
of H. It is unnecessary to divide by W at any stage. -/
theorem Ray.collar_bound {χ : ℝ → ℝ} (h : Ray G H (collar χ) x E β)
    (hu : Horizontal G (collar χ) x β U) (hv : Horizontal G (collar χ) x β V)
    {W M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hχ : 0 ≤ χ x) (hχ' : χ x ≤ 1)
    (hd : DifferentiableAt ℝ χ x) (hw : χ x + |x * deriv χ x| ≤ W) (hw' : W ≤ 2)
    (he : β ⬝ᵥ E = 1) (hp : ∀ Y, 0 ≤ pair (G x) Y Y)
    (hu' : pair (G x) U U ≤ 1) (hv' : pair (G x) V V ≤ 1)
    (heu : |pair H E U| ≤ M) (hev : |pair H E V| ≤ M) (hee : |pair H E E| ≤ M) :
    |deriv (radialEntry G H x U V) 0| ≤ 10 * M * x^3 * W := by
  have hb := collar_lower hx hx' hχ'
  have h₀ : 0 ≤ W := (add_nonneg hχ (abs_nonneg _)).trans hw
  have hh := h.exceptional_bound hu hv hx hx' h₀ hw' (C := 2) (by norm_num)
    ((abs_nonneg _).trans hee) (collar_ratio hx hx' hχ hχ' hd hw)
    (h.beta_bound hb he hp hu') (h.beta_bound hb he hp hv') heu hev hee
  norm_num at hh
  exact hh

/-! ## A ray in the prescribed collar coframe -/

/-- The covectors τ = dx, α, β, γ = dθ' + connection are constant
along the fixed ray. The last coefficient is f². -/
def square (a : Vec) : Mat := Matrix.of (fun i j => a i * a j)
def orbit (τ α β γ : Vec) (b f₂ : ℝ → ℝ) (x : ℝ) : Mat :=
  square τ + square α + b x • square β + f₂ x • square γ

variable {τ α γ : Vec} {f₂ : ℝ → ℝ}

theorem square_mul (a Y : Vec) : square a *ᵥ Y = (a ⬝ᵥ Y) • a := by
  funext i
  simp only [square, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem orbit_mul (τ α β γ : Vec) (b f₂ : ℝ → ℝ) (x : ℝ) (Y : Vec) :
    orbit τ α β γ b f₂ x *ᵥ Y =
      (τ ⬝ᵥ Y) • τ + (α ⬝ᵥ Y) • α + (b x * (β ⬝ᵥ Y)) • β +
        (f₂ x * (γ ⬝ᵥ Y)) • γ := by
  simp only [orbit, add_mulVec, smul_mulVec, square_mul, smul_smul]

theorem orbit_norm (τ α β γ : Vec) (b f₂ : ℝ → ℝ) (x : ℝ) (Y : Vec) :
    pair (orbit τ α β γ b f₂ x) Y Y =
      (τ ⬝ᵥ Y)^2 + (α ⬝ᵥ Y)^2 + b x * (β ⬝ᵥ Y)^2 + f₂ x * (γ ⬝ᵥ Y)^2 := by
  simp only [pair, orbit_mul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm Y τ, dotProduct_comm Y α, dotProduct_comm Y β, dotProduct_comm Y γ]
  ring

/-- Joint injectivity of the four covectors is the coframe condition. -/
def Coframe (τ α β γ : Vec) : Prop :=
  ∀ Y : Vec, τ ⬝ᵥ Y = 0 → α ⬝ᵥ Y = 0 → β ⬝ᵥ Y = 0 → γ ⬝ᵥ Y = 0 → Y = 0

theorem orbit_invertible (hc : Coframe τ α β γ) (hb : 0 < b x) (hf : 0 < f₂ x) :
    IsUnit (orbit τ α β γ b f₂ x) := by
  apply mulVec_injective_iff_isUnit.mp
  intro Y Z he
  let A := Y - Z
  have hz : pair (orbit τ α β γ b f₂ x) A A = 0 := by
    unfold pair A
    rw [mulVec_sub, he, sub_self, dotProduct_zero]
  rw [orbit_norm] at hz
  have ht := sq_nonneg (τ ⬝ᵥ A)
  have ha := sq_nonneg (α ⬝ᵥ A)
  have hb' := mul_nonneg hb.le (sq_nonneg (β ⬝ᵥ A))
  have hf' := mul_nonneg hf.le (sq_nonneg (γ ⬝ᵥ A))
  apply sub_eq_zero.mp
  apply hc A
  · nlinarith only [hz,ha,hb',hf']
  · nlinarith only [hz,ht,hb',hf']
  · have hz' : b x * (β ⬝ᵥ A)^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left hb.ne')
  · have hz' : f₂ x * (γ ⬝ᵥ A)^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left hf.ne')

theorem orbit_horizontal (τ α β : Vec) (b f₂ : ℝ → ℝ) (x : ℝ) (hγ : γ ⬝ᵥ U = 0) :
    Horizontal (orbit τ α β γ b f₂) b x β U := by
  refine ⟨(τ ⬝ᵥ U) • τ + (α ⬝ᵥ U) • α, Eventually.of_forall ?_⟩
  intro y
  simp [orbit_mul, hγ]

theorem orbit_ray (hc : Coframe τ α β γ)
    (hb : ContDiffAt ℝ 2 b x) (hf : ContDiffAt ℝ 2 f₂ x)
    (hb' : 0 < b x) (hf' : 0 < f₂ x) (hh : H.IsSymm)
    (hτ : τ ⬝ᵥ E = 0) (hα : α ⬝ᵥ E = 0) (hβ : β ⬝ᵥ E = 1) (hγ : γ ⬝ᵥ E = 0) :
    Ray (orbit τ α β γ b f₂) H b x E β := by
  refine ⟨?_, Eventually.of_forall ?_, orbit_invertible hc hb' hf', hh,
    hb.differentiableAt (by norm_num), hb', ?_⟩
  · exact (contDiffAt_const.add (hb.smul contDiffAt_const)).add (hf.smul contDiffAt_const)
  · intro y
    unfold Matrix.IsSymm
    ext i j
    simp only [orbit, transpose_apply, Matrix.add_apply, Matrix.smul_apply, square,
      Matrix.of_apply, smul_eq_mul]
    ring
  · simp [orbit_mul, hτ, hα, hβ, hγ]

theorem collar_smooth {χ : ℝ → ℝ} (hd : ContDiffAt ℝ 2 χ x) :
    ContDiffAt ℝ 2 (collar χ) x := by
  have he : ContDiffAt ℝ 2 deficit x := by
    unfold deficit
    exact ((((contDiffAt_id.div_const 2).sin).pow 4).div
      (contDiffAt_const.add ((contDiffAt_id.sin.pow 2).div_const 2)) (by positivity))
  exact contDiffAt_const.sub (he.mul hd)

/-- Coordinates 4 and 5 index the radial bivectors T ∧ Eₛ and T ∧ X.
The result supplies the exceptional-row and flat-entry conclusions of
the weighted estimate from the coframe and the horizontal lifts. -/
theorem orbit_rows {χ : ℝ → ℝ} {W M : ℝ} {Y : Fin 6 → Vec}
    (hc : Coframe τ α β γ) (hχ : ContDiffAt ℝ 2 χ x)
    (hf : ContDiffAt ℝ 2 f₂ x) (hf' : 0 < f₂ x) (hh : H.IsSymm)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hχ₀ : 0 ≤ χ x) (hχ₁ : χ x ≤ 1)
    (hw : χ x + |x * deriv χ x| ≤ W) (hw' : W ≤ 2)
    (hτ : τ ⬝ᵥ E = 0) (hα : α ⬝ᵥ E = 0) (hβ : β ⬝ᵥ E = 1) (hγ : γ ⬝ᵥ E = 0)
    (hhoriz : ∀ i : Fin 6, 4 ≤ i.val → γ ⬝ᵥ Y i = 0)
    (hX : β ⬝ᵥ Y 5 = 0)
    (hunit : ∀ i : Fin 6, 4 ≤ i.val →
      pair (orbit τ α β γ (collar χ) f₂ x) (Y i) (Y i) ≤ 1)
    (hbound : ∀ i : Fin 6, 4 ≤ i.val → |pair H E (Y i)| ≤ M)
    (hee : |pair H E E| ≤ M) :
    let G₀ := orbit τ α β γ (collar χ) f₂
    let row := fun i j => deriv (radialEntry G₀ H x (Y i) (Y j)) 0
    (∀ i j : Fin 6, 4 ≤ i.val → 4 ≤ j.val → |row i j| ≤ (10*M) * x^3 * W) ∧
      row 5 5 = 0 := by
  have hb := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (collar_lower hx hx' hχ₁)
  have hr := orbit_ray hc (collar_smooth hχ) hf hb hf' hh hτ hα hβ hγ
  have hu (i : Fin 6) (hi : 4 ≤ i.val) :=
    orbit_horizontal τ α β (collar χ) f₂ x (hhoriz i hi)
  have hp : ∀ Z, 0 ≤ pair (orbit τ α β γ (collar χ) f₂ x) Z Z := by
    intro Z
    rw [orbit_norm]
    positivity
  exact ⟨fun i j hi hj => hr.collar_bound (hu i hi) (hu j hj) hx hx' hχ₀ hχ₁
    (hχ.differentiableAt (by norm_num)) hw hw' hβ hp (hunit i hi) (hunit j hj)
    (hbound i hi) (hbound j hj) hee, hr.xx_zero (hu 5 (by decide)) hX⟩

end Twisted.RadialBlock
end

/-! ## Sec4Variation -/

/-! Weighted curvature bounds for arbitrary planes. No inverse of a weight
is taken. This includes the two cores and the limit of a flat cutoff. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas Filter Topology

abbrev Six := Fin 6

def form (H : Six → Six → ℝ) (ξ : Six → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * ξ i * ξ j

/-- Entry estimates are needed in the sum of the row and column weights.
A zero-weight row may have nonzero couplings to a positive-weight row. -/
theorem weighted_entry {C r : ℝ} {H : Six → Six → ℝ} {w ξ : Six → ℝ}
    (hc : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |ξ i| ≤ 1)
    (hm : ∀ i, w i * |ξ i| ≤ r)
    (he : ∀ i j, |H i j| ≤ C * (w i + w j)) (i j : Six) :
    |H i j * ξ i * ξ j| ≤ 2*C*r := by
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hu j) (mul_nonneg (hw i) (abs_nonneg (ξ i)))
  have h₂ := mul_le_mul_of_nonneg_left (hu i) (mul_nonneg (hw j) (abs_nonneg (ξ j)))
  calc
    _ ≤ C * (w i + w j) * |ξ i| * |ξ j| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he i j)
        (abs_nonneg _)) (abs_nonneg _)
    _ = C * (w i * |ξ i| * |ξ j| + w j * |ξ j| * |ξ i|) := by ring
    _ ≤ C * (r + r) := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [mul_one] at h₁ h₂
      exact add_le_add (h₁.trans (hm i)) (h₂.trans (hm j))
    _ = _ := by ring

theorem weighted_form {C r : ℝ} {H : Six → Six → ℝ} {w ξ : Six → ℝ}
    (hc : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |ξ i| ≤ 1)
    (hm : ∀ i, w i * |ξ i| ≤ r)
    (he : ∀ i j, |H i j| ≤ C * (w i + w j)) :
    |form H ξ| ≤ 72*C*r := by
  unfold form
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Six, ∑ _j : Six, 2*C*r := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => weighted_entry hc hw hu hm he i j)
    _ = _ := by simp [Six]; ring

theorem weighted_square {C c K : ℝ} {H : Six → Six → ℝ} {w ξ : Six → ℝ}
    (hc : 0 ≤ C) (hl : 0 < c) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, |ξ i| ≤ 1)
    (hK : c * (∑ i, (w i * ξ i)^2) ≤ K)
    (he : ∀ i j, |H i j| ≤ C * (w i + w j)) :
    0 ≤ K ∧ form H ξ ^ 2 ≤ ((72*C)^2 / c) * K := by
  let r := Real.sqrt (K / c)
  have hb := (le_div_iff₀ hl).mpr ((mul_comm _ _).trans_le hK)
  have ht : 0 ≤ K := le_trans (by positivity) hK
  have hm (i : Six) : w i * |ξ i| ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs, ← mul_pow]
    exact le_trans (Finset.single_le_sum (f := fun j => (w j * ξ j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hb
  refine ⟨ht,?_⟩
  calc
    _ ≤ (72*C*r)^2 := by
      rw [← sq_abs (form H ξ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (weighted_form hc hw hu hm he) _
    _ = _ := by
      rw [mul_pow, show r^2 = K/c from Real.sq_sqrt (div_nonneg ht hl.le)]
      ring

/-- Collar weights, in the order of the five transverse directions
in Section 3 followed by the distinguished flat direction. -/
def collar (x W : ℝ) : Six → ℝ := ![1,1,x,x,x*Real.sqrt W,0]

theorem collar_energy (x W : ℝ) (hW : 0 ≤ W) (ξ : Six → ℝ) :
    (∑ i, (collar x W i * ξ i)^2) =
      ξ 0 ^ 2 + ξ 1 ^ 2 + x^2 * (ξ 2 ^ 2 + ξ 3 ^ 2) + x^2 * W * ξ 4 ^ 2 := by
  simp [Six, Fin.sum_univ_succ, collar, mul_pow, Real.sq_sqrt hW]
  ring

theorem collar_nonneg {x : ℝ} (hx : 0 ≤ x) (W : ℝ) (i : Six) : 0 ≤ collar x W i := by
  fin_cases i <;> simp [collar, hx, mul_nonneg hx (Real.sqrt_nonneg W)]

variable {g inv h : Tensor}

def J₁ (h : Tensor) (c : Chart) (x : Triple) : ℝ :=
  eval h c x.1 x.2.1 x.2.1 + eval h c x.1 x.2.2 x.2.2

def N (g h : Tensor) (f : Frame) (s : ℝ) : ℝ :=
  numerator (family g h 0 s) (inverseField (family g h 0 s)) f

theorem gram_first {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) :
    HasDerivAt (fun s => gram (family g h 0 s) (unitFrame g c x hx)) (J₁ h c x) 0 := by
  have de (u v : X) :
      HasDerivAt (fun s => eval (family g h 0 s) c x.1 u v) (eval h c x.1 u v) 0 := by
    simp only [eval_family]
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (eval h c x.1 u v)).const_add
      (eval g c x.1 u v)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const
        (eval 0 c x.1 u v)) using 1
    simp
  have hd := ((de x.2.1 x.2.1).mul (de x.2.2 x.2.2)).sub ((de x.2.1 x.2.2).pow 2)
  simpa only [gram, unitFrame, J₁, family_at_zero, hx.2.1, hx.2.2.1, hx.2.2.2,
    Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one, mul_zero, zero_mul, one_mul,
    mul_one, sub_zero] using hd

theorem first_identity (hg : IsMetric g inv) (hh : Variation h)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) :
    deriv (N g h (unitFrame g c x hx)) 0 =
      deriv (frameSection g h 0 c x) 0 + frameSection g h 0 c x 0 * J₁ h c x := by
  let f := unitFrame g c x hx
  let J := fun s => gram (family g h 0 s) f
  let K := frameSection g h 0 c x
  have hJ : HasDerivAt J (J₁ h c x) 0 := gram_first hx
  have h0 : J 0 = 1 := by simp only [J, f, family_at_zero, gram_unitFrame]
  have he : N g h f =ᶠ[𝓝 0] fun s => K s * J s := by
    filter_upwards [hJ.continuousAt.eventually_ne (h0.trans_ne one_ne_zero)] with s hs
    change N g h f s = N g h f s / J s * J s
    rw [div_mul_cancel₀ _ hs]
  have hm : IsMetric (family g h 0 0) inv := by rw [family_at_zero]; exact hg
  have hK : ContDiffAt ℝ 1 K 0 :=
    sectionalAt_contDiffAt hg.variation hh zero_variation contDiffAt_id
      contDiffAt_const contDiffAt_const contDiffAt_const c hm (unitFrames_independent hx)
  have hd := (hK.differentiableAt le_rfl).hasDerivAt.fun_mul hJ
  rw [he.deriv_eq, hd.deriv, h0, mul_one]

/-- Bound on the contribution of the moving squared area. Its compactness
uses only the background metric and the first variation. -/
theorem area_bound (hg : IsMetric g inv) (hh : Variation h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c x, x ∈ unitFrames g c →
      frameSection g h 0 c x 0 * J₁ h c x ^ 2 ≤ D := by
  have hj (c : Chart) : Continuous (J₁ h c) :=
    ((hh.continuous_eval c).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      ((hh.continuous_eval c).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have he (c : Chart) : ∃ D : ℝ, ∀ x ∈ unitFrames g c,
      ‖frameSection g h 0 c x 0 * J₁ h c x ^ 2‖ ≤ D :=
    (hg.compact_unitFrames c).exists_bound_of_continuousOn
      (f := fun x => frameSection g h 0 c x 0 * J₁ h c x ^ 2)
      (fun x hx => ((frameSection_jet_zero hg hh zero_variation c
        (q := x) (unitFrames_independent hx)).1.mul
        ((hj c).continuousAt.pow 2)).continuousWithinAt)
  choose m hm using he
  obtain ⟨D,hD⟩ := (Set.finite_range m).bddAbove
  refine ⟨max 0 D, le_max_left _ _, fun c x hx => ?_⟩
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ((hm c x hx).trans (hD (Set.mem_range_self c))).trans (le_max_right _ _))

/-- A local orthonormal basis can depend on the frame being tested.
The curvature controls the weighted components and the entries of
the covariant numerator derivative have the row and column bounds. -/
def ComponentBounds (g h : Tensor) (κ C : ℝ) : Prop :=
  ∀ c x (hx : x ∈ unitFrames g c), ∃ (w ξ : Six → ℝ) (H : Six → Six → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, |ξ i| ≤ 1) ∧
    κ * (∑ i, (w i * ξ i)^2) ≤ frameSection g h 0 c x 0 ∧
    (∀ i j, |H i j| ≤ C * (w i + w j)) ∧
    deriv (N g h (unitFrame g c x hx)) 0 = form H ξ

theorem quotient_estimate {D E K dK J : ℝ} (hk : 0 ≤ K)
    (ha : K * J^2 ≤ D) (hn : (dK + K*J)^2 ≤ E*K) :
    dK^2 ≤ 2*(E+D)*K := by
  have hb := mul_le_mul_of_nonneg_left ha hk
  linarith only [hb, hn, sq_nonneg (dK + 2*K*J)]

/-- Section 4, (V), on every actual chart frame. -/
theorem variation_of_components {κ C : ℝ} (hg : IsMetric g inv) (hh : Variation h)
    (hl : 0 < κ) (hc : 0 ≤ C) (hb : ComponentBounds g h κ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ c x, x ∈ unitFrames g c →
      (deriv (frameSection g h 0 c x) 0)^2 ≤ 4*L*frameSection g h 0 c x 0 := by
  obtain ⟨D,hD,hbD⟩ := area_bound hg hh
  let E := (72*C)^2 / κ
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨(E+D)/2+1, by positivity, fun c x hx => ?_⟩
  obtain ⟨w,ξ,H,hw,hu,hK,he,hn⟩ := hb c x hx
  obtain ⟨hk,h₂⟩ := weighted_square hc hl hw hu hK he
  rw [← hn, first_identity hg hh] at h₂
  exact (quotient_estimate hk (hbD c x hx) h₂).trans
    (mul_le_mul_of_nonneg_right (by unfold E; linarith) hk)

end Twisted.Weighted
end

/-! ## Sec4Frames -/

/-! Section 4 from coframe computations. The coframe and the numerator
matrix are chosen once at the point for all orthonormal pairs. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas PureTrace ScaledBlocks Filter Topology

def wedge (u v : V) : Six → ℝ :=
  ![normalMinor u v,baseMinor u v,u 3*v 1-u 1*v 3,u 1*v 2-u 2*v 1,
    u 0*v 2-u 2*v 0,u 0*v 3-u 3*v 0]

def transverse (ξ : Six → ℝ) : Vec := ![ξ 0,ξ 1,ξ 2,ξ 3,ξ 4]

theorem minors_energy (u v : V) :
    ∑ i, (wedge u v i)^2 = normSq u * normSq v - (dot u v)^2 := by
  simp [Six,Fin.sum_univ_succ,wedge,normalMinor,baseMinor,normSq,dot]
  ring

theorem unit_wedge {u v : V} (hu : normSq u = 1) (hv : normSq v = 1) (hd : dot u v = 0)
    (i : Six) : |wedge u v i| ≤ 1 := by
  have hs := Finset.single_le_sum (f := fun j => (wedge u v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [minors_energy, hu, hv, hd] at hs
  nlinarith only [hs, sq_abs (wedge u v i)]

theorem mass_eq {x w : ℝ} (hw : 0 ≤ w) (ξ : Six → ℝ) :
    mass x w (transverse ξ) = ∑ i, (collar x w i * ξ i)^2 := by
  rw [collar_energy x w hw]
  rfl

structure Rows (C x w : ℝ) (H : Six → Six → ℝ) : Prop where
  all : ∀ i j, |H i j| ≤ C
  mixed : ∀ i j, 2 ≤ i.val → 2 ≤ j.val → |H i j| ≤ C*x
  radial : ∀ i j, 4 ≤ i.val → 4 ≤ j.val → |H i j| ≤ C*x^3*w
  flat : H 5 5 = 0

theorem radial_weight {x w : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 2) :
    x^3*w ≤ 2*(x*Real.sqrt w) := by
  have hs : Real.sqrt w ≤ 2 := by
    nlinarith only [hb,Real.sq_sqrt hw]
  have hs' : w ≤ 2*Real.sqrt w := by
    nlinarith only [Real.sq_sqrt hw,
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg w)]
  have hq : x^2 ≤ 1 := by nlinarith
  have hq' := mul_le_of_le_one_left hw hq
  exact le_trans (by ring_nf; exact le_rfl : x^3*w ≤ x*(x^2*w))
    ((mul_le_mul_of_nonneg_left (hq'.trans hs') hx).trans_eq (by ring))

theorem Rows.bound {C x w : ℝ} {H : Six → Six → ℝ} (h : Rows C x w H)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 2)
    (i j : Six) : |H i j| ≤ 2*C * (collar x w i + collar x w j) := by
  have hi := collar_nonneg hx w i
  have hj := collar_nonneg hx w j
  have hm (k : Six) (hk : k.val < 2) : collar x w k = 1 := by
    fin_cases k <;> first | rfl | norm_num at hk
  have ha (k : Six) (hk : 2 ≤ k.val) (hk' : k.val < 4) : collar x w k = x := by
    fin_cases k <;> first | rfl | exact absurd hk (by decide) | exact absurd hk' (by decide)
  have hr (k : Six) (hk : 4 ≤ k.val) : k = 4 ∨ k = 5 := by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hk
  have reduce (z : ℝ) (he : |H i j| ≤ C*z)
      (hz : z ≤ 2*(collar x w i + collar x w j)) :
      |H i j| ≤ 2*C * (collar x w i + collar x w j) :=
    he.trans ((mul_le_mul_of_nonneg_left hz hc).trans_eq (by ring))
  rcases lt_or_ge i.val 2 with la | la
  · exact reduce 1 (by simpa using h.all i j) (by rw [hm i la]; linarith)
  rcases lt_or_ge j.val 2 with lb | lb
  · exact reduce 1 (by simpa using h.all i j) (by rw [hm j lb]; linarith)
  rcases lt_or_ge i.val 4 with lc | lc
  · exact reduce x (h.mixed i j la lb) (by rw [ha i la lc]; linarith)
  rcases lt_or_ge j.val 4 with ld | ld
  · exact reduce x (h.mixed i j la lb) (by rw [ha j lb ld]; linarith)
  have hf : collar x w 4 = x*Real.sqrt w := rfl
  have he := h.radial i j lc ld
  rw [mul_assoc] at he
  have hq := radial_weight hx hu hw hb
  rcases hr i lc with rfl | rfl
  · exact reduce _ he (by rw [hf]; linarith)
  rcases hr j ld with rfl | rfl
  · exact reduce _ he (by rw [hf]; linarith)
  · rw [h.flat,abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg hi hj)

/-- A block model represents the background curvature on simple
bivectors. Interior calculations use x = w = 1, cores use x = 0.
The collar case uses the normalized error matrix of Section 3. -/
inductive Model (κ x w : ℝ) (B : Vec → ℝ) : Prop
  | center (hx : x = 0) (h : ∀ ξ, κ * ((ξ 0)^2 + (ξ 1)^2) ≤ B ξ)
  | interior (hx : x = 1) (hw : w = 1)
      (h : ∀ ξ, κ * mass 1 1 ξ ≤ B ξ)
  | endRegion {χ d e δ : ℝ} {β : Blocks} {E : Matrix (Fin 5) (Fin 5) ℝ}
      (hx : 0 < x) (hw : w = W χ d e) (h : Expansion χ d e δ x β)
      (hδ : δ ≤ 1 / 256) (hE : ∀ i j, |E i j| ≤ 1 / 2560)
      (eqn : ∀ ξ, B ξ = β.value ξ + perturbation E (scale x w ξ))

theorem Model.lower {κ x w : ℝ} {B : Vec → ℝ} (h : Model κ x w B)
    (hw : 0 ≤ w) (ξ : Six → ℝ) :
    min κ (1/512) * (∑ i, (collar x w i * ξ i)^2) ≤ B (transverse ξ) := by
  have ht : 0 ≤ ∑ i, (collar x w i * ξ i)^2 := by positivity
  rw [← mass_eq hw ξ] at ht ⊢
  cases h with
  | center hx h =>
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans ?_
    simpa [mass,hx] using h (transverse ξ)
  | interior hx hw' h =>
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans ?_
    rw [hx,hw']
    exact h _
  | @endRegion χ d e δ β E hx hw' h hδ hE eqn =>
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ht).trans ?_
    rw [eqn,hw']
    exact h.stable_entries hx hδ E hE _

/-- The coframe is linear on the chart tangent space. One coframe
identifies the metric, the normal form at a core, the curvature, and
the covariant derivative in all two-plane directions at the point. -/
structure Coframe (g h : Tensor) (κ C : ℝ) (c : Chart) (p : X) where
  basis : X →ₗ[ℝ] V
  metric : ∀ u v : X, dot (basis u) (basis v) = eval g c p u v
  normal : Atlas.w p = 0 → ∀ u : X,
    normalForm c p u u = (basis u 0)^2 + (basis u 1)^2
  x : ℝ
  W₀ : ℝ
  radius : 0 ≤ x ∧ x ≤ 1
  weight : 0 ≤ W₀ ∧ W₀ ≤ 2
  B : Vec → ℝ
  H : Six → Six → ℝ
  blocks : Model κ x W₀ B
  rows : Rows C x W₀ H
  curvature : ∀ u v : X, ∀ _ : (p,u,v) ∈ unitFrames g c,
    frameSection g h 0 c (p,u,v) 0 = B (transverse (wedge (basis u) (basis v)))
  derivative : ∀ u v : X, ∀ hx : (p,u,v) ∈ unitFrames g c,
    deriv (N g h (unitFrame g c (p,u,v) hx)) 0 = form H (wedge (basis u) (basis v))

variable {κ C : ℝ} {g h inv : Tensor} {c : Chart} {p u v : X}

theorem Coframe.unit (A : Coframe g h κ C c p) (hx : (p,u,v) ∈ unitFrames g c) :
    normSq (A.basis u) = 1 ∧ normSq (A.basis v) = 1 ∧ dot (A.basis u) (A.basis v) = 0 := by
  have he (r : V) : normSq r = dot r r := by unfold normSq dot; ring
  rw [he,he,A.metric,A.metric,A.metric]
  exact hx.2

theorem Coframe.core_trace (A : Coframe g h κ C c p) (hκ : 0 < κ)
    (hx : (p,u,v) ∈ unitFrames g c) (hp : Atlas.w p = 0)
    (hz : frameSection g h 0 c (p,u,v) 0 ≤ 0) : normalTrace c (p,u,v) = 1 := by
  obtain ⟨hu,hv,hd⟩ := A.unit hx
  let ξ := wedge (A.basis u) (A.basis v)
  have hl := A.blocks.lower A.weight.1 ξ
  rw [collar_energy _ _ A.weight.1] at hl
  rw [A.curvature u v hx] at hz
  have h₁ : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 +
      A.x^2 * (ξ 2 ^ 2 + ξ 3 ^ 2) + A.x^2 * A.W₀ * ξ 4 ^ 2 := by
    have hw := A.weight.1
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hk : 0 < min κ (1/512) := lt_min hκ (by norm_num)
  have ht := trace_of_nonpos hu hv hd hk
    ((mul_le_mul_of_nonneg_left h₁ hk.le).trans hl) hz
  change normalForm c p u u + normalForm c p v v = 1
  rw [A.normal hp, A.normal hp]
  unfold trace at ht
  linarith only [ht]

def Adapted (g h : Tensor) (κ C : ℝ) : Prop :=
  ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Nonempty (Coframe g h κ C c p)

theorem Adapted.components (ad : Adapted g h κ C) (hC : 0 ≤ C) :
    ComponentBounds g h (min κ (1/512)) (2*C) := by
  rintro c ⟨p,u,v⟩ hx
  obtain ⟨A⟩ := ad c p hx.1
  obtain ⟨hu,hv,hd⟩ := A.unit hx
  refine ⟨collar A.x A.W₀,wedge (A.basis u) (A.basis v),A.H,collar_nonneg A.radius.1 _,
    unit_wedge hu hv hd, ?_, A.rows.bound hC A.radius.1 A.radius.2 A.weight.1 A.weight.2,
    A.derivative u v hx⟩
  rw [A.curvature u v hx]
  exact A.blocks.lower A.weight.1 _

theorem Adapted.variation (ad : Adapted g h κ C) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hg : IsMetric g inv) (hh : Variation h) :
    ∃ L : ℝ, 0 < L ∧ ∀ c x, x ∈ unitFrames g c →
      (deriv (frameSection g h 0 c x) 0)^2 ≤ 4*L*frameSection g h 0 c x 0 :=
  variation_of_components hg hh (lt_min hκ (by norm_num)) (by positivity) (ad.components hC)

open Motion

/-- The graph calculation here is confined to closed interior bands.
The caller need not supply (V), a core trace condition or a value of L. -/
theorem Adapted.local_geometry {d : Data} {a : FieldOnCylinder}
    (ad : Adapted d.g d.h₁ κ C) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hg : IsMetric d.g inv) (hh : Variation d.h₁)
    (hl : ∀ t q, regular t → d.Q t q ≤ a t q)
    (hgraph : ∀ ε : ℝ, 0 < ε → ∃ M B : ℝ, 1 ≤ B ∧
      ∀ c x, x ∈ unitFrames d.g c → ε ≤ ‖Atlas.w x.1‖ →
        frameSection d.g d.h₁ 0 c x 0 ≤ 0 →
        ∀ ρ : ℝ, 0 < ρ → ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ unitFrames d.g c,
          ∃ (p : GraphPath d (unitFrame d.g c y hy)) (v : ℝ), p.r ≤ ρ ∧ Direction p a v M B) :
    ∃ L, LocalGeometry d a L := by
  obtain ⟨L,hL,hv⟩ := ad.variation hκ hC hg hh
  refine ⟨L,hL,hl,hv,?_,hgraph⟩
  rintro c ⟨p,u,v⟩ hx hp hz
  obtain ⟨A⟩ := ad c p hx.1
  exact A.core_trace hκ hx hp hz

end Twisted.Weighted
end

/-! ## Sec4Schur -/

/-! Schur reduction for the five transverse coordinates in Section 4.
The stationary equation uses only the four directions with v 3 = 0.
Semidefiniteness suffices for the estimates once a stationary vector exists. -/

noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open ScaledBlocks

variable {B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ} {l : Vec →ₗ[ℝ] ℝ} {a : Vec}

theorem schur_cauchy (hsym : ∀ u v, B u v = B v u)
    (hpos : ∀ v, 0 ≤ B v v) (a v : Vec) :
    (B a v)^2 ≤ B a a * B v v := by
  have h (t : ℝ) : 0 ≤ B a a * (t*t) + (2*B a v)*t + B v v := by
    have hh := hpos (t • a + v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hsym v a] at hh
    linarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem schur_residual (hstation : ∀ v : Vec, v 3 = 0 → B a v = l v) :
    ∃ μ : ℝ, ∀ v : Vec, l v - B a v = μ * v 3 := by
  let e : Vec := Pi.single 3 1
  have he : e 3 = 1 := by simp [e]
  refine ⟨l e - B a e, fun v => ?_⟩
  have h := hstation (v - v 3 • e) (by simp [he])
  simp only [map_sub, map_smul, smul_eq_mul] at h
  linarith only [h]

theorem schur_identity (hsym : ∀ u v, B u v = B v u)
    (hstation : ∀ v : Vec, v 3 = 0 → B a v = l v) (v : Vec) (hv : v 3 = 0) :
    B v v + 2*l v = B (v+a) (v+a) - B a a := by
  simp only [map_add, LinearMap.add_apply, hsym v a, hstation v hv]
  ring

theorem schur_minimum (hsym : ∀ u v, B u v = B v u) (hpos : ∀ v, 0 ≤ B v v)
    (ha : a 3 = 0) (hstation : ∀ v : Vec, v 3 = 0 → B a v = l v) :
    (∀ v : Vec, v 3 = 0 → -B a a ≤ B v v + 2*l v) ∧
    B (-a) (-a) + 2*l (-a) = -B a a := by
  constructor
  · intro v hv
    rw [schur_identity hsym hstation v hv]
    linarith only [hpos (v+a)]
  · rw [schur_identity hsym hstation (-a) (by simp [ha])]
    simp

def schurSpace : Submodule ℝ Vec :=
  LinearMap.ker (LinearMap.proj (3 : Fin 5) : Vec →ₗ[ℝ] ℝ)

/-- Restrict both slots before inverting the form. -/
def schurMap (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) :
    schurSpace →ₗ[ℝ] (schurSpace →ₗ[ℝ] ℝ) :=
  (B.domRestrict schurSpace).compl₂ schurSpace.subtype

theorem schur_bijective (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    Function.Bijective (schurMap B) := by
  have hi : Function.Injective (schurMap B) := by
    intro x y he
    have hz : schurMap B (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hv : B (x-y : schurSpace).val (x-y : schurSpace).val = 0 :=
      LinearMap.congr_fun hz (x-y)
    by_contra hn
    have hne : (x-y : schurSpace).val ≠ 0 :=
      fun h => hn (sub_eq_zero.mp (Subtype.ext h))
    exact (hpd _ hne).ne' hv
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap_self])).mp hi⟩

theorem schur_exists (l : Vec →ₗ[ℝ] ℝ) (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    ∃ a : Vec, a 3 = 0 ∧ ∀ v : Vec, v 3 = 0 → B a v = l v := by
  obtain ⟨x,hx⟩ := (schur_bijective hpd).2 (l.domRestrict schurSpace)
  exact ⟨x.val, x.property, fun v hv => LinearMap.congr_fun hx ⟨v,hv⟩⟩


set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

abbrev SchurDual := schurSpace →L[ℝ] ℝ
-- Cache the canonical instances to keep nested operator norms tractable.
local instance schurDualNorm : NormedAddCommGroup SchurDual := inferInstance
local instance schurDualSpace : NormedSpace ℝ SchurDual := inferInstance
local instance schurOpNorm : NormedAddCommGroup (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurOpSpace : NormedSpace ℝ (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurInvNorm : NormedAddCommGroup (SchurDual →L[ℝ] schurSpace) := inferInstance
local instance schurInvSpace : NormedSpace ℝ (SchurDual →L[ℝ] schurSpace) := inferInstance

def schurOperator (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) : schurSpace →L[ℝ] SchurDual :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := schurSpace) (F' := SchurDual)
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := schurSpace) (F' := ℝ)).toLinearMap.comp (schurMap B))

def schurRight (l : Vec →ₗ[ℝ] ℝ) : SchurDual :=
  LinearMap.toContinuousLinearMap (l.domRestrict schurSpace)

/-- An explicit vector, using inversion on the four-dimensional subspace.
The formula is total. Its stationary property is proved under definiteness. -/
def schurSolution (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) (l : Vec →ₗ[ℝ] ℝ) : Vec :=
  schurSpace.subtypeL ((schurOperator B).inverse (schurRight l))

private def schurEquiv (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    schurSpace ≃L[ℝ] SchurDual :=
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := schurSpace) (F := SchurDual)
  ((LinearEquiv.ofBijective (schurMap B) (schur_bijective hpd)).trans
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := schurSpace) (F' := ℝ)))

private theorem schurEquiv_coe (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    (schurEquiv hpd : schurSpace →L[ℝ] SchurDual) = schurOperator B := by
  ext x y
  rfl

theorem schurSolution_mem (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) (l : Vec →ₗ[ℝ] ℝ) :
    schurSolution B l 3 = 0 :=
  ((schurOperator B).inverse (schurRight l)).property

theorem schurSolution_stationary (l : Vec →ₗ[ℝ] ℝ)
    (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) (v : Vec) (hv : v 3 = 0) :
    B (schurSolution B l) v = l v := by
  have he : schurOperator B ((schurOperator B).inverse (schurRight l)) = schurRight l := by
    rw [← schurEquiv_coe hpd, ContinuousLinearMap.inverse_equiv]
    exact (schurEquiv hpd).apply_symm_apply _
  exact congrArg (fun f : SchurDual => f ⟨v,hv⟩) he

theorem schur_unique (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) (ha : a 3 = 0)
    (hstation : ∀ v : Vec, v 3 = 0 → B a v = l v) :
    a = schurSolution B l := by
  let x : schurSpace := ⟨a,ha⟩
  let y : schurSpace := ⟨schurSolution B l, schurSolution_mem B l⟩
  have he : schurMap B x = schurMap B y := by
    apply LinearMap.ext
    intro v
    exact (hstation v.val v.property).trans (schurSolution_stationary l hpd v.val v.property).symm
  exact congrArg Subtype.val ((schur_bijective hpd).1 he)

open scoped ContDiff

private theorem inverse_smooth {n : WithTop ℕ∞} (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    ContDiffAt ℝ n ContinuousLinearMap.inverse (schurOperator B) := by
  rw [← schurEquiv_coe hpd]
  exact contDiffAt_map_inverse (schurEquiv hpd)

/-- Continuity with respect to arbitrary parameters follows from continuity
of the entries on fixed vectors and pointwise positive definiteness. -/
theorem schurSolution_continuousOn {P : Type*} [TopologicalSpace P] {s : Set P}
    {B : P → Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ} {l : P → Vec →ₗ[ℝ] ℝ}
    (hB : ∀ u v, ContinuousOn (fun x => B x u v) s)
    (hl : ∀ v, ContinuousOn (fun x => l x v) s)
    (hpd : ∀ x ∈ s, ∀ v : Vec, v ≠ 0 → 0 < B x v v) :
    ContinuousOn (fun x => schurSolution (B x) (l x)) s := by
  have hA : ContinuousOn (fun x => schurOperator (B x)) s :=
    continuousOn_clm_apply.mpr (fun u => continuousOn_clm_apply.mpr (fun v => hB u.val v.val))
  have hR : ContinuousOn (fun x => schurRight (l x)) s :=
    continuousOn_clm_apply.mpr (fun v => hl v.val)
  have hI : ContinuousOn (fun x => (schurOperator (B x)).inverse) s := by
    intro x hx
    exact (inverse_smooth (n := 0) (hpd x hx)).continuousAt.comp_continuousWithinAt (f := fun y => schurOperator (B y)) (hA x hx)
  exact schurSpace.subtypeL.continuous.comp_continuousOn (hI.clm_apply hR)

/-- The same formula preserves arbitrary orders of differentiability. -/
theorem schurSolution_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} {n : WithTop ℕ∞}
    {B : P → Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ} {l : P → Vec →ₗ[ℝ] ℝ}
    (hB : ∀ u v, ContDiffOn ℝ n (fun x => B x u v) s)
    (hl : ∀ v, ContDiffOn ℝ n (fun x => l x v) s)
    (hpd : ∀ x ∈ s, ∀ v : Vec, v ≠ 0 → 0 < B x v v) :
    ContDiffOn ℝ n (fun x => schurSolution (B x) (l x)) s := by
  have hA : ContDiffOn ℝ n (fun x => schurOperator (B x)) s :=
    contDiffOn_clm_apply.mpr (fun u => contDiffOn_clm_apply.mpr (fun v => hB u.val v.val))
  have hR : ContDiffOn ℝ n (fun x => schurRight (l x)) s :=
    contDiffOn_clm_apply.mpr (fun v => hl v.val)
  have hI : ContDiffOn ℝ n (fun x => (schurOperator (B x)).inverse) s := by
    intro x hx
    exact (inverse_smooth (hpd x hx)).comp_contDiffWithinAt x (hA x hx)
  exact schurSpace.subtypeL.contDiff.comp_contDiffOn (hI.clm_apply hR)


/-- The nonnegative loss subtracted from the fixed-plane second coefficient. -/
def schurLoss (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) (l : Vec →ₗ[ℝ] ℝ) :=
  l (schurSolution B l)

theorem schurLoss_eq (l : Vec →ₗ[ℝ] ℝ) (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    schurLoss B l = B (schurSolution B l) (schurSolution B l) :=
  (schurSolution_stationary l hpd _ (schurSolution_mem B l)).symm

theorem schurLoss_nonneg (l : Vec →ₗ[ℝ] ℝ) (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    0 ≤ schurLoss B l := by
  rw [schurLoss_eq l hpd]
  by_cases h : schurSolution B l = 0
  · simp [h]
  · exact (hpd _ h).le

theorem schurLoss_continuousOn {P : Type*} [TopologicalSpace P] {s : Set P}
    {B : P → Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ} {l : P → Vec →ₗ[ℝ] ℝ}
    (hB : ∀ u v, ContinuousOn (fun x => B x u v) s)
    (hl : ∀ v, ContinuousOn (fun x => l x v) s)
    (hpd : ∀ x ∈ s, ∀ v : Vec, v ≠ 0 → 0 < B x v v) :
    ContinuousOn (fun x => schurLoss (B x) (l x)) s := by
  have hL : ContinuousOn (fun x => LinearMap.toContinuousLinearMap (l x)) s :=
    continuousOn_clm_apply.mpr hl
  exact hL.clm_apply (schurSolution_continuousOn hB hl hpd)

theorem schurLoss_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} {n : WithTop ℕ∞}
    {B : P → Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ} {l : P → Vec →ₗ[ℝ] ℝ}
    (hB : ∀ u v, ContDiffOn ℝ n (fun x => B x u v) s)
    (hl : ∀ v, ContDiffOn ℝ n (fun x => l x v) s)
    (hpd : ∀ x ∈ s, ∀ v : Vec, v ≠ 0 → 0 < B x v v) :
    ContDiffOn ℝ n (fun x => schurLoss (B x) (l x)) s := by
  have hL : ContDiffOn ℝ n (fun x => LinearMap.toContinuousLinearMap (l x)) s :=
    contDiffOn_clm_apply.mpr hl
  exact hL.clm_apply (schurSolution_contDiffOn hB hl hpd)


/-- A bound on the linear term controls the loss even when the restricted
inverses cease to be uniformly bounded near the cores. -/
theorem schurLoss_upper (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Vec, v 3 = 0 → (2*l v)^2 ≤ C * B v v) :
    schurLoss B l ≤ C / 4 := by
  have he := h (schurSolution B l) (schurSolution_mem B l)
  rw [← schurLoss_eq l hpd] at he
  change (2 * schurLoss B l)^2 ≤ C * schurLoss B l at he
  by_contra! hh
  have hs : 0 < schurLoss B l := by linarith
  have hd : 0 < 4 * schurLoss B l - C := by linarith
  linarith only [he, mul_pos hd hs]

end Twisted.Weighted

/-! ## Sec4Plucker -/

noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas PureTrace ScaledBlocks Filter Topology

def size (v : Vec) := ∑ i, (v i)^2

theorem plucker (u v : V) :
    let ξ := wedge u v
    ξ 0 * ξ 1 + ξ 4 * ξ 2 + ξ 5 * ξ 3 = 0 := by
  simp [wedge,normalMinor,baseMinor]
  ring

theorem plucker_bound (u v : V) :
    let ξ := wedge u v
    2 * |ξ 5 * ξ 3| ≤ size (transverse ξ) := by
  let ξ := wedge u v
  have he : ξ 0 * ξ 1 + ξ 4 * ξ 2 + ξ 5 * ξ 3 = 0 := plucker u v
  have hv : size (transverse ξ) =
      (ξ 0)^2 + ((ξ 1)^2 + ((ξ 2)^2 + ((ξ 3)^2 + (ξ 4)^2))) := by
    simp [size,transverse,Fin.sum_univ_succ]
  change 2 * |ξ 5 * ξ 3| ≤ size (transverse ξ)
  rw [hv]
  rcases le_total 0 (ξ 5 * ξ 3) with h|h
  · rw [abs_of_nonneg h]
    linarith only [he, sq_nonneg (ξ 0 + ξ 1),sq_nonneg (ξ 4 + ξ 2),sq_nonneg (ξ 3)]
  · rw [abs_of_nonpos h]
    linarith only [he, sq_nonneg (ξ 0 - ξ 1),sq_nonneg (ξ 4 - ξ 2),sq_nonneg (ξ 3)]

theorem plucker_row (u v : V) {r M : ℝ} (hr : |r| ≤ M) :
    let ξ := wedge u v
    |2*ξ 5*(r*ξ 3)| ≤ M * size (transverse ξ) := by
  let ξ := wedge u v
  change |2*ξ 5*(r*ξ 3)| ≤ M * size (transverse ξ)
  rw [show 2*ξ 5*(r*ξ 3) = r * (2 * (ξ 5 * ξ 3)) from by ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul hr (plucker_bound u v) (by positivity) ((abs_nonneg _).trans hr)

def loss (gap D K : ℝ) := (Real.sqrt gap + D / 2 * Real.sqrt K)^2

theorem loss_zero {gap : ℝ} (h : 0 ≤ gap) (D : ℝ) : loss gap D 0 = gap := by
  simp [loss,Real.sq_sqrt h]

theorem discriminant {gap D K dK : ℝ} (hk : 0 ≤ K)
    (h : |dK| ≤ 2*Real.sqrt gap * Real.sqrt K + D*K) :
    dK^2 ≤ 4 * loss gap D K * K := by
  have he : 2*Real.sqrt gap * Real.sqrt K + D*K =
      2*(Real.sqrt gap + D/2*Real.sqrt K)*Real.sqrt K := by
    linear_combination -D * Real.sq_sqrt hk
  rw [he] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hk, mul_pow] at hh
  simpa only [loss, show (2:ℝ)^2 = 4 by norm_num] using hh

theorem sqrt_prod_bound {K gap t : ℝ} (hg : 0 ≤ gap)
    (ht : t^2 ≤ gap * K) : |t| ≤ Real.sqrt gap * Real.sqrt K := by
  rw [← Real.sqrt_mul hg]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact ht)

theorem error_to_loss {K gap C R q D n b z J : ℝ}
    (hk : 0 ≤ K) (hg : 0 ≤ gap) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hs : z ≤ D*K) (hj : |J| ≤ C)
    (hb : |b| ≤ 1) (hq : q^2 ≤ gap*K)
    (he : |n-2*b*q| ≤ (5*C+R)*z) :
    (n-K*J)^2 ≤ 4 * loss gap ((5*C+R)*D+C) K * K := by
  apply discriminant hk
  have hu := mul_le_mul_of_nonneg_right hb (abs_nonneg q)
  have ha : |2*b*q| ≤ 2*Real.sqrt gap * Real.sqrt K := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hu, sqrt_prod_bound hg hq]
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₂ : |K*J| ≤ K*C := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hj hk
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp ha).1,(abs_le.mp ha).2]

end Twisted.Weighted
end

/-! ## Sec4Split -/

/-!
# Separating the mixed row of the six-dimensional curvature form

The sixth coordinate is the flat direction. Symmetrizing its row and
column makes the decomposition valid even for a nonsymmetric array.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open ScaledBlocks

def mixedRow (H : Six → Six → ℝ) : Vec →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin 5, (H 5 i.castSucc + H i.castSucc 5) / 2 * v i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem mixedRow_apply (H : Six → Six → ℝ) (v : Vec) :
    mixedRow H v = ∑ i : Fin 5, (H 5 i.castSucc + H i.castSucc 5) / 2 * v i := rfl

theorem mixedRow_basis (H : Six → Six → ℝ) (i : Fin 5) :
    mixedRow H (Pi.single i 1) = (H 5 i.castSucc + H i.castSucc 5) / 2 := by
  simp [mixedRow_apply, Pi.single_apply, mul_ite]

theorem mixedRow_basis_bound {C : ℝ} {H : Six → Six → ℝ}
    (hc : 0 ≤ C) (hh : ∀ i j, |H i j| ≤ C) (i : Fin 5) :
    |mixedRow H (Pi.single i 1)| ≤ C := by
  rw [mixedRow_basis, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ht := (abs_add_le _ _).trans (add_le_add (hh 5 i.castSucc) (hh i.castSucc 5))
  rw [← abs_of_nonneg hc]
  exact (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [add_self_div_two]; exact le_abs_self C)

private theorem six_sum (f : Six → ℝ) :
    ∑ i, f i = (∑ i : Fin 5, f i.castSucc) + f 5 :=
  Fin.sum_univ_castSucc f

theorem transverse_apply (ξ : Six → ℝ) (i : Fin 5) : transverse ξ i = ξ i.castSucc := by
  fin_cases i <;> rfl

theorem split_identity (H : Six → Six → ℝ) (ξ : Six → ℝ) :
    Twisted.Weighted.form H ξ =
      (∑ i : Fin 5, ∑ j : Fin 5, H i.castSucc j.castSucc * transverse ξ i * transverse ξ j) +
      2 * ξ 5 * mixedRow H (transverse ξ) + H 5 5 * ξ 5 ^ 2 := by
  have hm : 2 * ξ 5 * mixedRow H (transverse ξ) =
      (∑ i : Fin 5, H i.castSucc 5 * ξ i.castSucc * ξ 5) +
      ∑ i : Fin 5, H 5 i.castSucc * ξ 5 * ξ i.castSucc := by
    rw [mixedRow_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transverse_apply]
    ring
  rw [hm]
  simp only [Twisted.Weighted.form, six_sum, Finset.sum_add_distrib, transverse_apply]
  ring

private theorem transverse_bound {C : ℝ} {H : Six → Six → ℝ}
    (hc : 0 ≤ C) (hh : ∀ i j, |H i j| ≤ C) (v : Vec) :
    |∑ i : Fin 5, ∑ j : Fin 5, H i.castSucc j.castSucc * v i * v j| ≤
      5 * C * ∑ i, (v i)^2 := by
  calc
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, C * ((v i)^2 + (v j)^2) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, mul_assoc]
      have h₁ : |v i| * |v j| ≤ ((v i)^2 + (v j)^2)/2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      rw [mul_div_assoc]
      exact mul_le_mul (hh i.castSucc j.castSucc) h₁
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc
    _ = _ := by
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

theorem split_bound {C : ℝ} {H : Six → Six → ℝ}
    (hc : 0 ≤ C) (hh : ∀ i j, |H i j| ≤ C) (hf : H 5 5 = 0) (ξ : Six → ℝ) :
    |Twisted.Weighted.form H ξ - 2 * ξ 5 * mixedRow H (transverse ξ)| ≤
      5 * C * ∑ i, (transverse ξ i)^2 := by
  rw [split_identity, hf, zero_mul, add_zero, add_sub_cancel_right]
  exact transverse_bound hc hh (transverse ξ)

end Twisted.Weighted
end

/-! ## Sec4Sharp -/

/-!
# A sufficient second-order condition on fixed orthonormal frames

If the quadratic Taylor polynomial has a common positive margin after
subtracting m s² near every initial zero, compactness makes the estimate
uniform. Only derivatives in the metric parameter enter the condition.
The test must hold in a relative neighborhood of each nonpositive frame.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Sharp
open Filter Topology Motion

def Good (d : Data) (k : Atlas.Tensor) (m : ℝ) (c : Atlas.Chart) (x : Atlas.Triple) : Prop :=
  let F := Atlas.frameSection d.g d.h₁ k c x
  0 ≤ F 0 ∧ (deriv F 0)^2 ≤ 4 * (deriv (deriv F) 0 / 2 - m) * F 0 ∧
    m ≤ deriv (deriv F) 0 / 2

/-- The discriminant test includes equality in the quadratic coefficient. -/
theorem quadratic_lower {a b q m : ℝ} (ha : 0 ≤ a) (hb : b^2 ≤ 4 * (q-m) * a)
    (hq : m ≤ q) (s : ℝ) : m * s^2 ≤ a + s*b + s^2*q := by
  rcases hq.eq_or_lt with he|hp
  · rw [← he,sub_self,mul_zero,zero_mul] at hb
    have hz : b = 0 := by nlinarith only [hb]
    rw [hz,he]
    linarith only [ha]
  · refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (q-m) from mul_pos (by norm_num)
      (sub_pos.mpr hp))
    linarith only [hb,sq_nonneg (b + 2*(q-m)*s)]

variable {d : Data} {k inv : Atlas.Tensor} {m : ℝ}

/-- Uniform third derivative control along the fixed-frame family only
costs half the prescribed margin for small positive parameters. -/
theorem Good.lower {c : Atlas.Chart} {x : Atlas.Triple} (h : Good d k m c x)
    {P : Type*} [TopologicalSpace P] {R C s : ℝ} {A : CompactLines P R}
    (hA : A.Bounds C) (hu : A.Represents (Atlas.frameSection d.g d.h₁ k c x))
    (hC : 0 < C) (hs : 0 < s) (hr : s < R) (hsmall : C * s ≤ m / 2) :
    m / 2 * s ^ 2 ≤ Atlas.frameSection d.g d.h₁ k c x s := by
  let F := Atlas.frameSection d.g d.h₁ k c x
  have sub : Set.Icc 0 s ⊆ Set.Icc 0 R := fun _ ht => ⟨ht.1,ht.2.trans hr.le⟩
  have ht := scaledThirdOrder (F := F) (a := F 0) (b := s * deriv F 0)
    (c := s^2 * (deriv (deriv F) 0 / 2)) hs.le rfl (mul_comm _ _) (by ring)
    (fun t h => (hA hu t (sub h)).1) (fun t h => (hA hu t (sub h)).2.2)
  have he := (abs_le.mp (ht.error (by positivity))).1
  simp only [one_pow,one_mul] at he
  have hl := quadratic_lower h.1 h.2.1 h.2.2 s
  change m / 2 * s^2 ≤ F s
  change m * s^2 ≤ F 0 + s * deriv F 0 + s^2 * (deriv (deriv F) 0 / 2) at hl
  linarith only [he,hl,mul_le_mul_of_nonneg_right hsmall (sq_nonneg s)]

/-- A single positive level separates every frame outside the chosen
neighborhoods from initial curvature zero. -/
private theorem margin {R : ℝ} (A : CompactLines (Atlas.Chart × Atlas.Triple) R)
    (hd : A.domain = Atlas.frameDomain d.g)
    (he : ∀ c x (hx : x ∈ Atlas.unitFrames d.g c),
      A.line (c,x) = Atlas.sectionalFamily d.g d.h₁ k (Atlas.unitFrame d.g c x hx))
    (h₀ : ContinuousOn (fun y => A.line y 0) A.domain)
    (good : ∀ c x, x ∈ Atlas.unitFrames d.g c →
      Atlas.frameSection d.g d.h₁ k c x 0 ≤ 0 →
      ∀ᶠ y in 𝓝 x, y ∈ Atlas.unitFrames d.g c → Good d k m c y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c x, x ∈ Atlas.unitFrames d.g c →
      δ ≤ Atlas.frameSection d.g d.h₁ k c x 0 ∨ Good d k m c x := by
  let I := {z // z ∈ Atlas.frameDomain d.g}
  let test (i : I) := Good d k m i.val.1 i.val.2
  have htag (i : I) : i.val ∈ A.domain := hd.symm ▸ i.property
  have hn : ∀ p ∈ A.domain, A.line p 0 ≤ 0 →
      ∀ᶠ y in 𝓝 p, ∀ i : I, i.val = y → test i := by
    rintro ⟨c,x⟩ hx hz
    rw [hd] at hx
    rw [he c x hx] at hz
    have hy := good c x hx hz
    have hop : ∀ᶠ z : Atlas.Chart × Atlas.Triple in 𝓝 (c,x), z.1 = c :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {c}).mem_nhds (Set.mem_singleton _))
    filter_upwards [hop, (continuous_snd.continuousAt (x := (c,x))).eventually hy]
      with y hy₁ hy₂
    rintro ⟨⟨c',x'⟩,hx'⟩ rfl
    change c' = c at hy₁
    subst c'
    exact hy₂ hx'
  obtain ⟨δ,hδ,hu⟩ := compactMargin A.compact h₀ (fun i : I => i.val) htag test hn
  refine ⟨δ,hδ,?_⟩
  intro c x hx
  rcases hu ⟨(c,x),hx⟩ with hfar | hgood
  · change δ ≤ A.line (c,x) 0 at hfar
    rw [he c x hx] at hfar
    exact Or.inl hfar
  · exact Or.inr hgood

/-- This statement uses fixed coordinate lines over unit frames of
the initial metric. The representative of a frame at time s may depend on s. -/
theorem estimate (hg : Atlas.IsMetric d.g inv) (hh : Atlas.Variation d.h₁)
    (hk : Atlas.Variation k) (hm : 0 < m)
    (good : ∀ c x, x ∈ Atlas.unitFrames d.g c →
      Atlas.frameSection d.g d.h₁ k c x 0 ≤ 0 →
      ∀ᶠ y in 𝓝 x, y ∈ Atlas.unitFrames d.g c → Good d k m c y) :
    QuadraticEstimate d.g d.h₁ k := by
  obtain ⟨R,hR,A,hd,he,h₀,_⟩ := hg.fixedFrames hh hk
  obtain ⟨C,hC,hA⟩ := A.uniform
  obtain ⟨δ,hδ,hcov⟩ := margin A hd he h₀ good
  obtain ⟨r,hr,hmetric⟩ := hg.open_family hh hk
  let b := min 1 (m/2)
  have hb : 0 < b := lt_min zero_lt_one (half_pos hm)
  let ρ := min r (min R (min 1 (min (δ/(C+1)) ((m/2)/C))))
  have hden : 0 < C + 1 := by positivity
  have hρ : 0 < ρ := lt_min hr (lt_min hR (lt_min zero_lt_one
    (lt_min (div_pos hδ hden) (div_pos (half_pos hm) hC))))
  refine ⟨b,ρ,hb,hρ,?_⟩
  intro s hs hsρ
  obtain ⟨hsr,hrest⟩ := lt_min_iff.mp hsρ
  obtain ⟨hsR,hrest'⟩ := lt_min_iff.mp hrest
  obtain ⟨hs₁,hrest''⟩ := lt_min_iff.mp hrest'
  obtain ⟨hsδ,hsm⟩ := lt_min_iff.mp hrest''
  have hfar : s * (C+1) ≤ δ := ((lt_div_iff₀ hden).mp hsδ).le
  have hnear : C * s ≤ m/2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp hsm).le
  have hg' := hmetric s (by rw [abs_of_pos hs]; exact hsr)
  have hall (f : Atlas.Frame) : b * s^2 ≤ familySectional d k s f := by
    obtain ⟨c,x,hx,_,hrep⟩ := chartCovariance.unitRepresentative hg hh hk hg' f
    rw [← hrep]
    have hu : A.Represents (Atlas.frameSection d.g d.h₁ k c x) := by
      refine CompactLines.represents_of_eq (p := (c,x)) ?_ (he c x hx).symm
      rw [hd]
      exact hx
    change b * s^2 ≤ Atlas.frameSection d.g d.h₁ k c x s
    rcases hcov c x hx with hlarge | hsmall
    · have hl := (hA.far hu le_rfl hlarge).estimate hC.le hs hsR hs₁.le hfar
      have hle := mul_le_mul_of_nonneg_right (show b ≤ 1 from min_le_left _ _) (sq_nonneg s)
      exact le_trans (by simpa only [one_mul] using hle) hl
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s))
        (hsmall.lower hA hu hC hs hsR hnear)
  refine ⟨Atlas.inverseField (Atlas.family d.g d.h₁ k s), ⟨hg',?_⟩,hall⟩
  intro f
  exact ⟨hg'.gram_pos f, lt_of_lt_of_le (mul_pos hb (pow_pos hs 2)) (hall f)⟩

end Twisted.Sharp
end

/-! ## Sec4Regular -/

/-! The derivative of the sectional curvature on a fixed unit frame is
controlled near a regular flat by the minimum on its four tangent tilts.
The proof retains the fifth transverse coordinate via the Plücker identity. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas Filter Topology PureTrace ScaledBlocks Motion

abbrev Quadratic := Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ

structure TiltForm (B : Quadratic) (H : Six → Six → ℝ) (gap C D : ℝ) : Prop where
  symm : ∀ u v, B u v = B v u
  pos : ∀ v, v ≠ 0 → 0 < B v v
  coercive : ∀ v, size v ≤ D * B v v
  upper : B (Pi.single 3 1) (Pi.single 3 1) ≤ C
  flat : H 5 5 = 0
  entries : ∀ i j, |H i j| ≤ C
  minimum : ∀ v, v 3 = 0 → -gap ≤ B v v + 2 * mixedRow H v
  bounded : gap ≤ C

variable {B : Quadratic} {H : Six → Six → ℝ} {gap C D : ℝ}

theorem TiltForm.nonneg (h : TiltForm B H gap C D) (v : Vec) : 0 ≤ B v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (h.pos _ hv).le

theorem TiltForm.stationary (h : TiltForm B H gap C D) :
    ∃ (a : Vec) (r : ℝ), 0 ≤ B a a ∧ B a a ≤ gap ∧ |r| ≤ 2*C ∧
      ∀ v, mixedRow H v - B a v = r * v 3 := by
  obtain ⟨a,ha,hs⟩ := schur_exists (mixedRow H) h.pos
  have ht := (schur_minimum h.symm h.nonneg ha hs).2
  have hl : B a a ≤ gap := by
    linarith only [ht,h.minimum (-a) (by simp [ha])]
  obtain ⟨r,hr⟩ := schur_residual hs
  refine ⟨a,r,h.nonneg _,hl,?_,hr⟩
  let e : Vec := Pi.single 3 1
  have he : e 3 = 1 := by simp [e]
  have hc := (h.nonneg a).trans (hl.trans h.bounded)
  have hh := mixedRow_basis_bound hc h.entries 3
  have h₁ : (B a e)^2 ≤ C*C :=
    (schur_cauchy h.symm h.nonneg a e).trans
      (mul_le_mul (hl.trans h.bounded) h.upper (h.nonneg e) hc)
  have h₂ : |B a e| ≤ C := by nlinarith only [h₁, sq_abs (B a e), hc]
  have h₃ := hr e
  rw [he,mul_one] at h₃
  rw [← h₃]
  exact (abs_sub _ _).trans ((add_le_add hh h₂).trans_eq (by ring))

theorem TiltForm.estimate (h : TiltForm B H gap C D) (u v : V)
    (hu : normSq u = 1) (hv : normSq v = 1) (hd : dot u v = 0)
    {J : ℝ} (hj : |J| ≤ C) :
    let ξ := wedge u v
    let z := transverse ξ
    let K := B z z
    0 ≤ gap ∧ 0 ≤ K ∧
      (Weighted.form H ξ - K*J)^2 ≤ 4 * loss gap ((5*C+2*C)*D+C) K * K := by
  let ξ := wedge u v
  let z := transverse ξ
  obtain ⟨a,r,ha,hg,hr,hs⟩ := h.stationary
  have hc := (abs_nonneg _).trans hj
  refine ⟨ha.trans hg,h.nonneg _,?_⟩
  have hq := (schur_cauchy h.symm h.nonneg a z).trans
    (mul_le_mul_of_nonneg_right hg (h.nonneg z))
  apply error_to_loss (h.nonneg z) (ha.trans hg) hc (by positivity : 0 ≤ 2*C)
    (h.coercive z) hj (unit_wedge hu hv hd 5) hq
  have h₁ : |Weighted.form H ξ - 2*ξ 5*mixedRow H z| ≤ 5*C*size z :=
    split_bound hc h.entries h.flat ξ
  have h₂ : |2*ξ 5*(r*z 3)| ≤ 2*C*size z := plucker_row u v hr
  rw [← hs] at h₂
  change |Weighted.form H ξ - 2*ξ 5*B a z| ≤ (5*C+2*C)*size z
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

variable {κ C₀ : ℝ} {g h inv k : Tensor} {c : Chart} {x : Triple}

theorem correction (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hx : x ∈ unitFrames g c) :
    deriv (frameSection g h k c x) 0 = deriv (frameSection g h 0 c x) 0 ∧
    quadraticAt g h k c x = quadraticAt g h 0 c x + deriv (frameSection g k 0 c x) 0 := by
  obtain ⟨h₁,h₂⟩ := sectionalAlong_correction hg hh hk 1 (c := c) (p := x.1)
    (u := fun _ => x.2.1) (v := fun _ => x.2.2) contDiffAt_const contDiffAt_const
    (hg.gram_pos (unitFrame g c x hx)).ne'
  have he (t : Tensor) : sectionalAlong g h t 1 c x.1 (fun _ => x.2.1)
      (fun _ => x.2.2) = frameSection g h t c x := by
    funext s
    simp only [sectionalAlong,frameSection,mul_one]
  rw [he, he] at h₁ h₂
  refine ⟨h₁,?_⟩
  unfold quadraticAt
  rw [h₂]
  unfold frameSection
  ring

def RegularAt (g h : Tensor) (c : Chart) (x : Triple) (κ C₀ gap C D : ℝ) : Prop :=
  ∃ (A : Coframe g h κ C₀ c x.1) (P : Quadratic),
    (∀ v, A.B v = P v v) ∧ TiltForm P A.H gap C D ∧ |J₁ h c x| ≤ C

theorem RegularAt.bound (r : RegularAt g h c x κ C₀ gap C D)
    (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hx : x ∈ unitFrames g c) :
    let F := frameSection g h k c x
    0 ≤ gap ∧ 0 ≤ F 0 ∧ (deriv F 0)^2 ≤ 4 * loss gap ((5*C+2*C)*D+C) (F 0) * F 0 := by
  obtain ⟨A,P,hP,ht,hj⟩ := r
  rcases x with ⟨p,u,v⟩
  obtain ⟨hu,hv,hd⟩ := A.unit hx
  have h₁ := ht.estimate (A.basis u) (A.basis v) hu hv hd hj
  have hn := (first_identity hg hh hx).symm.trans (A.derivative u v hx)
  dsimp only
  rw [initial_eq,(correction hg hh hk hx).1]
  rw [show deriv (frameSection g h 0 c (p,u,v)) 0 =
      Weighted.form A.H (wedge (A.basis u) (A.basis v)) -
        frameSection g h 0 c (p,u,v) 0 * J₁ h c (p,u,v) from eq_sub_of_add_eq hn]
  rw [A.curvature u v hx,hP]
  exact h₁

variable {d : Data}

/-- Around each regular flat, the five transverse entries have a
positive definite quadratic form. The allowable loss is the difference
between the fixed-frame second coefficient and Q at the flat. -/
def RegularCalculation (d : Data) (κ C₀ : ℝ) : Prop :=
  ∀ c x, x ∈ unitFrames d.g c → Atlas.w x.1 ≠ 0 →
    frameSection d.g d.h₁ 0 c x 0 ≤ 0 →
    ∃ (t : ℝ) (q : Label) (G : Triple → ℝ) (C D : ℝ),
      regular t ∧ SamePoint (d.b.chart t q) (d.b.point t q) c x.1 ∧
      ContinuousAt G x ∧
      G x = quadraticAt d.g d.h₁ 0 c x - d.Q t q ∧
      (∀ k, Variation k → deriv (frameSection d.g k 0 c x) 0 = d.b.lin k t q) ∧
      ∀ᶠ y in 𝓝 x, y ∈ unitFrames d.g c → RegularAt d.g d.h₁ c y κ C₀ (G y) C D

theorem RegularCalculation.good (h : RegularCalculation d κ C₀)
    (hg : IsMetric d.g inv) (hh : Variation d.h₁) (hk : Variation k)
    {m : ℝ} (hm : 0 < m)
    (hv : ∀ t q, regular t → m ≤ coefficient d k t q)
    (hx : x ∈ unitFrames d.g c) (hp : Atlas.w x.1 ≠ 0)
    (hz : frameSection d.g d.h₁ k c x 0 ≤ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ unitFrames d.g c → Sharp.Good d k (m/2) c y := by
  obtain ⟨t,q,G,C,D,ht,_,hG,hq,hl,hr⟩ := h c x hx hp ((initial_eq _ _ _ _ _).symm.trans_le hz)
  let A := (5*C+2*C)*D+C
  let K := fun y => frameSection d.g d.h₁ k c y 0
  have hK : ContinuousAt K x :=
    (frameSection_jet_zero hg hh hk c (q := x) (unitFrames_independent hx)).1
  have hD : ContinuousAt (fun y => loss (G y) A (K y)) x :=
    (hG.sqrt.add (continuousAt_const.mul hK.sqrt)).pow 2
  obtain ⟨h₁,h₂,_⟩ := (hr.self_of_nhds hx).bound hg hh hk hx
  have hs : loss (G x) A (K x) + m/2 < quadraticAt d.g d.h₁ k c x := by
    rw [show K x = 0 from le_antisymm hz h₂, loss_zero h₁, hq,
      (correction hg hh hk hx).2, hl k hk]
    have ht' := hv t q ht
    unfold coefficient at ht'
    linarith
  have ha := (hD.add continuousAt_const).eventually_lt (quadraticAt_continuous hg hh hk hx) hs
  filter_upwards [hr,ha] with y hy hlt
  intro hy'
  obtain ⟨_,hu,hb⟩ := (hy hy').bound hg hh hk hy'
  change loss (G y) A (K y) + m/2 < quadraticAt d.g d.h₁ k c y at hlt
  have hlo : loss (G y) A (K y) ≤ quadraticAt d.g d.h₁ k c y - m/2 := by linarith
  have hn : 0 ≤ loss (G y) A (K y) := sq_nonneg _
  refine ⟨hu, hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 4)) hu), ?_⟩
  change m / 2 ≤ quadraticAt d.g d.h₁ k c y
  linarith only [hn,hlt]

/-- Only fixed frames occur. Near a core use the uniform constant in
(V). Near any other flat use the sharp transverse loss. -/
theorem fixed_estimate (hg : IsMetric d.g inv) (hh : Variation d.h₁) (hk : Variation k)
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hv : ∀ t q, regular t → m ≤ coefficient d k t q)
    (ad : Adapted d.g d.h₁ κ C₀) (hκ : 0 < κ)
    (reg : RegularCalculation d κ C₀)
    (hcore : CoreNeighborhood d.g d.h₁ k (L+1))
    (hvary : ∀ c x, x ∈ unitFrames d.g c →
      (deriv (frameSection d.g d.h₁ 0 c x) 0)^2 ≤ 4*L*frameSection d.g d.h₁ 0 c x 0) :
    QuadraticEstimate d.g d.h₁ k := by
  apply Sharp.estimate hg hh hk (lt_min (half_pos hm) zero_lt_one)
  intro c x hx hz
  by_cases hp : Atlas.w x.1 = 0
  · obtain ⟨A⟩ := ad c x.1 hx.1
    have ht := A.core_trace hκ (u := x.2.1) (v := x.2.2) hx hp
      ((initial_eq _ _ _ _ _).symm.trans_le hz)
    filter_upwards [hcore c x hx hp ht] with y hy
    intro hy'
    have h₁ := hvary c y hy'
    rw [← (correction hg hh hk hy').1, ← initial_eq d.g d.h₁ k] at h₁
    have hK := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₁) (by positivity)
    have h₂ : L ≤ quadraticAt d.g d.h₁ k c y - min (m/2) 1 := by
      linarith only [hy,min_le_right (m/2) (1:ℝ)]
    refine ⟨hK,h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)) hK),?_⟩
    change min (m/2) 1 ≤ quadraticAt d.g d.h₁ k c y
    linarith
  · filter_upwards [reg.good hg hh hk hm hv hx hp hz] with y hy
    intro hy'
    obtain ⟨hn,hd,hq⟩ := hy hy'
    have h₁ := min_le_left (m/2) (1:ℝ)
    exact ⟨hn,hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left h₁ _) (by norm_num : (0:ℝ) ≤ 4)) hn),h₁.trans hq⟩

end Twisted.Weighted
end

/-! ## Sec4Conclusion -/

/-! The new inputs no longer include moving graph jets, a mixed plane
classification or a first variation bound on arbitrary planes. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas Hopf Motion LabelExtension BandRealization Filter

structure Construction (d : Data) (C δ : ℝ) where
  model : Background.Model d
  first : Variation d.h₁
  band : Variation d.kBand
  A : ℝ → Label ≃ Label
  charts : AngularCharts d.b A
  forward : AngularCharts.SmoothForward A
  backward : AngularCharts.SmoothInverse A
  velocities : AngularCharts.ChosenVelocities d.b A
  κ : ℝ
  M : ℝ
  pos : 0 < κ
  nonneg : 0 ≤ M
  coframes : Adapted d.g d.h₁ κ M
  regular : RegularCalculation d κ M
  budget : Budget d
  angles : Label → Angular
  isotopy : Isotopy d.b angles
  tangential : Tangential d
  amplitude : ℝ
  speed₀ : ℝ
  speedπ : ℝ
  modes : Isotopy.BandData isotopy tangential budget amplitude speed₀ speedπ
  bound : ℝ
  uniform : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |d.Q₁ t q| ≤ bound
  regularity : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels
  low : budget.low ≤ 1/2
  controlled : C * Real.pi ≤ budget.bound
  radius : d.δ ≤ δ

theorem Construction.estimate {d : Data} {C δ : ℝ} (p : Construction d C δ)
    {r : Reference} (rad : ReferenceFacts r)
    (hq : OpenRadial d.Q C) (he : EndMargin d δ) :
    ∃ k : Tensor, QuadraticEstimate d.g d.h₁ k := by
  obtain ⟨L,hL,hv⟩ := p.coframes.variation p.pos p.nonneg p.model.initial p.first
  obtain ⟨B,hBC,hc⟩ := choose_core_constant p.model.initial p.first p.band d.scale (L+1) p.bound
  have hu : 0 < Real.pi/4 := by positivity
  have hs : 2*(Real.pi/4) < Real.pi := by linarith only [Real.pi_pos]
  obtain ⟨cut,hin,hcol,hreg⟩ :=
    p.modes.prepare r hu hs hBC p.uniform p.regularity (he.mono p.radius) le_rfl hq p.low p.controlled
  obtain ⟨k,hk,hg,μ,hμ,hval⟩ :=
    hin.smooth_correction rad (p.model.prepared B hu cut) p.band p.charts.injective hreg
      p.charts.coreCharts (p.charts.regular_of_chosen p.forward p.backward p.velocities)
      hu hs (B := B) rfl rfl hcol
  exact ⟨k, fixed_estimate p.model.initial p.first hk hL hμ hval p.coframes p.pos p.regular
    (hc p.charts.radialCharts k hk hg) hv⟩

def FamilyAt (d₀ : Data) (δ : ℝ) : Prop :=
  ∃ (d : ℕ → Data) (C : ℝ), RoundLimit atTop d d₀ C ∧
    ∃ᶠ n in atTop, Nonempty (Construction (d n) C δ)

open Polar

theorem standard_of_coframes {d₀ : Data} {C : ℝ} {E : FieldOnCylinder}
    (hround : d₀.b = Hopf.cylinder)
    (hQ : OpenRadial d₀.Q C) (hc : ContinuousOn (fun p : ℝ × Label => d₀.Q p.1 p.2)
      (Set.Ioo 0 Real.pi ×ˢ Set.univ))
    (he : CollarError E) (hg : ∀ q, special q → Nonempty (HarmonicGauge d₀ E q))
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/4 → FamilyAt d₀ δ) :
    Atlas.StandardTarget := by
  have hm (q : Label) : d₀.b.clairaut q = roundClairaut q := by rw [hround]; rfl
  have hd : ReferenceFacts (reference (profile E) 0 0) := he.matching.facts (fun _ _ => rfl)
  have hRef : ∀ q, special q → ∀ i, periodMean d₀ i q =
      (reference (profile E) 0 0).value i q := by
    intro q hq i
    obtain ⟨h⟩ := hg q hq
    rw [he.matching.period hQ hc q hq h.average i]
    cases i <;> simp [reference]
  obtain ⟨δ,hδ,hs,h₀⟩ := reference_radius hQ hm hRef (reference_margin hd)
  obtain ⟨d,C',hl,hp'⟩ := hp δ hδ hs
  have hwin := hl.transfer (h₀.mono (show δ ≤ 2*δ by linarith))
  obtain ⟨n,⟨p⟩,hq,hw⟩ := (hp'.and_eventually (hl.radial.and hwin)).exists
  obtain ⟨_,hk⟩ := p.estimate hd hq hw
  exact standard_of_quadratic hk

end Twisted.Weighted
end

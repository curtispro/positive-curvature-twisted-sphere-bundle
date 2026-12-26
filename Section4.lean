import Section6

noncomputable section
open scoped ContDiff
/-!
# Sections 2 to 4 and 13. A fixed-frame argument.
All comparisons are with real coefficients of the atlas metric. This is a
conditional theorem. The specific global coframes and the identities with
the cylinder and spin-flow data are separate geometric obligations.
-/

/-! The unflattened round reference in Section 3.

The variable z is tan²(t/2). The adjusted off-diagonal entry is C₁ − C₃.
The computations start from the cyclic curvature block formulas and use
ordinary derivatives of the rational profile functions. -/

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
  poly_close

theorem deriv_w (z : ℝ) : deriv w z = (1+z)*(1+3*z) := by
  unfold w
  simp (disch := fun_prop) only [add1, deriv_fun_mul, deriv_fun_pow,
    deriv_id'']
  norm_num
  poly_close

/-- The cleared identity holds on the entire real line. -/
theorem cleared (z : ℝ) :
    4*z*(4+5*z)*(V z)^2*S z - 2*w z*(J z)^2 =
      2*(1+z)*p z*z^3*(z+4) := by
  rw [S, deriv_E, deriv_w]
  unfold E U V L w J p
  poly_close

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
  poly_close

theorem p₂_formula {z : ℝ} (hz : 0 < z) : p₂ z = dot v z / (2*v z) := by
  unfold p₂ dot v V L
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [mul4, deriv_fun_add, deriv_fun_pow,
    deriv_const, deriv_id'']
  norm_num
  field_simp
  poly_close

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
  poly_close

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
    poly_close
  rw [he, F_square hz]
  unfold u v
  field_simp
  unfold U V L
  poly_close

theorem A₃_formula {z : ℝ} (hz : 0 < z) :
    A₃ z = 12*z^2/(U z * V z) - p₁ z*p₂ z := by
  obtain ⟨hU,hV,hL,_,_,_,_,hF,_⟩ := pos hz
  have he : A₃ z = ((u z + (1-v z))^2 - 4*(1-v z))/(F z)^2 - p₁ z*p₂ z := by
    unfold A₃ cyclicA
    field_simp
    poly_close
  rw [he, F_square hz]
  congr 1
  unfold u v
  field_simp
  unfold U V L
  poly_close

theorem B₁_formula {z : ℝ} (hz : 0 < z) :
    B₁ z = (Real.sqrt (w z) * J z / (U z * V z * (L z)^2)) / F z := by
  obtain ⟨hU,hV,hL,_,_,_,_,hF,_⟩ := pos hz
  have he : B₁ z = ((3*u z + 1 - v z)*p₁ z + 2*(1-u z)*p₂ z)/F z := by
    unfold B₁ adjusted cyclicC
    field_simp
    poly_close
  rw [he]
  congr 1
  unfold u v p₁ p₂ E
  field_simp
  unfold U V L J
  poly_close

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

/-! Reflection of the radial parameter. -/

open Filter Topology

def A₂ (z : ℝ) := tangential (v z) (u z) (F z) (p₁ z)
def B₂ (z : ℝ) := adjusted (v z) (u z) (F z) (p₂ z) (p₁ z)
def R₂ (z : ℝ) := -dot p₂ z - (p₂ z)^2

theorem u_inv {z : ℝ} (hz : 0 < z) : u z⁻¹ = v z := by
  unfold u v U V L
  field_simp
  poly_close

theorem v_inv {z : ℝ} (hz : 0 < z) : v z⁻¹ = u z := by rw [← u_inv (inv_pos.mpr hz), inv_inv]

theorem speed {z : ℝ} (hz : 0 < z) :
    Real.sqrt (w z) = Real.sqrt z * (1+z) := by
  rw [w, Real.sqrt_mul hz.le, Real.sqrt_sq (by positivity : 0 ≤ 1+z)]

theorem speed_inv {z : ℝ} (hz : 0 < z) :
    Real.sqrt (w z⁻¹) = Real.sqrt (w z) / z^2 := by
  have he : w z⁻¹ = w z / (z^2)^2 := by
    unfold w
    field_simp
    poly_close
  rw [he, Real.sqrt_div (by unfold w; positivity), Real.sqrt_sq (sq_nonneg z)]

theorem p₁_inv {z : ℝ} (hz : 0 < z) : p₁ z⁻¹ = -p₂ z := by
  unfold p₁ p₂ E U V L
  rw [speed_inv hz]
  field_simp
  poly_close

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
    poly_close
  unfold R₁ R₂ dot
  rw [p₁_inv hz, speed_inv hz, h₂]
  poly_close

theorem reflection {z : ℝ} (hz : 0 < z) :
    A₁ z⁻¹ = A₂ z ∧ B₁ z⁻¹ = -B₂ z ∧ R₁ z⁻¹ = R₂ z := by
  have hF : F z⁻¹ = F z := by unfold F; rw [u_inv hz, v_inv hz, mul_comm]
  refine ⟨?_,?_,R₁_inv hz⟩
  · unfold A₁ A₂ tangential cyclicA
    rw [u_inv hz, v_inv hz, hF]
    poly_close
  · unfold B₁ B₂ adjusted cyclicC
    rw [u_inv hz, v_inv hz, hF, p₁_inv hz, p₂_inv hz]
    poly_close

/-- All five coefficients on the complement of the distinguished plane.
The order is (e₂∧e₃, T∧e₁, e₃∧e₁, T∧e₂, e₁∧e₂). -/
def complement (z x y a b c : ℝ) :=
  form (A₁ z) (B₁ z) (R₁ z) x y + form (A₂ z) (B₂ z) (R₂ z) a b + A₃ z*c^2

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
  poly_close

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
      simpa only [show 2*(t/2) = t by poly_close] using Real.sin_two_mul (t/2)
    rw [hdouble, mul_pow, mul_pow, hcos,
      show Real.sin (t/2)^2 = 1 - 1/(1+coord t) by
        rw [← hcos]; linarith [Real.sin_sq_add_cos_sq (t/2)]]
    field_simp
    poly_close
  unfold profile
  rw [show Real.cos (t/2)^4 = (Real.cos (t/2)^2)^2 by poly_close, hcos, hsin]
  congr 1
  unfold u U L
  field_simp
  poly_close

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
  poly_close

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
    poly_close
  have hC (i j k l m n : ℝ) : cyclicC i j k l m n = cyclicC i k j l n m := by
    unfold cyclicC
    poly_close
  rw [hA _ _ _ 0 (p₁ (coord t)), hC _ _ _ (p₂ (coord t)) 0 (p₁ (coord t))]
  have he := hC (1/F (coord t)) (u (coord t)/F (coord t))
    (v (coord t)/F (coord t)) 0 (p₁ (coord t)) (p₂ (coord t))
  rw [he]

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

set_option autoImplicit false
namespace Twisted.PureTrace

abbrev V := Fin 4 → ℝ

def normSq (x : V) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
def dot (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
def normalMinor (x y : V) : ℝ := x 0 * y 1 - x 1 * y 0
def baseMinor (x y : V) : ℝ := x 2 * y 3 - x 3 * y 2
def trace (x y : V) : ℝ := x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2

variable {x y : V} {c K : ℝ}

/-- Complementary two by two Gram determinants before normalization. -/
theorem pure_identity (x y : V) :
    normalMinor x y ^ 2 - baseMinor x y ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * normSq y + (y 0 ^ 2 + y 1 ^ 2) * normSq x -
      normSq x * normSq y - 2 * (x 0 * y 0 + x 1 * y 1) * dot x y + dot x y ^ 2 := by
  unfold normalMinor baseMinor normSq dot
  poly_close

theorem trace_identity (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0) :
    trace x y - 1 = normalMinor x y ^ 2 - baseMinor x y ^ 2 := by
  rw [pure_identity,hx,hy,hxy,trace]
  poly_close

theorem trace_of_minors (hx : normSq x = 1) (hy : normSq y = 1) (hxy : dot x y = 0)
    (hn : normalMinor x y = 0) (hb : baseMinor x y = 0) :
    trace x y = 1 := by
  apply sub_eq_zero.mp
  rw [trace_identity hx hy hxy,hn,hb,sub_self]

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

end Twisted.PureTrace

/-!
# Scaled collar estimates in Section 3

Here χ, d and e denote the cutoff and its first two logarithmic
derivatives at the point in question. The second block and the last
diagonal entry have already been divided by x². All constants below
are independent of the cutoff width and of how small W is.
-/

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
  rw [show A * R - a χ * r χ d e = A * (R - r χ d e) + (A - a χ) * r χ d e by poly_close]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hA s.radial (abs_nonneg _) (by norm_num))
    (mul_le_mul s.diagonal hr (abs_nonneg _) s.error_nonneg)).trans ?_
  exact le_of_eq (by poly_close)

theorem square_error (hδ : δ ≤ 1 / 4) :
    |B ^ 2 - b χ d ^ 2| ≤ 3 / 2 * δ * W χ d e := by
  have hs : |B + b χ d| ≤ 3 / 2 :=
    (abs_add_le _ _).trans (by linarith only [s.mixed_bound h hδ,h.abs_b])
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul hs s.mixed (abs_nonneg _) (by norm_num)).trans (le_of_eq (by poly_close))

theorem determinant_error (hδ : δ ≤ 1 / 4) :
    |det A B R - det (a χ) (b χ d) (r χ d e)| ≤ 4 * δ * W χ d e := by
  rw [det,det, show A*R-B^2-(a χ*r χ d e-b χ d^2) =
    A*R-a χ*r χ d e-(B^2-b χ d^2) by poly_close]
  apply (abs_sub _ _).trans
  linarith only [s.product_error h hδ,s.square_error h hδ]

theorem determinant_lower (hδ : δ ≤ 1 / 4) :
    lower χ d e - 4 * δ * W χ d e ≤ det A B R := by
  linarith only [(abs_le.mp (s.determinant_error h hδ)).1, h.leading_det]

theorem determinant_weight (hδ : δ ≤ 1 / 256) : W χ d e / 64 ≤ det A B R := by
  refine le_trans ?_ (s.determinant_lower h (by linarith only [hδ]))
  linarith only [h.lower_weight, mul_le_mul_of_nonneg_right hδ h.weight_nonneg]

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
      _ = _ := by unfold det form; poly_close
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

def scale (x w : ℝ) (ξ : Vec) : Vec :=
  ![ξ 0, ξ 1, x*ξ 2, x*ξ 3, x*Real.sqrt w*ξ 4]

theorem mass_scale {w : ℝ} (hw : 0 ≤ w) (x : ℝ) (ξ : Vec) :
    (∑ i, (scale x w ξ i)^2) = mass x w ξ := by
  simp [Fin.sum_univ_succ,scale,mass,mul_pow,Real.sq_sqrt hw]
  poly_close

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
    _ = _ := by simp [Fin.sum_univ_succ]; poly_close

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

abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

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

def base : P := ![0,1,1,1/16,0,0,1,1,37/16]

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

end Profile
end Twisted.ScaledBlocks

/-!
# Section 2. A profile with uniform logarithmic derivative estimates

The parameter threshold is chosen before the collar width. The constants
come from a compact transition interval and explicit estimates on the
Gaussian tail. The expression in Background.flatten is used only at
positive radii. Its extension at the core is a separate function.
-/

set_option autoImplicit false
namespace Twisted.Profile
open Filter Set Topology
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
  poly_close

theorem Admissible.dot_dot_eq (h : Admissible ψ) (ε : ℝ) (hr : 0 < r) (hx : 0 < x) :
    dot (dot (flatten ψ ε r)) x =
      ε^2 * ((deriv ψ (argument ε r x))^2 - deriv (deriv ψ) (argument ε r x)) *
        flatten ψ ε r x := by rw [dot,(h.dot_deriv ε hr hx).deriv,mul_div_cancel₀ _ hx.ne']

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
      poly_close
    have hg := ((P.hasDerivAt (Real.log (r/x))).mul (hd (Real.log (r/x))).exp).comp x hl
    have he : tail ε r n P =ᶠ[𝓝 x] (fun t => P.eval t * Real.exp (n*t - (ε*t)^2)) ∘
        (fun y => Real.log (r/y)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact if_neg (not_le.mpr hy)
    apply (hg.congr_of_eventuallyEq he).congr_deriv
    simp only [tail,hx.not_ge,if_false,next,eval_mul,eval_C,eval_X,eval_sub,tail_step ε hr hx n]
    field_simp
    poly_close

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

end Twisted.Profile

/-! The actual collar factor. -/
namespace Twisted.RadialBlock
variable {x : ℝ}

/-- The deficit δ₀ = 1 − f(π − x)². -/
def deficit (x : ℝ) : ℝ := Real.sin (x/2)^4 / (1 + Real.sin x ^ 2 / 2)

def collar (χ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - deficit x * χ x

theorem deficit_eq (x : ℝ) :
    deficit x = Real.cos ((Real.pi - x)/2)^4 / (1 + Real.sin (Real.pi - x)^2/2) := by
  rw [sub_div, Real.cos_pi_div_two_sub, Real.sin_pi_sub]
  rfl

private theorem sin_half_bound (hx : 0 ≤ x) : |Real.sin (x/2)| ≤ x/2 :=
  (show |Real.sin (x/2)| ≤ |x/2| from Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by positivity))

theorem deficit_bound (hx : 0 ≤ x) : 0 ≤ deficit x ∧ deficit x ≤ x^4/16 := by
  unfold deficit
  constructor
  · positivity
  calc
    _ ≤ Real.sin (x/2)^4 := div_le_self (by positivity) (by apply le_add_of_nonneg_right; positivity)
    _ = |Real.sin (x/2)|^4 := (Even.pow_abs (by decide : Even (4:ℕ)) _).symm
    _ ≤ (x/2)^4 := by gcongr; exact sin_half_bound hx
    _ = x^4/16 := by ring

theorem collar_lower {χ : ℝ → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hχ : χ x ≤ 1) :
    1/2 ≤ collar χ x := by
  have hd := (mul_le_of_le_one_right (deficit_bound hx).1 hχ).trans (deficit_bound hx).2
  unfold collar
  linarith [show x^4 ≤ 1 from pow_le_one₀ hx hx']

end Twisted.RadialBlock

/-! Weighted curvature bounds for arbitrary planes. No inverse of a weight
is taken. This includes the two cores and the limit of a flat cutoff. -/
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
    _ = C * (w i * |ξ i| * |ξ j| + w j * |ξ j| * |ξ i|) := by poly_close
    _ ≤ C * (r + r) := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [mul_one] at h₁ h₂
      exact add_le_add (h₁.trans (hm i)) (h₂.trans (hm j))
    _ = _ := by poly_close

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
      poly_close

/-- Collar weights, in the order of the five transverse directions
in Section 3 followed by the distinguished flat direction. -/
def collar (x W : ℝ) : Six → ℝ := ![1,1,x,x,x*Real.sqrt W,0]

theorem collar_energy (x W : ℝ) (hW : 0 ≤ W) (ξ : Six → ℝ) :
    (∑ i, (collar x W i * ξ i)^2) =
      ξ 0 ^ 2 + ξ 1 ^ 2 + x^2 * (ξ 2 ^ 2 + ξ 3 ^ 2) + x^2 * W * ξ 4 ^ 2 := by
  simp [Six, Fin.sum_univ_succ, collar, mul_pow, Real.sq_sqrt hW]
  poly_close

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

/-! Section 4 from coframe computations. The coframe and the numerator
matrix are chosen once at the point for all orthonormal pairs. -/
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
  poly_close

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
    ((mul_le_mul_of_nonneg_left (hq'.trans hs') hx).trans_eq (by poly_close))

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
    he.trans ((mul_le_mul_of_nonneg_left hz hc).trans_eq (by poly_close))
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

end Twisted.Weighted

/-! Schur reduction for the five transverse coordinates in Section 4.
The stationary equation uses only the four directions with v 3 = 0.
Semidefiniteness suffices for the estimates once a stationary vector exists. -/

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

set_option autoImplicit false
namespace Twisted.Weighted
open Atlas PureTrace ScaledBlocks Filter Topology

def size (v : Vec) := ∑ i, (v i)^2

theorem plucker (u v : V) :
    let ξ := wedge u v
    ξ 0 * ξ 1 + ξ 4 * ξ 2 + ξ 5 * ξ 3 = 0 := by
  simp [wedge,normalMinor,baseMinor]
  poly_close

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

/-!
# Separating the mixed row of the six-dimensional curvature form

The sixth coordinate is the flat direction. Symmetrizing its row and
column makes the decomposition valid even for a nonsymmetric array.
-/

set_option autoImplicit false
namespace Twisted.Weighted
open ScaledBlocks

def mixedRow (H : Six → Six → ℝ) : Vec →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin 5, (H 5 i.castSucc + H i.castSucc 5) / 2 * v i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by poly_close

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
    poly_close
  rw [hm]
  simp only [Twisted.Weighted.form, six_sum, Finset.sum_add_distrib, transverse_apply]
  poly_close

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
      poly_close

theorem split_bound {C : ℝ} {H : Six → Six → ℝ}
    (hc : 0 ≤ C) (hh : ∀ i j, |H i j| ≤ C) (hf : H 5 5 = 0) (ξ : Six → ℝ) :
    |Twisted.Weighted.form H ξ - 2 * ξ 5 * mixedRow H (transverse ξ)| ≤
      5 * C * ∑ i, (transverse ξ i)^2 := by
  rw [split_identity, hf, zero_mul, add_zero, add_sub_cancel_right]
  exact transverse_bound hc hh (transverse ξ)

end Twisted.Weighted

/-!
# A sufficient second-order condition on fixed orthonormal frames

If the quadratic Taylor polynomial has a common positive margin after
subtracting m s² near every initial zero, compactness makes the estimate
uniform. Only derivatives in the metric parameter enter the condition.
The test must hold in a relative neighborhood of each nonpositive frame.
-/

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
    (c := s^2 * (deriv (deriv F) 0 / 2)) hs.le rfl (mul_comm _ _) (by poly_close)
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

/-! The derivative of the sectional curvature on a fixed unit frame is
controlled near a regular flat by the minimum on its four tangent tilts.
The proof retains the fifth transverse coordinate via the Plücker identity. -/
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
  exact (abs_sub _ _).trans ((add_le_add hh h₂).trans_eq (by poly_close))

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
  poly_close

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

/-! The new inputs no longer include moving graph jets, a mixed plane
classification or a first variation bound on arbitrary planes. -/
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

def FamilyAt (d₀ : Data) (δ : ℝ) : Prop :=
  ∃ (d : ℕ → Data) (C : ℝ), RoundLimit atTop d d₀ C ∧
    ∃ᶠ n in atTop, Nonempty (Construction (d n) C δ)

open Polar

end Twisted.Weighted

import Section6

/-!
# Circular polarization of the two normal tilt blocks

The circle jet is specified by KY₁ = Y₂ and KY₂ = −Y₁. No relation
between the numerical values of Y₁ and Y₂ is needed. The time derivatives
in the two fundamental-form terms are ordinary derivatives. The curvature
entries are evaluated from the cyclic formulas of Section 3.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.PolarCalculation

open Radial Radial.Scaled Filter Topology

def reflected (t : ℝ) : ℝ := Real.pi - t

theorem reflected_regular {t : ℝ} (ht : regular t) : regular (reflected t) :=
  ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

@[simp] theorem reflect_twice (t : ℝ) : reflected (reflected t) = t := sub_sub_cancel _ _

private theorem closed {t : ℝ} (ht : regular t) : t ∈ Set.uIcc (0:ℝ) Real.pi :=
  Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩

private theorem refl_x {t : ℝ} (ht : regular t) :
    radialMap (reflected t) = 1 - radialMap t := radial_reflection (closed ht)

private theorem ref_deriv (t : ℝ) : HasDerivAt reflected (-1) t := by
  simpa [reflected] using (hasDerivAt_id' t).const_sub Real.pi

private theorem regular_near {t : ℝ} (ht : regular t) : ∀ᶠ y in 𝓝 t, regular y :=
  isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo 0 Real.pi from ht)

/-- The two positive lengths and the exact W prescribed in Section 6. -/
def f₁ (t : ℝ) := Real.sqrt (a (radialMap t))
def f₂ (t : ℝ) := f₁ (reflected t)
def targetW : ℝ → ℝ := profile ∘ radialMap

theorem f₁_sq {t : ℝ} (ht : regular t) : f₁ t ^ 2 = a (radialMap t) := by
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  exact Real.sq_sqrt (by unfold a U; positivity)

theorem f₁_pos {t : ℝ} (ht : regular t) : 0 < f₁ t := by
  have hx := (radial_interior ht).1
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  unfold f₁ a U
  positivity

theorem f₂_pos {t : ℝ} (ht : regular t) : 0 < f₂ t := f₁_pos (reflected_regular ht)

theorem f₂_sq {t : ℝ} (ht : regular t) : f₂ t ^ 2 = b (radialMap t) := by
  unfold f₂
  rw [f₁_sq (reflected_regular ht), refl_x ht]
  simp only [a,b,U,V,F,G,P,s,sub_sub_cancel]
  ring

theorem f₁_orbit {t : ℝ} (ht : regular t) :
    f₁ t ^ 2 = 1 - Real.cos (t/2)^4 / (1 + Real.sin t ^ 2/2) :=
  (f₁_sq ht).trans (orbit_a t (closed ht))

theorem f₂_orbit {t : ℝ} (ht : regular t) :
    f₂ t ^ 2 = 1 - Real.sin (t/2)^4 / (1 + Real.sin t ^ 2/2) := by
  rw [f₂_sq ht, orbit_b t (closed ht), orbit_a (Real.pi-t) (closed (reflected_regular ht)),
    sub_div, Real.cos_pi_div_two_sub, Real.sin_pi_sub]

theorem W_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt targetW (dot profile (radialMap t)) t :=
  dot_radial (closed ht) (by unfold profile; fun_prop)

theorem W_second {t : ℝ} (ht : regular t) :
    HasDerivAt (deriv targetW) (dot (dot profile) (radialMap t)) t := by
  have hd : DifferentiableAt ℝ (dot profile) (radialMap t) := by
    rw [show dot profile = fun y => r y / 10 from funext first_profile]
    unfold r
    fun_prop
  apply (dot_radial (closed ht) hd).congr_of_eventuallyEq
  filter_upwards [regular_near ht] with y hy using (W_derivative hy).deriv

private theorem a_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ a (radialMap t) := by
  have hP := (pos (radial_interior ht)).2.2.2.1
  unfold a
  apply DifferentiableAt.div
  · unfold U F; fun_prop
  · unfold P s; fun_prop
  · exact hP.ne'

private theorem b_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ b (radialMap t) := by
  have hP := (pos (radial_interior ht)).2.2.2.1
  unfold b
  apply DifferentiableAt.div
  · unfold V G; fun_prop
  · unfold P s; fun_prop
  · exact hP.ne'

private theorem p_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ p₁ (radialMap t) := by
  have hx := (radial_interior ht).1
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  unfold p₁
  apply DifferentiableAt.div
  · unfold p s; fun_prop
  · unfold F P s; fun_prop
  · positivity

theorem f₁_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt f₁ (p₁ (radialMap t) * f₁ t) t := by
  have ha : 0 < a (radialMap t) := (f₁_sq ht) ▸ sq_pos_of_pos (f₁_pos ht)
  have hd := (dot_radial (closed ht) (a_diff ht)).sqrt ha.ne'
  apply hd.congr_deriv
  change dot a (radialMap t) / (2 * f₁ t) = _
  rw [p₁_identity _ (radial_interior ht), ← f₁_sq ht]
  have hf := f₁_pos ht
  field_simp

theorem f₂_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt f₂ (p₂ (radialMap t) * f₂ t) t := by
  have hd := (f₁_derivative (reflected_regular ht)).comp t (ref_deriv t)
  have hb := dot_radial (closed ht) (b_diff ht)
  have he : HasDerivAt (fun y => f₂ y ^ 2) (dot b (radialMap t)) t := by
    apply hb.congr_of_eventuallyEq
    filter_upwards [regular_near ht] with y hy using f₂_sq hy
  have h := (hd.fun_pow 2).unique he
  norm_num [Function.comp_def] at h
  have hf := f₂_pos ht
  apply hd.congr_deriv
  rw [p₂_identity _ (radial_interior ht), ← f₂_sq ht, ← h]
  unfold f₂ at hf ⊢
  field_simp

/-! ## The two reference curvature blocks -/

def rate₁ (t : ℝ) := deriv f₁ t / f₁ t
def rate₂ (t : ℝ) := deriv f₂ t / f₂ t
def d₁ (t : ℝ) := f₁ t / f₂ t
def d₂ (t : ℝ) := f₂ t / f₁ t
def d₃ (t : ℝ) := 1 / (f₁ t * f₂ t)
def lam₁ (t : ℝ) := d₂ t + d₃ t - d₁ t
def lam₂ (t : ℝ) := d₃ t + d₁ t - d₂ t
def lam₃ (t : ℝ) := d₁ t + d₂ t - d₃ t
def rad₁ (t : ℝ) := -deriv (deriv f₁) t / f₁ t
def rad₂ (t : ℝ) := -deriv (deriv f₂) t / f₂ t
def ang₁ (t : ℝ) := 2 * d₁ t * lam₁ t - lam₂ t * lam₃ t
def ang₂ (t : ℝ) := 2 * d₂ t * lam₂ t - lam₃ t * lam₁ t
def curv₁ (t : ℝ) := 2 * d₁ t * rate₁ t - lam₃ t * rate₂ t
def curv₂ (t : ℝ) := 2 * d₂ t * rate₂ t - lam₃ t * rate₁ t
def curv₃ (t : ℝ) := -lam₂ t * rate₁ t - lam₁ t * rate₂ t
def off₁ (t : ℝ) := curv₃ t - curv₁ t
def off₂ (t : ℝ) := curv₃ t - curv₂ t

theorem rate₁_eq {t : ℝ} (ht : regular t) : rate₁ t = p₁ (radialMap t) := by
  rw [rate₁, (f₁_derivative ht).deriv, mul_div_cancel_right₀ _ (f₁_pos ht).ne']

theorem rate₂_eq {t : ℝ} (ht : regular t) : rate₂ t = p₂ (radialMap t) := by
  rw [rate₂, (f₂_derivative ht).deriv, mul_div_cancel_right₀ _ (f₂_pos ht).ne']

theorem rate_reflect {t : ℝ} (ht : regular t) : rate₁ (reflected t) = -rate₂ t := by
  have h := (f₁_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have hd : deriv f₂ t = deriv f₁ (reflected t) * (-1) := h.deriv
  rw [rate₁, rate₂, hd, f₂]
  ring

theorem f₁_second {t : ℝ} (ht : regular t) : HasDerivAt (deriv f₁)
    ((dot p₁ (radialMap t) + p₁ (radialMap t)^2) * f₁ t) t := by
  have hs := (dot_radial (closed ht) (p_diff ht)).fun_mul (f₁_derivative ht)
  have h := hs.congr_deriv (g' := (dot p₁ (radialMap t) + p₁ (radialMap t)^2) * f₁ t)
    (by simp only [Function.comp_apply]; ring)
  apply h.congr_of_eventuallyEq
  filter_upwards [regular_near ht] with y hy using (f₁_derivative hy).deriv

theorem rad₁_eq {t : ℝ} (ht : regular t) : rad₁ t = R₁ (radialMap t) := by
  have hf := f₁_pos ht
  rw [rad₁, (f₁_second ht).deriv, R₁_identity _ (radial_interior ht)]
  field_simp
  ring

theorem rad₂_eq {t : ℝ} (ht : regular t) : rad₂ t = rad₁ (reflected t) := by
  have hd : deriv f₂ =ᶠ[𝓝 t] (fun y => -(deriv f₁ (reflected y))) := by
    filter_upwards [regular_near ht] with y hy
    have h := (f₁_derivative (reflected_regular hy)).differentiableAt.hasDerivAt.comp y (ref_deriv y)
    exact h.deriv.trans (mul_neg_one _)
  have h := ((f₁_second (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)).neg
  unfold rad₂ rad₁
  erw [hd.deriv_eq, h.deriv, f₂]
  ring

theorem lam₃_reflect (t : ℝ) : lam₃ (reflected t) = lam₃ t := by
  simp only [lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  ring

theorem ang₂_eq (t : ℝ) : ang₂ t = ang₁ (reflected t) := by
  simp only [ang₂, ang₁, lam₁, lam₂, lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  ring

theorem off₂_eq {t : ℝ} (ht : regular t) : off₂ t = -off₁ (reflected t) := by
  have h₂ : rate₂ (reflected t) = -rate₁ t := by
    have h := rate_reflect (reflected_regular ht)
    rw [reflect_twice] at h
    rw [h, neg_neg]
  simp only [off₂, off₁, curv₁, curv₂, curv₃, rate_reflect ht, h₂,
    lam₁, lam₂, lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  ring

theorem ang₁_eq {t : ℝ} (ht : regular t) : ang₁ t = A₁ (radialMap t) := by
  have hu := f₁_pos ht
  have hv := f₂_pos ht
  rw [A₁_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold ang₁ lam₁ lam₂ lam₃ d₁ d₂ d₃
  field_simp
  ring

theorem off₁_eq {t : ℝ} (ht : regular t) :
    off₁ t = C (radialMap t) / (f₁ t * f₂ t) := by
  have hu := f₁_pos ht
  have hv := f₂_pos ht
  rw [c_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold off₁ curv₃ curv₁
  rw [rate₁_eq ht, rate₂_eq ht]
  unfold lam₁ lam₂ lam₃ d₁ d₂ d₃
  field_simp
  ring

theorem rad₁_pos {t : ℝ} (ht : regular t) : 0 < rad₁ t := by
  have hx := radial_interior ht
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨_,hF,_,hP,_⟩ := pos hx
  rw [rad₁_eq ht]
  unfold R₁ R
  positivity

theorem det₁_pos {t : ℝ} (ht : regular t) :
    0 < rad₁ t * ang₁ t - off₁ t ^ 2 := by
  rw [rad₁_eq ht, ang₁_eq ht, off₁_eq ht, div_pow, mul_pow, f₁_sq ht, f₂_sq ht, mul_comm]
  exact determinant_pos _ (radial_interior ht)

theorem det₂_pos {t : ℝ} (ht : regular t) :
    0 < rad₂ t * ang₂ t - off₂ t ^ 2 := by
  rw [rad₂_eq ht, ang₂_eq, off₂_eq ht, neg_sq]
  exact det₁_pos (reflected_regular ht)

/-! ## The first variations of the second fundamental form

The arguments of w₁ and w₂ are the respective circle coordinates.
In Cform₁ and Gform₁ the argument is Y₂. In Cform₂ and Gform₂ it is Y₁.
The sign changes implement the K derivative of a circular mode.
-/

def w₁ (Y t : ℝ) := 2 * targetW t * Y
def w₂ (Y t : ℝ) := -2 * targetW (reflected t) * Y

def B₁ (Y t : ℝ) := deriv (w₁ Y) t / (2 * f₁ t)
def B₂ (Y t : ℝ) := deriv (w₂ Y) t / (2 * f₂ t)

def Cform₁ (Y t : ℝ) := (w₁ Y t - 2 * w₂ Y t) / f₁ t
def Cform₂ (Y t : ℝ) := (w₂ (-Y) t + 2 * w₁ Y t) / f₂ t
def E₁ (Y t : ℝ) := deriv (B₁ Y) t
def E₂ (Y t : ℝ) := deriv (B₂ Y) t
def Gform₁ (Y t : ℝ) := deriv (Cform₁ Y) t - (B₁ Y t - lam₃ t * B₂ Y t)
def Gform₂ (Y t : ℝ) := deriv (Cform₂ Y) t - (B₂ (-Y) t + lam₃ t * B₁ Y t)

/-- P and L of Section 6, in the original time coordinate. -/
def speed (t : ℝ) := deriv targetW t / f₁ t
def combo (t : ℝ) := targetW (reflected t) + 2 * targetW t
def coupling (t : ℝ) :=
  -speed (reflected t) + (4 * f₁ t / f₂ t - lam₃ t) * speed t -
    2 * rate₂ t * combo t / f₂ t

theorem speed_eq {t : ℝ} (ht : regular t) : speed t = slope t :=
  (slope_eq t ht).symm

theorem speed_scaled {t : ℝ} (ht : regular t) : speed t = r (radialMap t) / 10 / f₁ t := by
  rw [speed, (W_derivative ht).deriv, first_profile]

theorem speed_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt speed (E (radialMap t) / f₁ t) t := by
  have hf := f₁_pos ht
  refine ((W_second ht).div (f₁_derivative ht) hf.ne').congr_deriv ?_
  rw [(W_derivative ht).deriv, first_profile, second_profile, e_identity _ (radial_interior ht)]
  field_simp

theorem B₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) : B₁ Y t = speed t * Y := by
  have hd : HasDerivAt (w₁ Y) (2 * deriv targetW t * Y) t :=
    ((W_derivative ht).differentiableAt.hasDerivAt.const_mul 2).mul_const Y
  rw [B₁, hd.deriv, speed]
  ring

theorem B₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) : B₂ Y t = speed (reflected t) * Y := by
  have hd : HasDerivAt (w₂ Y) (-2 * (deriv targetW (reflected t) * -1) * Y) t :=
    (((W_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t
      (ref_deriv t)).const_mul (-2)).mul_const Y
  rw [B₂, hd.deriv, speed, f₂]
  ring

theorem E₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) : E₁ Y t = deriv speed t * Y := by
  have he : B₁ Y =ᶠ[𝓝 t] (fun y => speed y * Y) :=
    (regular_near ht).mono (fun _ hy => B₁_eq hy Y)
  exact ((speed_derivative ht).differentiableAt.hasDerivAt.mul_const Y).congr_of_eventuallyEq
    he |>.deriv

theorem E₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    E₂ Y t = -deriv speed (reflected t) * Y := by
  have he : B₂ Y =ᶠ[𝓝 t] (fun y => speed (reflected y) * Y) :=
    (regular_near ht).mono (fun _ hy => B₂_eq hy Y)
  have hd := (((speed_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t
    (ref_deriv t)).mul_const Y).congr_of_eventuallyEq he
  rw [E₂, hd.deriv, mul_neg_one]

theorem Cform₂_eq (Y : ℝ) : Cform₂ Y = fun t => 2 * combo t * Y / f₂ t := by
  funext t
  unfold Cform₂ w₂ w₁ combo
  ring

theorem Cform₁_eq (Y : ℝ) : Cform₁ Y = Cform₂ Y ∘ reflected := by
  funext t
  simp only [Function.comp_apply, Cform₁, Cform₂, w₁, w₂, f₂, reflect_twice]
  ring

theorem Cform₂_deriv {t : ℝ} (ht : regular t) (Y : ℝ) :
    HasDerivAt (Cform₂ Y)
      (2 * ((-deriv targetW (reflected t) + 2 * deriv targetW t) -
          rate₂ t * combo t) * Y / f₂ t) t := by
  have h₁ := (W_derivative ht).differentiableAt.hasDerivAt
  have h₂ := (W_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have hd : HasDerivAt combo (deriv targetW (reflected t) * -1 + 2 * deriv targetW t) t :=
    h₂.fun_add (h₁.const_mul 2)
  have hf := f₂_pos ht
  rw [Cform₂_eq]
  refine (((hd.const_mul 2).mul_const Y).div (f₂_derivative ht) hf.ne').congr_deriv ?_
  rw [rate₂_eq ht]
  field_simp

theorem Gform₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    Gform₂ Y t = coupling t * Y := by
  rw [Gform₂, (Cform₂_deriv ht Y).deriv, B₂_eq ht, B₁_eq ht, coupling]
  have hf := f₁_pos ht
  have hv := f₂_pos ht
  have he : f₁ (reflected t) = f₂ t := rfl
  unfold speed
  rw [he]
  field_simp
  ring

theorem Gform₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    Gform₁ Y t = -coupling (reflected t) * Y := by
  have hr := reflected_regular ht
  have hd := (Cform₂_deriv hr Y).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have he := Gform₂_eq hr Y
  rw [Gform₂, B₂_eq hr, B₁_eq hr, reflect_twice, lam₃_reflect] at he
  rw [Gform₁, Cform₁_eq, hd.deriv, B₁_eq ht, B₂_eq ht]
  linarith only [he]

theorem coupling_scaled {t : ℝ} (ht : regular t) : coupling t = L (radialMap t) / f₂ t := by
  have hf := f₁_pos ht
  have hv := f₂_pos ht
  have he : f₁ (reflected t) = f₂ t := rfl
  have hw : targetW (reflected t) = profile (1 - radialMap t) := by
    rw [targetW, Function.comp_apply, refl_x ht]
  rw [coupling, combo, hw, speed_scaled ht, speed_scaled (reflected_regular ht),
    he, refl_x ht, rate₂_eq ht, l_identity _ (radial_interior ht),
    lambda_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold lam₃ d₁ d₂ d₃ targetW
  simp only [Function.comp_apply]
  field_simp

/-! ## Inversion and the four-variable tilt minimum -/

/-- The value of the inverse symmetric 2×2 matrix on the given slopes. -/
def cost (R c A u v : ℝ) : ℝ :=
  (A * u^2 - 2*c*u*v + R*v^2) / (R*A - c^2)

/-- Section 5, in the signed normal pairs (−η₁,ξ₂) and (−η₂,−ξ₁). -/
def Qw (t Y₁ Y₂ : ℝ) : ℝ :=
  B₁ Y₁ t ^ 2 + B₂ Y₂ t ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (E₁ Y₁ t) (Gform₂ Y₁ t) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (E₂ Y₂ t) (-Gform₁ Y₂ t)

theorem cost_scale (R c A u v Y : ℝ) :
    cost R c A (u*Y) (v*Y) = cost R c A u v * Y^2 := by
  unfold cost
  ring

theorem cost_reflect (R c A u v : ℝ) :
    cost R (-c) A (-u) v = cost R c A u v := by
  unfold cost
  rw [neg_sq, neg_sq]
  ring

private theorem cost_rescale (R c A u v f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    cost R (c/(f*g)) A (u/f) (v/g) =
      (A*u^2/f^2 + R*v^2/g^2 - 2*c*u*v/(f^2*g^2)) / (A*R - c^2/(f^2*g^2)) := by
  unfold cost
  rw [div_pow c, mul_pow, mul_comm R A]
  congr 1
  field_simp
  ring

/-- The rational certificate density and the inverse tilt cost have
exactly the same normalization. -/
theorem first_block {t : ℝ} (ht : regular t) :
    speed t ^ 2 - cost (rad₁ t) (off₁ t) (ang₁ t) (deriv speed t) (coupling t) = radialH t := by
  have hx := radial_interior ht
  have hs := (pos hx).1
  rw [speed_scaled ht, rad₁_eq ht, ang₁_eq ht, off₁_eq ht, (speed_derivative ht).deriv,
    coupling_scaled ht, cost_rescale _ _ _ _ _ _ _ (f₁_pos ht) (f₂_pos ht), div_pow,
    f₁_sq ht, f₂_sq ht, radialH, orbit_identity _ hx, ← density_identity _ hx,
    ← blockDensity_identity _ hx]
  unfold blockDensity
  rw [determinant_identity _ hx]
  exact (show ∀ a : ℝ, a = a * 2 / s (radialMap t) * (s (radialMap t) / 2)
    from fun a => by field_simp) _

/-- Circular polarization before any angular integration. -/
theorem pointwise (t : ℝ) (ht : regular t) (Y₁ Y₂ : ℝ) :
    Qw t Y₁ Y₂ = radialH t * Y₁^2 + radialH (Real.pi - t) * Y₂^2 := by
  change Qw t Y₁ Y₂ = radialH t * Y₁^2 + radialH (reflected t) * Y₂^2
  rw [Qw, B₁_eq ht, B₂_eq ht, E₁_eq ht, E₂_eq ht, Gform₁_eq ht, Gform₂_eq ht,
    rad₂_eq ht, ang₂_eq, off₂_eq ht, neg_mul, neg_mul, neg_neg, cost_reflect,
    cost_scale, cost_scale, ← first_block ht, ← first_block (reflected_regular ht)]
  ring

/-- Positive definite blocks with both slope components calculated
from the target functions. Positivity is a proved fact of the reference. -/
def firstBlock (t : ℝ) (ht : regular t) (Y₁ : ℝ) : Radial.Block :=
  ⟨rad₁ t, off₁ t, ang₁ t, E₁ Y₁ t, Gform₂ Y₁ t, rad₁_pos ht, det₁_pos ht⟩

def secondBlock (t : ℝ) (ht : regular t) (Y₂ : ℝ) : Radial.Block :=
  ⟨rad₂ t, off₂ t, ang₂ t, E₂ Y₂ t, -Gform₁ Y₂ t,
    (rad₂_eq ht).symm ▸ rad₁_pos (reflected_regular ht), det₂_pos ht⟩

theorem Qw_eq_minimized (t : ℝ) (ht : regular t) (Y₁ Y₂ : ℝ) :
    Qw t Y₁ Y₂ = Radial.minimized (B₁ Y₁ t) (B₂ Y₂ t)
      (firstBlock t ht Y₁) (secondBlock t ht Y₂) := rfl

theorem pointwise_minimum (t : ℝ) (ht : regular t) (Y₁ Y₂ : ℝ) :
    let T := Radial.tilt (B₁ Y₁ t) (B₂ Y₂ t) (firstBlock t ht Y₁) (secondBlock t ht Y₂)
    let H := radialH t * Y₁^2 + radialH (Real.pi - t) * Y₂^2
    (∀ a b c d : ℝ, H ≤ T a b c d) ∧ (∃ a b c d : ℝ, T a b c d = H) := by
  rw [← pointwise t ht, Qw_eq_minimized t ht]
  exact Radial.tilt_minimum _ _ _ _


/-! ## Angular and radial derivatives in the Section 5 formula

The first argument of u and v is the spin parameter and the second is
the radial time. All K derivatives in this version are differentiations
of the functions supplied, rather than substituted values of KY₁ and KY₂.
-/

def spinB (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (u σ) t / (2 * f t)

def spinC₁ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  (deriv (fun z => u z t) σ - 2 * v σ t) / f₁ t

def spinC₂ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  (deriv (fun z => v z t) σ + 2 * u σ t) / f₂ t

def spinG₁ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (spinC₁ u v σ) t -
    (deriv (fun z => spinB f₁ u z t) σ - lam₃ t * spinB f₂ v σ t)

def spinG₂ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (spinC₂ u v σ) t -
    (deriv (fun z => spinB f₂ v z t) σ + lam₃ t * spinB f₁ u σ t)

def spinQ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) : ℝ :=
  spinB f₁ u σ t ^ 2 + spinB f₂ v σ t ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (deriv (spinB f₁ u σ) t) (spinG₂ u v σ t) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (deriv (spinB f₂ v σ) t) (-spinG₁ u v σ t)

variable {y₁ y₂ : ℝ → ℝ} {σ t : ℝ}

theorem spinC₁_eq (h₁ : HasDerivAt y₁ (y₂ σ) σ) :
    spinC₁ (w₁ ∘ y₁) (w₂ ∘ y₂) σ = Cform₁ (y₂ σ) := by
  funext t
  have h : HasDerivAt (fun z => (w₁ ∘ y₁) z t) (w₁ (y₂ σ) t) σ :=
    h₁.const_mul (2 * targetW t)
  unfold spinC₁
  rw [h.deriv]
  rfl

theorem spinC₂_eq (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinC₂ (w₁ ∘ y₁) (w₂ ∘ y₂) σ = Cform₂ (y₁ σ) := by
  funext t
  have h : HasDerivAt (fun z => (w₂ ∘ y₂) z t) (w₂ (-y₁ σ) t) σ :=
    h₂.const_mul (-2 * targetW (reflected t))
  unfold spinC₂
  rw [h.deriv]
  rfl

theorem spinG₁_eq (ht : regular t) (h₁ : HasDerivAt y₁ (y₂ σ) σ) :
    spinG₁ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Gform₁ (y₂ σ) t := by
  have h : HasDerivAt (fun z => spinB f₁ (w₁ ∘ y₁) z t) (B₁ (y₂ σ) t) σ := by
    change HasDerivAt (fun z => B₁ (y₁ z) t) _ _
    simp only [B₁_eq ht]
    exact h₁.const_mul _
  unfold spinG₁
  rw [spinC₁_eq h₁, h.deriv]
  rfl

theorem spinG₂_eq (ht : regular t) (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinG₂ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Gform₂ (y₁ σ) t := by
  have h : HasDerivAt (fun z => spinB f₂ (w₂ ∘ y₂) z t) (B₂ (-y₁ σ) t) σ := by
    change HasDerivAt (fun z => B₂ (y₂ z) t) _ _
    simp only [B₂_eq ht]
    exact h₂.const_mul _
  unfold spinG₂
  rw [spinC₂_eq h₂, h.deriv]
  rfl

theorem spinQ_eq (ht : regular t) (h₁ : HasDerivAt y₁ (y₂ σ) σ)
    (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinQ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Qw t (y₁ σ) (y₂ σ) := by
  unfold spinQ
  rw [spinG₁_eq ht h₁, spinG₂_eq ht h₂]
  rfl

theorem spin_pointwise (ht : regular t) (h₁ : HasDerivAt y₁ (y₂ σ) σ)
    (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinQ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t =
      radialH t * (y₁ σ)^2 + radialH (Real.pi - t) * (y₂ σ)^2 :=
  (spinQ_eq ht h₁ h₂).trans (pointwise t ht _ _)

/-- No choice of a unit amplitude or preferred initial phase is needed. -/
theorem spin_harmonic (t : ℝ) (ht : regular t) (A θ σ : ℝ) :
    spinQ (w₁ ∘ (fun z => A * Real.sin (z + θ)))
      (w₂ ∘ (fun z => A * Real.cos (z + θ))) σ t =
    radialH t * (A * Real.sin (σ + θ))^2 +
      radialH (Real.pi - t) * (A * Real.cos (σ + θ))^2 := by
  have hd := (hasDerivAt_id' σ).add_const θ
  refine spin_pointwise (σ := σ) (y₁ := fun z => A * Real.sin (z + θ))
    (y₂ := fun z => A * Real.cos (z + θ)) ht ?_ ?_
  · simpa using hd.sin.const_mul A
  · simpa using hd.cos.const_mul A


/-! ## Jets at the two endpoints

The quotient defining speed has a removable singularity at zero.
The endpoint data below refer to its continuous extension slope.
The jets of W use ordinary derivatives on an open neighborhood.
-/

private theorem radial_open {t : ℝ}
    (h : Real.sin (t/2) + Real.cos (t/2) ≠ 0) :
    HasDerivAt radialMap (s (radialMap t)/2) t := by
  have hd := (hasDerivAt_id' t).div_const 2
  refine (hd.sin.div (hd.sin.add hd.cos) h).congr_deriv ?_
  unfold s radialMap
  simp only [Pi.add_apply]
  field_simp
  ring

theorem target_smooth {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) Real.pi) (n : ℕ) :
    ContDiffAt ℝ n targetW t := by
  have hd : ContDiffAt ℝ n radialMap t := by
    unfold radialMap
    exact ((contDiffAt_id.div_const 2).sin).div
      (((contDiffAt_id.div_const 2).sin).add ((contDiffAt_id.div_const 2).cos))
        (radial_den (Set.Icc_subset_uIcc ht)).ne'
  have hp : ContDiff ℝ n profile := by unfold profile; fun_prop
  exact hp.contDiffAt.comp t hd

theorem W_closed_jet {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) Real.pi) :
    HasDerivAt targetW (r (radialMap t)/10) t ∧
    HasDerivAt (deriv targetW) (u (radialMap t)/20) t := by
  have ht' := Set.Icc_subset_uIcc ht
  have h₁ : Differentiable ℝ profile := by unfold profile; fun_prop
  have h₂ : Differentiable ℝ (dot profile) := by
    rw [show dot profile = fun y => r y / 10 from funext first_profile]
    unfold r
    fun_prop
  rw [← first_profile, ← second_profile]
  refine ⟨dot_radial ht' (h₁ _), ?_⟩
  have hc : Continuous (fun y : ℝ => Real.sin (y/2) + Real.cos (y/2)) := by fun_prop
  apply (dot_radial ht' (h₂ _)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually_ne (radial_den ht').ne'] with y hy
  exact (((h₁ _).hasDerivAt.comp y (radial_open hy)).congr_deriv (mul_comm _ _)).deriv

theorem W_left :
    targetW 0 = 0 ∧ HasDerivAt targetW 0 0 ∧ HasDerivAt (deriv targetW) (-18/5) 0 := by
  obtain ⟨hd,he⟩ := W_closed_jet (t := 0) ⟨le_rfl,Real.pi_pos.le⟩
  refine ⟨?_,hd.congr_deriv ?_,he.congr_deriv ?_⟩
  · simpa only [targetW, Function.comp_apply, radial_zero] using profile_endpoints.1
  · norm_num [radial_zero,r]
  · norm_num [radial_zero,u]

theorem W_right :
    targetW Real.pi = 0 ∧ HasDerivAt targetW 1 Real.pi ∧
      HasDerivAt (deriv targetW) 0 Real.pi := by
  obtain ⟨hd,he⟩ := W_closed_jet (t := Real.pi) ⟨Real.pi_pos.le,le_rfl⟩
  refine ⟨?_,hd.congr_deriv ?_,he.congr_deriv ?_⟩
  · simpa only [targetW, Function.comp_apply, radial_pi] using profile_endpoints.2
  · norm_num [radial_pi,r]
  · norm_num [radial_pi,u]

theorem speed_limit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) Real.pi) :
    Tendsto speed (𝓝[Set.Ioo 0 Real.pi] t) (𝓝 (slope t)) := by
  have hh := (slope_continuous t (Set.Icc_subset_uIcc ht)).mono
    (show Set.Ioo (0:ℝ) Real.pi ⊆ Set.uIcc 0 Real.pi from
      Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc)
  refine hh.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (speed_eq hy).symm

theorem B₁_limit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) Real.pi) (Y : ℝ) :
    Tendsto (B₁ Y) (𝓝[Set.Ioo 0 Real.pi] t) (𝓝 (slope t * Y)) := by
  refine ((speed_limit ht).mul_const Y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (B₁_eq hy Y).symm

theorem B₂_limit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) Real.pi) (Y : ℝ) :
    Tendsto (B₂ Y) (𝓝[Set.Ioo 0 Real.pi] t) (𝓝 (slope (reflected t) * Y)) := by
  have hr : reflected t ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hf : Tendsto reflected (𝓝[Set.Ioo 0 Real.pi] t) (𝓝[Set.Ioo 0 Real.pi] (reflected t)) :=
    ((ref_deriv t).continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun _ hy => reflected_regular hy)
  refine (((speed_limit hr).comp hf).mul_const Y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (B₂_eq hy Y).symm

end Twisted.PolarCalculation
end

import Twisted.RadialIntegral

/-!
# The inverse block and the certified rational function in Section 6

The functions a and b are the squared orbit coefficients in the rational
coordinate x. The operation dot denotes differentiation with rate
(x² + (1-x)²)/2. Theorem orbit_identity derives the integer density from
a, b and the radial profile by differentiation and inversion of the
two-dimensional block. The final integral ignores the two singular
endpoints. The identification with chart curvature is separate.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Radial.Scaled

def s (x : ℝ) := x^2 + (1-x)^2
def F (x : ℝ) := 4*(1-x)^2 + x^2
def G (x : ℝ) := 4*x^2 + (1-x)^2
def P (x : ℝ) := s x ^ 2 + 2*x^2*(1-x)^2
def U (x : ℝ) := x^2*F x
def V (x : ℝ) := (1-x)^2*G x
def H (x : ℝ) :=
  let y := 1-x
  4*y^12 + 146*x^2*y^10 + 958*x^4*y^8 + 2258*x^6*y^6 + 2266*x^8*y^4 + 1232*x^10*y^2 + 336*x^12
def R (x : ℝ) :=
  let y := 1-x
  148*y^10 + 366*x^2*y^8 + 352*x^4*y^6 + 180*x^6*y^4 + 52*x^8*y^2 + 6*x^10
/-- Five times the original radial profile. -/
def W (x : ℝ) := 5*profile x
def p (x : ℝ) := (1-x)^3*s x*(x^2+2*(1-x)^2)
def q (x : ℝ) := -x^3*s x*(2*x^2+(1-x)^2)
def r (x : ℝ) := (-72)*x - 27*x^2 - 114*x^3 + 9637*x^4 - 47324*x^5 + 110180*x^6 -
  148200*x^7 + 118410*x^8 - 52380*x^9 + 9900*x^10
def u (x : ℝ) := (-72) + 90*x - 378*x^2 + 39124*x^3 - 314400*x^4 + 1211416*x^5 -
  2832800*x^6 + 4344240*x^7 - 4440780*x^8 + 2936400*x^9 - 1140840*x^10 + 198000*x^11
def e (x : ℝ) := u x*x*F x*P x - 2*p x*r x
def l (x : ℝ) :=
  let y := 1-x
  (-r y)*y*G x*F x*P x + 4*(F x-y^2)*r x*y*G x*P x-4*q x*F x*(W y+2*W x)
def c (x : ℝ) := -p x*(3*U x+P x-V x)*(1-x)*G x+2*q x*(U x-P x)*x*F x
def numerator (x : ℝ) :=
  let y := 1-x
  4*(r x)^2*(P x)^2*x^2*y^8*F x*s x*H x - 4*(e x)^2*(4*y^2+5*x^2)*y^6*(G x)^2*(P x)^2 -
    R x*(l x)^2*x^4*y^2+4*c x*e x*l x*P x
def denominator (x : ℝ) := 200*(F x)^2*P x*(s x)^2*H x

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem denominator_identity (x : ℝ) : denominator x = horner denCoeffs x := by
  simp only [denominator, F, P, s, H, horner, denCoeffs, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem numerator_identity (x : ℝ) :
    numerator x = x^4 * (1-x)^8 * horner numCoeffs x := by
  simp only [numerator, R, e, c, l, U, V, W, profile, p, q, r, u, F, G, P, s, H, horner,
    numCoeffs, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

set_option maxHeartbeats 0 in
/-- The two polynomial derivative identities. With dx/dt=s/2, these
are ten times the first and twenty times the second radial derivative. -/
theorem r_identity (x : ℝ) : r x = s x * deriv W x := by
  have hw : W = fun x : ℝ =>
      (-36)*x^2 - 57*x^3 - 78*x^4 + 1871*x^5 - 4665*x^6 + 5070*x^7 - 2655*x^8 + 550*x^9 := by
    funext t
    unfold W profile
    ring
  rw [hw]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field, deriv_pow_field]
  norm_num [r, s]
  ring

set_option maxHeartbeats 0 in
theorem u_identity (x : ℝ) : u x = s x * deriv r x := by
  have he : deriv (HMul.hMul (-72:ℝ)) x = -72 := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-72 : ℝ)).deriv
  unfold r
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field, deriv_pow_field, he]
  norm_num [u, s]
  ring

/-- The additional factor x⁴(1-x)⁸ cancels in the interior. -/
def density (x : ℝ) := numerator x / (x^4 * (1-x)^8 * denominator x)

theorem density_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    density x = referenceDensity x := by
  have hp : 0 < x^4 * (1-x)^8 := by
    have : 0 < x := hx.1
    have : 0 < 1-x := sub_pos.mpr hx.2
    positivity
  unfold density referenceDensity
  rw [numerator_identity, denominator_identity, mul_div_mul_left _ _ hp.ne']

open MeasureTheory
theorem scaled_gain : (111 : ℝ)/100 < 72/5 + ∫ x in (0 : ℝ)..1, density x := by
  have he : (∫ x in (0 : ℝ)..1, density x) = ∫ x in (0 : ℝ)..1, referenceDensity x := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hne hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact density_identity x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  rw [he]
  exact certified_integral_gain

/-- The squared coefficients of the orbit metric in the x variable. -/
def a (x : ℝ) := U x / P x
def b (x : ℝ) := V x / P x

/-- Scaled entries of the inverse block. Here c/(x F y G P²) denotes
f₁ f₂ times the off-diagonal, E = f₁ P' and L = f₂ L of Section 6. -/
def A₁ (x : ℝ) := 4*(1-x)^2*(4*(1-x)^2+5*x^2) / (F x * G x)
def R₁ (x : ℝ) := R x * (1-x)^2 / (4*(F x)^2*(P x)^2)
def C (x : ℝ) := c x / (x*F x*(1-x)*G x*(P x)^2)
def Δ (x : ℝ) := s x*(1-x)^4*H x / ((F x)^2*(G x)^3*(P x)^2)
def E (x : ℝ) := e x / (20*x*F x*P x)
def L (x : ℝ) := l x / (10*(1-x)*G x*F x*P x)

def blockDensity (x : ℝ) :=
  let loss := (A₁ x*(E x)^2/a x + R₁ x*(L x)^2/b x -
      2*C x*E x*L x/(a x*b x)) / Δ x
  ((r x/10)^2/a x - loss) * 2/s x

theorem pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < s x ∧ 0 < F x ∧ 0 < G x ∧ 0 < P x ∧ 0 < H x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  dsimp [F,G,P,s,H]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity

set_option maxHeartbeats 0 in
theorem blockDensity_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    blockDensity x = density x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [blockDensity, A₁, R₁, E, L, C, Δ, a, b, U, V, density, numerator, denominator]
  field_simp
  ring

set_option maxHeartbeats 0 in
theorem determinant_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Δ x = A₁ x * R₁ x - (C x)^2 / (a x * b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [A₁, R₁, C, Δ, a, b, U, V]
  field_simp
  dsimp [c, p, q, U, V, R, H, P, F, G, s]
  ring

theorem determinant_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < A₁ x * R₁ x - (C x)^2 / (a x * b x) := by
  rw [← determinant_identity x hx]
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  unfold Δ
  positivity

def p₁ (x : ℝ) := p x / (x*F x*P x)
def p₂ (x : ℝ) := q x / ((1-x)*G x*P x)

theorem c_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    C x = -(3*a x+1-b x)*p₁ x + 2*(a x-1)*p₂ x := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [C, c, p₁, p₂, a, b]
  field_simp

theorem e_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    E x = u x / 20 - p₁ x * (r x / 10) := by
  have h₀ : 0 < x := hx.1
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [E, e, p₁]
  field_simp
  ring

theorem l_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    L x = -r (1-x)/10 + (4-4*(1-x)^2/F x)*(r x/10) -
      2*p₂ x*(profile (1-x)+2*profile x) := by
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [L, l, p₂, W]
  field_simp
  ring

/-- Time differentiation in the radial coordinate x. -/
def dot (f : ℝ → ℝ) (x : ℝ) := s x / 2 * deriv f x

theorem first_profile (x : ℝ) : dot profile x = r x / 10 := by
  rw [r_identity]
  unfold dot W
  rw [deriv_const_mul_field]
  ring

theorem second_profile (x : ℝ) : dot (dot profile) x = u x / 20 := by
  rw [show dot profile = fun t => r t / 10 from funext first_profile, u_identity]
  unfold dot
  rw [deriv_div_const]
  ring

private theorem one_sub_deriv (x : ℝ) : deriv (HSub.hSub (1:ℝ)) x = -1 :=
  ((hasDerivAt_id' x).const_sub (1:ℝ)).deriv

set_option maxHeartbeats 0 in
theorem p₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    p₁ x = dot a x / (2*a x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold p₁ p dot a U P F s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  ring

set_option maxHeartbeats 0 in
theorem p₂_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    p₂ x = dot b x / (2*b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold p₂ q dot b V P G s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  ring

set_option maxHeartbeats 0 in
theorem R₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    R₁ x = -dot p₁ x - p₁ x ^ 2 := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold R₁ dot p₁ p P F s
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by positivity)]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    one_sub_deriv, deriv_const, deriv_id'']
  norm_num
  field_simp
  dsimp [R]
  ring

set_option maxHeartbeats 0 in
theorem A₁_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    A₁ x = (2*a x*(b x+1-a x) - (a x+1-b x)*(a x+b x-1))/(a x*b x) := by
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [A₁, a, b, U, V]
  field_simp
  dsimp [G,F,P,s]
  ring

theorem lambda_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    4*(1-x)^2/F x = (a x+b x-1)/a x := by
  have h₀ : 0 < x := hx.1
  obtain ⟨hs,hF,hG,hP,hH⟩ := pos hx
  dsimp only [a, b, U, V]
  field_simp
  dsimp [G,F,P,s]
  ring

/-- Section 6 in terms of the squared orbit coefficients, the radial
profile and the differentiation operator in the x coordinate. The
nonzero determinant is proved above. No polynomial coefficients from
the interval certificate enter this definition. -/
def orbitDensity (x : ℝ) :=
  let first := fun z : ℝ => dot a z / (2*a z)
  let second := dot b x / (2*b x)
  let radial := -dot first x - first x ^ 2
  let angular := (2*a x*(b x+1-a x) - (a x+1-b x)*(a x+b x-1))/(a x*b x)
  let off := -(3*a x+1-b x)*first x + 2*(a x-1)*second
  let slope := dot (dot profile) x - first x * dot profile x
  let mixed := -dot profile (1-x) + (4-(a x+b x-1)/a x)*dot profile x -
      2*second*(profile (1-x)+2*profile x)
  let det := angular*radial - off^2/(a x*b x)
  let loss := (angular*slope^2/a x + radial*mixed^2/b x -
      2*off*slope*mixed/(a x*b x)) / det
  ((dot profile x)^2/a x - loss) * 2/s x

open Filter
open scoped Topology

set_option maxHeartbeats 0 in
theorem orbit_identity (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    orbitDensity x = referenceDensity x := by
  have he : p₁ =ᶠ[𝓝 x] (fun z : ℝ => dot a z / (2*a z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using p₁_identity t ht
  have hd : dot p₁ x = dot (fun z : ℝ => dot a z / (2*a z)) x := by
    exact congrArg (fun y => s x/2*y) he.deriv_eq
  rw [← density_identity x hx, ← blockDensity_identity x hx]
  dsimp only [orbitDensity, blockDensity]
  rw [determinant_identity x hx, A₁_identity x hx, R₁_identity x hx,
    c_identity x hx, e_identity x hx, l_identity x hx, lambda_identity x hx,
    hd, p₁_identity x hx, p₂_identity x hx, second_profile, first_profile x,
    first_profile (1-x), neg_div]

theorem orbit_integral :
    (∫ x in (0 : ℝ)..1, orbitDensity x) = ∫ x in (0 : ℝ)..1, referenceDensity x := by
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hne hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  exact orbit_identity x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩

/-- A lower bound for the orbit expression prior to polynomial expansion. -/
theorem orbit_gain : (111 : ℝ)/100 < 72/5 + ∫ x in (0 : ℝ)..1, orbitDensity x := by
  rw [orbit_integral]
  exact certified_integral_gain

end Twisted.Radial.Scaled
end

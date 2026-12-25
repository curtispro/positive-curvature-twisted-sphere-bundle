import Mathlib

/-! The section 7 phase on a full oscillation. A bounded real primitive
    avoids a choice of longitude chart or branch at a turning point. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Real

def phaseAngle (z y m : ℝ) : ℝ :=
  Real.arctan (-z * y / (y^2 + m^2 + m))

private theorem phase_deriv_algebra {z y m : ℝ} (hm : 0 < m)
    (hs : z^2 + y^2 + m^2 = 1) :
    1 / (1 + (-z*y/(y^2+m^2+m))^2) *
      (((-(2*y)*y + -z*(-2*z))*(y^2+m^2+m) - (-z*y)*(2*y*(-2*z))) /
       (y^2+m^2+m)^2) = 2 * (m / (y^2+m^2) - 1) := by
  have hd : 0 < y^2 + m^2 + m := by positivity
  have hw : 0 < y^2 + m^2 := by positivity
  have ha : (y^2+m^2+m)^2 + (-z*y)^2 = (y^2+m^2)*(1+m)^2 := by
    linear_combination y^2 * hs
  have hb : (-(2*y)*y + -z*(-2*z))*(y^2+m^2+m) - (-z*y)*(2*y*(-2*z)) =
      2*(m-(y^2+m^2))*(1+m)^2 := by
    linear_combination 2*(m+m^2-y^2) * hs
  have hr : 1 + (-z*y/(y^2+m^2+m))^2 =
      (y^2+m^2)*(1+m)^2 / (y^2+m^2+m)^2 := by
    rw [← ha, add_div, div_self (by positivity : (y^2+m^2+m)^2 ≠ 0),div_pow]
  rw [hb,hr]
  field_simp

theorem phaseAngle_hasDerivAt {z y : ℝ → ℝ} {m t : ℝ} (hm : 0 < m)
    (hs : z t ^ 2 + y t ^ 2 + m^2 = 1) (hz : HasDerivAt z (2 * y t) t)
    (hy : HasDerivAt y (-2 * z t) t) :
    HasDerivAt (fun s => phaseAngle (z s) (y s) m)
      (2 * (m / (y t ^ 2 + m^2) - 1)) t := by
  have hN := hz.fun_neg.fun_mul hy
  have hD := ((hy.fun_pow 2).add_const (m^2)).add_const m
  have h := (hN.fun_div hD (by dsimp; positivity)).arctan
  apply h.congr_deriv
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using phase_deriv_algebra hm hs

variable {z y : ℝ → ℝ} {m : ℝ}

private theorem phase_const
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t) (t : ℝ) :
    y t * cos (2*t) + z t * sin (2*t) = y 0 := by
  let f := fun u => y u * cos (2*u) + z u * sin (2*u)
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have h := (hasDerivAt_id' u).const_mul 2
    apply (((hy u).fun_mul h.cos).fun_add ((hz u).fun_mul h.sin)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simpa [f] using he

theorem phase_return
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t) :
    z π = z 0 ∧ y π = y 0 := by
  have h := phase_const (z := fun u => -y u) (y := z)
    (fun u => (hy u).fun_neg.congr_deriv (by ring))
    (fun u => (hz u).congr_deriv (by ring)) π
  simpa using And.intro h (phase_const hz hy π)

theorem phase_turn
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t) :
    ∃ t ∈ Set.Icc 0 π, y t = 0 := by
  have hp := Real.pi_pos
  have he : y (π/2) = -y 0 := by
    have hs := phase_const hz hy (π/2)
    rw [show 2*(π/2) = π by ring,cos_pi,sin_pi] at hs
    linarith
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  have h : 0 ∈ y '' Set.Icc 0 (π/2) := by
    rcases le_total (y 0) 0 with h | h
    · exact intermediate_value_Icc (by linarith) hc.continuousOn ⟨h, by linarith⟩
    · exact intermediate_value_Icc' (by linarith) hc.continuousOn ⟨by linarith, h⟩
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,he⟩

theorem phase_integral (hm : 0 < m)
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t) :
    (∫ t in (0:ℝ)..π, m / (y t ^ 2 + m^2)) = π := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  have hf : Continuous (fun t => m / (y t ^ 2 + m^2)) := by
    exact continuous_const.div ((hc.pow 2).add continuous_const) (fun _ => by positivity)
  have hd (u : ℝ) : HasDerivAt
      (fun s => phaseAngle (z s) (y s) m / 2 + s) (m / (y u ^ 2 + m^2)) u := by
    apply (((phaseAngle_hasDerivAt hm (hs u) (hz u) (hy u)).div_const 2).fun_add
      (hasDerivAt_id' u)).congr_deriv
    ring
  obtain ⟨hp,hq⟩ := phase_return hz hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hf.intervalIntegrable _ _),hp,hq]
  ring


variable {χ : ℝ → ℝ}

theorem phase_integral_nonneg (y : ℝ → ℝ) (hm : 0 ≤ m)
    (hn : ∀ u, 0 ≤ χ u) :
    0 ≤ ∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2) := by
  exact intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
    (fun _ => div_nonneg (mul_nonneg (hn _) hm) (by positivity))

theorem phase_integral_le (hm : 0 < m)
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (hc : Continuous χ) (hle : ∀ u, χ u ≤ 1) :
    (∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)) ≤ π := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  have cw : Continuous (fun t => y t ^ 2 + m^2) := (cy.pow 2).add continuous_const
  have hw : ∀ t, y t ^ 2 + m^2 ≠ 0 := fun _ => by positivity
  have cf := ((hc.comp cw).mul (continuous_const (y := m))).div cw hw
  have cg := (continuous_const (y := m)).div cw hw
  apply le_trans _ (phase_integral hm hs hz hy).le
  apply intervalIntegral.integral_mono_on Real.pi_pos.le
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)
  intro u _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_left hm.le (hle _)

theorem phase_integral_lt (hm : 0 < m)
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (hc : Continuous χ) (hle : ∀ u, χ u ≤ 1) (hlt : χ (m^2) < 1) :
    (∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)) < π := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  have cw : Continuous (fun t => y t ^ 2 + m^2) := (cy.pow 2).add continuous_const
  have hw : ∀ t, y t ^ 2 + m^2 ≠ 0 := fun _ => by positivity
  have cf := ((hc.comp cw).mul (continuous_const (y := m))).div cw hw
  have cg := (continuous_const (y := m)).div cw hw
  apply lt_of_lt_of_eq _ (phase_integral hm hs hz hy)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos cf.continuousOn cg.continuousOn
  · intro u _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_left hm.le (hle _)
  · obtain ⟨u,hu,he⟩ := phase_turn hz hy
    refine ⟨u,hu,?_⟩
    change χ (y u ^ 2 + m^2) * m / (y u ^ 2 + m^2) < m / (y u ^ 2 + m^2)
    simp only [he,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact div_lt_div_of_pos_right (mul_lt_of_lt_one_left hm hlt) (by positivity)

theorem phase_integral_plateau (hm : 0 < m)
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (h : ∀ u ∈ Set.Icc (m^2) 1, χ u = 1) :
    (∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)) = π := by
  have he (t : ℝ) : χ (y t ^ 2 + m^2) = 1 := by
    apply h
    exact ⟨le_add_of_nonneg_left (sq_nonneg _), by linarith [hs t,sq_nonneg (z t)]⟩
  simp_rw [he,one_mul]
  exact phase_integral hm hs hz hy


/-- The westward oscillation has the opposite sign and the same denominator.
At m = 0 the entire integrand is zero. -/
theorem phase_abs (m : ℝ) (y : ℝ → ℝ) (hn : ∀ u, 0 ≤ χ u) :
    |∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)| =
      ∫ t in (0:ℝ)..π, χ (y t ^ 2 + |m|^2) * |m| / (y t ^ 2 + |m|^2) := by
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (phase_integral_nonneg y h hn)]
  · rw [abs_of_nonpos h]
    have hh := phase_integral_nonneg y (neg_nonneg.mpr h) hn
    simp only [neg_sq,mul_neg,neg_div,intervalIntegral.integral_neg] at hh ⊢
    exact abs_of_nonpos (neg_nonneg.mp hh)

theorem phase_abs_le
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (hc : Continuous χ) (hn : ∀ u, 0 ≤ χ u) (hle : ∀ u, χ u ≤ 1) :
    |∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)| ≤ π := by
  by_cases h : m = 0
  · simp [h,Real.pi_pos.le]
  rw [phase_abs m y hn]
  exact phase_integral_le (abs_pos.mpr h) (fun t => by rw [sq_abs]; exact hs t) hz hy hc hle

theorem phase_abs_lt
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (hc : Continuous χ) (hn : ∀ u, 0 ≤ χ u) (hle : ∀ u, χ u ≤ 1) (hlt : χ (m^2) < 1) :
    |∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)| < π := by
  by_cases h : m = 0
  · simp [h,Real.pi_pos]
  rw [phase_abs m y hn]
  exact phase_integral_lt (abs_pos.mpr h) (fun t => by rw [sq_abs]; exact hs t) hz hy hc hle
    (by rwa [sq_abs])

theorem phase_abs_plateau (hm : m ≠ 0)
    (hs : ∀ t, z t ^ 2 + y t ^ 2 + m^2 = 1)
    (hz : ∀ t, HasDerivAt z (2 * y t) t)
    (hy : ∀ t, HasDerivAt y (-2 * z t) t)
    (hn : ∀ u, 0 ≤ χ u) (h : ∀ u ∈ Set.Icc (m^2) 1, χ u = 1) :
    |∫ t in (0:ℝ)..π, χ (y t ^ 2 + m^2) * m / (y t ^ 2 + m^2)| = π := by
  rw [phase_abs m y hn]
  exact phase_integral_plateau (abs_pos.mpr hm) (fun t => by rw [sq_abs]; exact hs t) hz hy
    (by rwa [sq_abs])

end Twisted.Glide

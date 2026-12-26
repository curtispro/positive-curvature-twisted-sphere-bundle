import FamReturn
import StepPhase

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-! The velocity of the section 7 spin flow in the round quaternionic frame.
    The meridional time change and the longitude correction are both
    differentiated on the ambient space, including both poles. -/
namespace Twisted.Glide
open Return7 Filter

def field (a p : ℝ) (x : Atlas.X) : Atlas.X :=
  (1 + p^2 * cap a (W x))⁻¹ •
    (Hopf.generator x + (p^2 * m x * quotient a (W x)) • leftGen x)

theorem velocity_rate_pos (a p : ℝ) (x : Atlas.X) : 0 < 1 + p^2 * cap a (W x) := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem smooth_leftGen (n : ℕ) : ContDiff ℝ n leftGen := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

variable {a : ℝ}

theorem field_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : Params => field a r.1 r.2) := by
  have hW : ContDiff ℝ n (fun r : Params => W r.2) := (smooth_W n).comp contDiff_snd
  have hp : ContDiff ℝ n (fun r : Params => r.1^2) := contDiff_fst.pow 2
  have hm : ContDiff ℝ n (fun r : Params => m r.2) := (smooth_m n).comp contDiff_snd
  have hR : ContDiff ℝ n (fun r : Params => 1 + r.1^2 * cap a (W r.2)) :=
    contDiff_const.add (hp.mul ((cap_smooth a n).comp hW))
  have hD : ContDiff ℝ n (fun r : Params => r.1^2 * m r.2 * quotient a (W r.2)) :=
    (hp.mul hm).mul ((quotient_smooth ha n).comp hW)
  exact (hR.inv (fun r => (velocity_rate_pos a r.1 r.2).ne')).smul
    (((Hopf.generator_smooth n).comp contDiff_snd).add
      (hD.smul ((smooth_leftGen n).comp contDiff_snd)))

theorem velocity_read (a p : ℝ) (x : Atlas.X) :
    HasDerivAt (fun s => (clock a).read s (p,x)) (1 + p^2 * cap a (W x))⁻¹ 0 := by
  have hc : Continuous (fun s => (clock a).read s (p,x)) :=
    ((clock a).read_smooth 0).continuous.comp (Continuous.prodMk_left (p,x))
  have ht : HasDerivAt (fun u => (clock a).time u (p,x))
      (1 + p^2 * cap a (W x)) ((clock a).read 0 (p,x)) := by
    rw [Clock.read_zero]
    apply ((clock a).derivTime 0 (p,x)).congr_deriv
    simp [clock,track,Hopf.rotate]
  exact HasDerivAt.of_local_left_inverse hc.continuousAt ht
    (velocity_rate_pos a p x).ne' (Eventually.of_forall fun s => (clock a).time_read s (p,x))

theorem glide_deriv (ha : 0 < a) (p : ℝ) (q : Label) :
    HasDerivAt (fun s => (glide a p s q).val)
      (Hopf.generator q.val + (p^2 * m q.val * quotient a (W q.val)) • leftGen q.val) 0 := by
  have hb : HasDerivAt (fun s => bend a s (p,q.val))
      (p^2 * m q.val * quotient a (W q.val)) 0 := by
    apply (elapsed_deriv (drift_smooth ha 0).continuous 0 (p,q.val)).congr_deriv
    simp [drift,track,Hopf.rotate]
  have hg := Hopf.spin_hasDerivAt q 0
  have hl := ((smooth_leftGen 1).differentiable (by simp) (Hopf.spin 0 q).val).hasFDerivAt
  have hd := hl.comp_hasDerivAt 0 hg
  apply ((hb.cos.fun_smul hg).fun_add (hb.sin.fun_smul hd)).congr_deriv
  simp [bend,elapsed,Hopf.spin_zero]

theorem flow_deriv (ha : 0 < a) (p : ℝ) (q : Label) :
    HasDerivAt (fun s => (flow a p s q).val) (field a p q.val) 0 := by
  have hg := glide_deriv ha p q
  have hd : HasDerivAt (fun s => (glide a p s q).val)
      (Hopf.generator q.val + (p^2 * m q.val * quotient a (W q.val)) • leftGen q.val)
      ((clock a).read 0 (p,q.val)) := by rwa [Clock.read_zero]
  exact hd.scomp 0 (velocity_read a p q.val)

@[simp] theorem field_round (a : ℝ) (x : Atlas.X) :
    field a 0 x = Hopf.generator x := by simp [field]

theorem field_tangent (a p : ℝ) (x : Atlas.X) : field a p x ⬝ᵥ x = 0 := by
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct]
  have hK : Hopf.generator x ⬝ᵥ x = 0 := by
    simp [dotProduct,Fin.sum_univ_succ]
    poly_close
  have hL : leftGen x ⬝ᵥ x = 0 := by
    simp [dotProduct,Fin.sum_univ_succ]
    poly_close
  simp only [hK,hL,smul_zero,add_zero]

theorem dot_K (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ Hopf.generator q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (1 + p^2 * m q.val ^ 2 * quotient a (W q.val)) := by
  have hK : Hopf.generator q.val ⬝ᵥ Hopf.generator q.val = 1 := by
    apply Eq.trans _ q.property
    simp [dotProduct,Fin.sum_univ_succ]
    poly_close
  have hL : leftGen q.val ⬝ᵥ Hopf.generator q.val = m q.val := by
    simp [dotProduct,Fin.sum_univ_succ,m]
    poly_close
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  poly_close

theorem dot_K_pos (a p : ℝ) (q : Label) :
    0 < field a p q.val ⬝ᵥ Hopf.generator q.val := by
  rw [dot_K]
  have hw : 0 ≤ W q.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq : 0 ≤ quotient a (W q.val) :=
    div_nonneg (Real.smoothTransition.nonneg _) hw
  exact mul_pos (inv_pos.mpr (velocity_rate_pos _ _ _))
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity))

theorem field_ne_zero (a p : ℝ) (q : Label) : field a p q.val ≠ 0 := by
  intro h
  have hp := dot_K_pos a p q
  rw [h,zero_dotProduct] at hp
  exact lt_irrefl _ hp

theorem dot_I (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ End8.generatorI q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (p^2 * m q.val * quotient a (W q.val)) * z q.val := by
  have hK : Hopf.generator q.val ⬝ᵥ End8.generatorI q.val = 0 := by
    simp [dotProduct,Fin.sum_univ_succ,End8.generatorI]
    poly_close
  have hL : leftGen q.val ⬝ᵥ End8.generatorI q.val = z q.val := by
    simp [dotProduct,Fin.sum_univ_succ,End8.generatorI,z]
    poly_close
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  poly_close

theorem dot_J (a p : ℝ) (q : Label) :
    field a p q.val ⬝ᵥ Gauge9.generatorJ q.val =
      (1 + p^2 * cap a (W q.val))⁻¹ * (p^2 * m q.val * quotient a (W q.val)) * y q.val := by
  have hK : Hopf.generator q.val ⬝ᵥ Gauge9.generatorJ q.val = 0 := by
    simp [dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
    poly_close
  have hL : leftGen q.val ⬝ᵥ Gauge9.generatorJ q.val = y q.val := by
    simp [dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ,y]
    poly_close
  rw [field,smul_dotProduct,add_dotProduct,smul_dotProduct,hK,hL,smul_eq_mul,smul_eq_mul]
  poly_close

end Twisted.Glide

/-! The section 7 phase on a full oscillation. A bounded real primitive
    avoids a choice of longitude chart or branch at a turning point. -/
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
    poly_close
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
    rw [show 2*(π/2) = π by poly_close,cos_pi,sin_pi] at hs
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
    poly_close
  obtain ⟨hp,hq⟩ := phase_return hz hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hf.intervalIntegrable _ _),hp,hq]
  poly_close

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

/-! Exact return phase bounds for the smooth cap on the spin sphere. -/
namespace Twisted.Glide
open Real

theorem spin_energy (q : Label) (s : ℝ) :
    z (Hopf.rotate s q.val) ^ 2 + y (Hopf.rotate s q.val) ^ 2 + m q.val ^ 2 = 1 := by
  have h := unit (Hopf.spin s q)
  change z (Hopf.rotate s q.val) ^ 2 + W (Hopf.rotate s q.val) = 1 at h
  rw [W,m_spin,← add_assoc] at h
  exact h

private theorem drift_eq (a : ℝ) (q : Label) :
    (∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))) =
      ∫ t in (0:ℝ)..π, cap a (y (Hopf.rotate t q.val)^2 + m q.val^2) * m q.val /
        (y (Hopf.rotate t q.val)^2 + m q.val^2) := by
  apply intervalIntegral.integral_congr
  intro t _
  change m q.val * quotient a (W (Hopf.rotate t q.val)) = cap a (y (Hopf.rotate t q.val)^2 + m q.val^2) * m q.val / (y (Hopf.rotate t q.val)^2 + m q.val^2)
  rw [W,m_spin,quotient,← mul_div_assoc,mul_comm]

theorem abs_drift_le (a : ℝ) (q : Label) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| ≤ π := by
  rw [drift_eq]
  exact phase_abs_le (spin_energy q) (dz q.val) (dy q.val) (cap_smooth a 0).continuous
    (fun _ => smoothTransition.nonneg _) (fun _ => smoothTransition.le_one _)

variable {a : ℝ}

theorem abs_drift_lt (ha : 0 < a) (q : Label) (h : m q.val ^ 2 < a) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| < π := by
  rw [drift_eq]
  exact phase_abs_lt (spin_energy q) (dz q.val) (dy q.val) (cap_smooth a 0).continuous
    (fun _ => smoothTransition.nonneg _) (fun _ => smoothTransition.le_one _) (cap_lt ha h)

theorem abs_drift_plateau (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2) :
    |∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))| = π := by
  have hm : m q.val ≠ 0 := by
    intro he
    rw [he] at h
    linarith
  rw [drift_eq]
  exact phase_abs_plateau hm (spin_energy q) (dz q.val) (dy q.val)
    (fun _ => smoothTransition.nonneg _) (fun _ hu => cap_one ha (h.trans hu.1))

theorem drift_plateau_pos (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2)
    (hm : 0 < m q.val) :
    (∫ t in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate t q.val))) = π := by
  rw [drift_eq]
  exact phase_integral_plateau hm (spin_energy q) (dz q.val) (dy q.val)
    (fun _ hu => cap_one ha (h.trans hu.1))

theorem cap_on_plateau (ha : 0 < a) (q : Label) (h : a ≤ m q.val ^ 2) (t : ℝ) :
    cap a (W (Hopf.rotate t q.val)) = 1 := by
  rw [W,m_spin]
  exact cap_one ha (h.trans (le_add_of_nonneg_left (sq_nonneg _)))

end Twisted.Glide

/-! Section 9. Combine the explicit longitude components first, then the
    normal angle, then the collar pullback. The angle and the pullback
    may mix arbitrarily many longitude weights. -/
namespace Twisted.Return7
open Level8 End8

structure Return (φ : SpinFlow) (τ δ : Label → ℝ) (d : ℝ) : Prop where
  start : ∀ q, φ 0 q = q
  flow : ∀ s t q, φ (s+t) q = φ s (φ t q)
  continuousFlow : Continuous (fun z : ℝ × Label => φ z.1 z.2)
  period : ∀ t q, τ (φ t q) = τ q
  defect : ∀ t q, δ (φ t q) = δ q
  bound : ∀ q, |δ q| ≤ 2*Real.pi/d
  large : 5 ≤ d
  equ : ∀ q, φ (τ q) q = L (Real.pi+δ q/2) q

variable {φ : SpinFlow} {τ δ : Label → ℝ} {d : ℝ} {ℓ : ℕ} {G : Label → ℂ}
variable {f g : Label → ℝ}

theorem Return.law (h : Return φ τ δ d) (hℓ : ℓ ≤ 3) :
    Law φ τ (fun q => multiplier ℓ (δ q)) :=
  ⟨h.start,h.flow,h.period,fun t q => congrArg _ (h.defect t q),
    fun q => low_ne hℓ h.large (h.bound q)⟩

theorem Return.mode (h : Return φ τ δ d) (hℓ : Odd ℓ) (hG : Weight ℓ G) :
    Mode φ τ (fun q => multiplier ℓ (δ q)) G := by
  intro q
  rw [h.equ,hG,phase_odd ℓ hℓ]

def Return.solve (h : Return φ τ δ d) (hℓ : ℓ = 3 ∨ ℓ = 1)
    (hG : Weight ℓ G) (hc : Continuous G) : Solution φ (fun q => (G q).re) :=
  (h.mode (by rcases hℓ with rfl|rfl <;> norm_num : Odd ℓ) hG).solve
    (h.law (by omega)) (fun q => hc.comp (h.continuousFlow.comp (Continuous.prodMk_left q)))

def Solution.rewrite (A : Solution φ f) (h : ∀ q, f q = g q) : Solution φ g where
  u := A.u
  v := A.v
  du := A.du
  dv q s := by rw [← h]; exact A.dv q s

def Solution.linear (A : Solution φ f) (B : Solution φ g) (a b : ℝ) :
    Solution φ (fun q => a * f q + b * g q) :=
  A.combine B (fun _ => a) (fun _ => b) (fun _ _ => rfl) (fun _ _ => rfl)

def Return.minusAt (h : Return φ τ δ d)
    (P : Label → Label) (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) :
    Solution φ (fun q => minus (P q)) := by
  have hw (j : ℕ) (hj : j = 3 ∨ j = 1) : Weight j (fun q => F j (P q)) := by
    intro u q
    dsimp only
    rw [← he,F_weight hj]
  let A := h.solve (Or.inl rfl) (hw 3 (Or.inl rfl)) ((F_continuous 3).comp hp)
  let B := h.solve (Or.inr rfl) (hw 1 (Or.inr rfl)) ((F_continuous 1).comp hp)
  exact (A.linear B 1 1).rewrite (fun q => by simp [minus])

def Return.plusAt (h : Return φ τ δ d)
    (P : Label → Label) (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) :
    Solution φ (fun q => plus (P q)) := by
  let A := h.minusAt (fun q => Hopf.spin (Real.pi/2) (P q))
    (Hopf.spin_continuous.comp (f := fun q => (Real.pi/2,P q)) (continuous_const.prodMk hp))
    (fun u q => by dsimp only; rw [L_spin,he])
  let B := h.minusAt P hp he
  exact (A.linear B (1 / Real.sqrt 2) (-1 / Real.sqrt 2)).rewrite
    (fun q => by unfold plus; poly_close)

def Return.minusSolution (h : Return φ τ δ d) : Solution φ minus :=
  h.minusAt id continuous_id (fun _ _ => rfl)

def Return.plusSolution (h : Return φ τ δ d) : Solution φ plus :=
  h.plusAt id continuous_id (fun _ _ => rfl)

def tilted (α : Label → ℝ) (f : Label → ℝ) (q : Label) : ℝ :=
  Real.cos (α q) * f q - Real.sin (α q) * f (spinI (Real.pi/2) q)

def tilt {α : Label → ℝ} (hα : ∀ t q, α (φ t q) = α q)
    (A : Solution φ f) (B : Solution φ (fun q => f (spinI (Real.pi/2) q))) :
    Solution φ (tilted α f) :=
  (A.combine B (fun q => Real.cos (α q)) (fun q => -Real.sin (α q))
    (fun t q => by simp only [hα]) (fun t q => by simp only [hα])).rewrite
      (fun q => by simp [tilted,sub_eq_add_neg])

def Return.leftSolution (h : Return φ τ δ d) {α : Label → ℝ}
    (hα : ∀ t q, α (φ t q) = α q) : Solution φ (tilted α minus) :=
  tilt hα h.minusSolution (h.minusAt (spinI (Real.pi/2))
    (spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q)) (continuous_const.prodMk continuous_id))
    (fun u q => L_spinI u _ q))

def Return.rightSolution (h : Return φ τ δ d) {β : Label → ℝ}
    (hβ : ∀ t q, β (φ t q) = β q) (P : Label → Label)
    (hP : ∀ t q, P (φ t q) = φ t (P q)) :
    Solution φ (fun q => tilted β plus (P q)) :=
  (tilt hβ h.plusSolution (h.plusAt (spinI (Real.pi/2))
    (spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q)) (continuous_const.prodMk continuous_id))
    (fun u q => L_spinI u _ q))).pull P hP

end Twisted.Return7

/-! Global return and sharp resonance for the deformed flow. -/
namespace Twisted.Glide
open Return7 Real Topology Filter

def size (d : ℝ) := √(1/d)

theorem sq_size {d : ℝ} (hd : 0 < d) : size d ^ 2 = 1/d :=
  Real.sq_sqrt (by positivity)

theorem delta_eq (a p : ℝ) (q : Label) :
    δ a p q = 2 * p^2 * (∫ u in (0:ℝ)..π,
      m q.val * quotient a (W (Hopf.rotate u q.val))) := by
  unfold δ deltaExt bend elapsed
  rw [mul_assoc,← intervalIntegral.integral_const_mul]
  simp only [drift,track,mul_assoc,intervalIntegral.integral_const_mul]

theorem abs_delta (a : ℝ) {d : ℝ} (hd : 0 < d) (q : Label) :
    |δ a (size d) q| = (2/d) * |∫ u in (0:ℝ)..π,
      m q.val * quotient a (W (Hopf.rotate u q.val))| := by
  rw [delta_eq,sq_size hd,← mul_div_assoc,mul_one,abs_mul,abs_of_pos (by positivity : 0 < 2/d)]

theorem bound (a : ℝ) {d : ℝ} (hd : 0 < d) (q : Label) :
    |δ a (size d) q| ≤ 2*π/d := by
  rw [abs_delta a hd, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (abs_drift_le a q) (by positivity)

variable {a d : ℝ}
theorem returns (ha : 0 < a) (hd : 5 ≤ d) :
    Return (flow a (size d)) (τ a (size d)) (δ a (size d)) d :=
  ⟨start _ _,flow_add ha _,fixed_continuous ha _,period _ _,invariant ha _,
   bound a (by linarith),hd,turn _ _⟩

theorem plateau_time (ha : 0 < a) (hd : 0 < d)
    (q : Label) (h : a ≤ roundClairaut q ^ 2) :
    τ a (size d) q = π*(1+1/d) := by
  unfold τ tauExt Clock.time elapsed
  simp only [clock,track,cap_on_plateau ha q h,sq_size hd,mul_one]
  simp [intervalIntegral.integral_const,mul_add]

theorem resonance (ha : 0 < a) {ℓ : ℕ} (hℓ : 0 < ℓ) (q : Label) :
    multiplier ℓ (δ a (size ℓ) q) = 1 ↔ a ≤ roundClairaut q ^ 2 := by
  have hd : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  constructor
  · intro h
    by_contra! he
    apply high_ne hℓ (δ:=δ a (size ℓ) q) _ (sub_eq_zero.mpr h)
    rw [abs_delta a hd,← div_mul_eq_mul_div]
    exact mul_lt_mul_of_pos_left (abs_drift_lt ha q he) (by positivity)
  · intro h
    apply high_resonance hℓ
    rw [abs_delta a hd,abs_drift_plateau ha q h,div_mul_eq_mul_div]

end Twisted.Glide

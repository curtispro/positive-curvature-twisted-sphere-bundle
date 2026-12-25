import StepGauge
import StepPolar

/-!
# Endpoint factors for the gauge and curvature profiles

Remainders have smooth two-sided germs at zero. The identities are only
needed on the regular side, where the polar gauge does not meet its pole.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Factor9
open Gauge9 PolarCalculation Filter Topology
open scoped ContDiff

theorem near_regular : ∀ᶠ t in 𝓝[>] (0 : ℝ), regular t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)] with t h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem divided {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

private theorem expansion (f : ℝ → ℝ) (t : ℝ) : f t = f 0 + t * dslope f 0 t := by
  have h := sub_smul_dslope f 0 t
  rw [sub_zero,smul_eq_mul] at h
  linarith

private theorem ρ_analytic : AnalyticAt ℝ Hopf.ρ 0 := by
  have hh : AnalyticAt ℝ (fun t : ℝ => t/2) 0 :=
    analyticAt_id.div analyticAt_const (by norm_num)
  unfold Hopf.ρ
  simp only [Real.tan_eq_sin_div_cos]
  exact (Real.analyticAt_sin.comp hh).div (Real.analyticAt_cos.comp hh) (by simp)

@[simp] private theorem ρ_zero : Hopf.ρ 0 = 0 := by simp [Hopf.ρ]

private def S := dslope Hopf.ρ 0
private def D := dslope S 0
private def H := dslope D 0

private theorem S_analytic : AnalyticAt ℝ S 0 := divided ρ_analytic
private theorem H_analytic : AnalyticAt ℝ H 0 := divided (divided S_analytic)
private theorem z_analytic : AnalyticAt ℝ z 0 := ρ_analytic.pow 2

@[simp] private theorem S_zero : S 0 = 1/2 := by
  have h := (Real.hasDerivAt_tan (by simp : Real.cos ((0:ℝ)/2) ≠ 0)).comp
    0 ((hasDerivAt_id' (0:ℝ)).div_const 2)
  rw [S,dslope_same]
  simpa [Hopf.ρ,Function.comp_def] using h.deriv

private theorem S_even (t : ℝ) : S (-t) = S t := by
  by_cases ht : t = 0
  · simp [ht]
  unfold S
  rw [dslope_of_ne _ (neg_ne_zero.mpr ht),dslope_of_ne _ ht,
    slope_def_field,slope_def_field]
  simp [Hopf.ρ,neg_div,div_neg]

private theorem D_zero : D 0 = 0 := by
  have hd := S_analytic.differentiableAt.hasDerivAt
  have hd' : HasDerivAt S (deriv S 0) (-(0:ℝ)) := by simpa using hd
  have hz := hd'.comp (0:ℝ) (h:=fun u => -u) (hasDerivAt_id' (0:ℝ)).neg
  have he : S ∘ (fun u : ℝ => -u) = S := funext S_even
  rw [he] at hz
  rw [D,dslope_same]
  linarith [hd.unique hz]

private theorem ρ_expansion (t : ℝ) : Hopf.ρ t = t * S t := by
  simpa [S] using expansion Hopf.ρ t

private theorem S_expansion (t : ℝ) : S t = 1/2 + t^2 * H t := by
  calc
    S t = S 0 + t * D t := expansion S t
    _ = 1/2 + t^2 * H t := by rw [S_zero,expansion D t,D_zero]; unfold H; ring

private theorem z_sq (t : ℝ) : (z t)^2 = t^4 * (S t)^4 := by
  rw [z,ρ_expansion]; ring

theorem f₁sq_factor : ∃ L : ℝ → ℝ, ContDiffAt ℝ ∞ L 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁sq t = t^2 + t^4 * L t := by
  refine ⟨fun t => 4*H t*(S t+1/2) + S t^4*((-4*z t-15)/(z t^2+4*z t+1)),?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hh : ContDiffAt ℝ ∞ H 0 := H_analytic.contDiffAt
    have hz : ContDiffAt ℝ ∞ z 0 := z_analytic.contDiffAt
    fun_prop (disch := norm_num [z])
  filter_upwards [near_regular] with t ht
  have hz := z_pos ht
  have he : f₁sq t = 4*z t + (z t)^2*((-4*z t-15)/(z t^2+4*z t+1)) := by
    rw [f₁sq_eq ht]; field_simp; ring
  have hfour : 4*z t = t^2 + t^4 * (4*H t*(S t+1/2)) := by
    rw [z,ρ_expansion,S_expansion]
    ring
  rw [he,hfour,z_sq]
  -- Rewriting 4*z also changes occurrences in the denominator.
  ring

theorem f₂sq_factor : ∃ M : ℝ → ℝ, ContDiffAt ℝ ∞ M 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂sq t = 1 + t^4 * M t := by
  refine ⟨fun t => -S t ^ 4 / (z t^2+4*z t+1),?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hz : ContDiffAt ℝ ∞ z 0 := z_analytic.contDiffAt
    fun_prop (disch := norm_num [z])
  filter_upwards [near_regular] with t ht
  have hz := z_pos ht
  rw [f₂sq_eq ht]
  field_simp
  rw [←z_sq]
  ring

private theorem smooth_extension {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ f =ᶠ[𝓝 0] F := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let b : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun t => b t * f t, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro t
    by_cases ht : dist t 0 < r
    · have ha : AnalyticAt ℝ f t := he (Metric.mem_ball.mpr ht)
      exact b.contDiff.contDiffAt.mul ha.contDiffAt
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have hn : ∀ᶠ x in 𝓝 t, r/2 < dist x 0 :=
        (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds (by
          change r/2 < dist t 0
          linarith))
      filter_upwards [hn] with x hx
      rw [b.zero_of_le_dist hx.le,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with t ht
    rw [ht]
    simp


/-- An integral of a function vanishing to order n vanishes to order n+1.
A constant term is retained for the noncollapsing length. -/
theorem primitive_factor {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (n : ℕ) (c : ℝ) :
    ∃ K : ℝ → ℝ, ContDiffAt ℝ ∞ K 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ y in (0:ℝ)..t, c+y^n*g y) = c*t + t^(n+1)*K t := by
  obtain ⟨F,hF,hgF⟩ := smooth_extension hg
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hgF
  let K := fun x : ℝ => ∫ u in (0:ℝ)..1, u^n * F (x*u)
  refine ⟨K,?_,?_⟩
  · apply ContDiff.contDiffAt
    apply contDiff_infty.mpr
    intro m
    apply smooth_label_integral 0 1 m (F := fun p : ℝ × ℝ => p.1^n*F (p.2*p.1))
    intro k
    exact (contDiff_fst.pow n).mul ((contDiff_infty.mp hF k).comp
      (contDiff_snd.mul contDiff_fst))
  filter_upwards [near_regular,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht ht'
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun y : ℝ => c + y^n*g y) t
  rw [mul_zero,mul_one,smul_eq_mul] at hs
  rw [← hs]
  have hcongr : (∫ u in (0:ℝ)..1, c + (t*u)^n*g (t*u)) =
      ∫ u in (0:ℝ)..1, c + t^n * (u^n * F (t*u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hr' : dist (t*u) 0 < r := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht.1.le hu.1)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le hu.2) ht'
    have heq : g (t*u) = F (t*u) := he (Metric.mem_ball.mpr hr')
    dsimp only
    rw [heq,mul_pow,mul_assoc]
  have hc : Continuous (fun u : ℝ => t^n * (u^n * F (t*u))) :=
    continuous_const.mul ((continuous_id.pow n).mul
      (hF.continuous.comp (continuous_const.mul continuous_id)))
  rw [hcongr,intervalIntegral.integral_add (intervalIntegrable_const)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul]
  unfold K
  ring

private theorem g₁_analytic : AnalyticAt ℝ g₁ 0 := by
  unfold g₁
  exact analyticAt_const.sub (analyticAt_const.div
    (analyticAt_const.mul (z_analytic.add analyticAt_const)) (by norm_num [z]))

theorem G₁_factor : ∃ N : ℝ → ℝ, ContDiffAt ℝ ∞ N 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), G₁ t = -1/t + t*N t := by
  obtain ⟨K,hK,he⟩ := primitive_factor g₁_analytic 0 0
  refine ⟨fun t => H t / S t + K t, (H_analytic.contDiffAt.div
    S_analytic.contDiffAt (by norm_num)).add hK, ?_⟩
  filter_upwards [near_regular,he] with t ht he'
  simp only [pow_zero,one_mul,zero_add,zero_mul,pow_one] at he'
  have hs : S t ≠ 0 := by
    intro hz
    have hp := Hopf.ρ_pos ht
    rw [ρ_expansion,hz,mul_zero] at hp
    exact lt_irrefl _ hp
  rw [G₁,he',ρ_expansion]
  have hp := ht.1
  field_simp
  rw [S_expansion]
  ring

theorem G₂_factor : ∃ O : ℝ → ℝ, ContDiffAt ℝ ∞ O 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), G₂ t = t + t^3*O t := by
  let g := fun u : ℝ => u^2 * S u^4 / (4*z u + 1)
  have ha : AnalyticAt ℝ g 0 :=
    ((analyticAt_id.pow 2).mul (S_analytic.pow 4)).div
      ((analyticAt_const.mul z_analytic).add analyticAt_const) (by norm_num [z])
  obtain ⟨K,hK,he⟩ := primitive_factor ha 2 1
  refine ⟨K,hK,?_⟩
  have h : g₂ = fun u => 1 + u^2*g u := by
    ext u
    unfold g₂ g
    rw [z_sq]; ring
  filter_upwards [he] with t ht
  rw [G₂,h,ht,one_mul]


private def P (t : ℝ) := S t/(1+Hopf.ρ t)

private theorem P_analytic : AnalyticAt ℝ P 0 :=
  S_analytic.div (analyticAt_const.add ρ_analytic) (by simp)

private theorem radial_identity {t : ℝ} (ht : regular t) :
    Radial.Scaled.radialMap t = Hopf.ρ t / (1+Hopf.ρ t) := by
  have hr := Hopf.ρ_pos ht
  have hc := Real.cos_pos_of_mem_Ioo (Hopf.half_mem ht)
  have hd := Radial.Scaled.radial_den (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  apply (eq_div_iff (show 1+Hopf.ρ t ≠ 0 by positivity)).mpr
  rw [Radial.Scaled.radialMap, Hopf.ρ, Real.tan_eq_sin_div_cos]
  field_simp
  ring

private theorem radial_factor {t : ℝ} (ht : regular t) :
    Radial.Scaled.radialMap t = t*P t := by
  rw [radial_identity ht,P,ρ_expansion]
  ring

private def leftPoly (x : ℝ) :=
  (-57 - 78*x + 1871*x^2 - 4665*x^3 + 5070*x^4 - 2655*x^5 + 550*x^6)/5

private def rightPoly (x : ℝ) :=
  (11 - 202*x + 971*x^2 - 2685*x^3 + 3630*x^4 - 2295*x^5 + 550*x^6)/5

private theorem left_id (x : ℝ) :
    Radial.profile x = -36/5*x^2 + x^3*leftPoly x := by
  unfold Radial.profile leftPoly
  ring

private theorem right_id (x : ℝ) :
    -Radial.profile (1-x) = 2*x + 2*x^2 + x^3*rightPoly x := by
  unfold Radial.profile rightPoly
  ring

theorem targetW_factor : ∃ U : ℝ → ℝ, ContDiffAt ℝ ∞ U 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), targetW t = -9/5*t^2 + t^3*U t := by
  refine ⟨fun t => -36/5 * dslope P 0 t * (P t + 1/2) + P t^3 * leftPoly (t*P t),
    ?_,?_⟩
  · have hp : ContDiffAt ℝ ∞ P 0 := P_analytic.contDiffAt
    have hd : ContDiffAt ℝ ∞ (dslope P 0) 0 := (divided P_analytic).contDiffAt
    have hl : ContDiff ℝ ∞ leftPoly := by unfold leftPoly; fun_prop
    fun_prop
  filter_upwards [near_regular] with t ht
  change Radial.profile (Radial.Scaled.radialMap t) = _
  rw [left_id,radial_factor ht]
  have hp : P t = 1/2 + t*dslope P 0 t := by
    have hz : P 0 = 1/2 := by simp [P]
    rw [← hz]
    exact expansion P t
  rw [hp]
  ring

theorem targetW_reflected_factor : ∃ V : ℝ → ℝ, ContDiffAt ℝ ∞ V 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), -targetW (Real.pi-t) = t + t^3*V t := by
  refine ⟨fun t => 2*H t - 2*S t*P t^2 + P t^3*rightPoly (t*P t),?_,?_⟩
  · have hp : ContDiffAt ℝ ∞ P 0 := P_analytic.contDiffAt
    have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hh : ContDiffAt ℝ ∞ H 0 := H_analytic.contDiffAt
    have hr : ContDiff ℝ ∞ rightPoly := by unfold rightPoly; fun_prop
    fun_prop
  filter_upwards [near_regular] with t ht
  have hr := Hopf.ρ_pos ht
  have he (x : ℝ) (hx : x = Hopf.ρ t / (1 + Hopf.ρ t)) :
      2*x + 2*x^2 = 2*Hopf.ρ t - 2*Hopf.ρ t*x^2 := by
    rw [hx]
    field_simp
    ring
  change -Radial.profile (Radial.Scaled.radialMap (Real.pi-t)) = _
  rw [Radial.Scaled.radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩),
    right_id,he _ (radial_identity ht),radial_factor ht,ρ_expansion,S_expansion]
  ring

end Twisted.Factor9
end

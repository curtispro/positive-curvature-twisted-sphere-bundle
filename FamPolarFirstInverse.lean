import FamPolarFirstCoords
/- The physical normal variable recovers the full affine point, including
   the two zero sections. Its length is the chart depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
open scoped ContDiff ComplexConjugate

open Real
open CoreBack (lam orient)

theorem radius_normal (c : Chart) (x : X) :
    radius (Core.normal c x) = chartDepth c x := by
  by_cases hx : Atlas.w x = 0
  · simp [radius,Core.normal_zero c hx,chartDepth_zero c hx]
  rw [Core.normal_eq c hx]
  have hp : 0 ≤ chartDepth c x := by rw [chartDepth]; positivity
  have he : (chartDepth c x * cos (Core.angle c x))^2 +
      (chartDepth c x * -sin (Core.angle c x))^2 = chartDepth c x ^2 := by
    rw [mul_pow,mul_pow,neg_sq,← mul_add,cos_sq_add_sin_sq,mul_one]
  simp [radius,Pole.rotate,Pole.axis,mul_pow,← mul_add,Real.sqrt_sq hp]

lemma lam_at_base (c : Chart) (x : X) :
    lam c (pack (Atlas.z x) 1) = lam c x :=
  CoreBack.lam_base c _ _ (by simp [pack,Atlas.z]) (by simp [pack,Atlas.z])

lemma inv_factor (c : Chart) (x : X) (hx : Atlas.w x ≠ 0) :
    let r := chartDepth c x
    tan (r/2)/(r*lam c x) * (2*atanFactor (fiberSquare c x))*lam c x = 1 := by
  have hl := CoreBack.lam_pos c x
  have hf : 0 < fiberSquare c x := by
    have h := Complex.normSq_pos.mpr hx
    have h' := Complex.normSq_nonneg (Atlas.z x)
    unfold fiberSquare
    split <;> positivity
  have hr : 0 < chartDepth c x := by
    unfold chartDepth
    exact mul_pos (by norm_num) (arctan_pos.mpr (sqrt_pos.mpr hf))
  have he : tan (chartDepth c x/2) * (2*atanFactor (fiberSquare c x)) = chartDepth c x := by
    rw [chartDepth,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),tan_arctan,
      arctan_factor,sq_sqrt hf.le]
    ring
  dsimp only
  field_simp
  linarith

theorem normal_point (c : Chart) (x : X) :
    point c (Atlas.z x) (Core.normal c x) = x := by
  by_cases hx : Atlas.w x = 0
  · have h₂ : x 2=0 := congrArg Complex.re hx
    have h₃ : x 3=0 := congrArg Complex.im hx
    ext i
    fin_cases i <;> simp [point,Core.normal_zero c hx,pack,Atlas.z,h₂,h₃]
  have hf : Core.fiber c x = ⟨lam c x*x 2,lam c x*(orient c*x 3)⟩ := by
    unfold Core.fiber lam orient
    split <;> apply Complex.ext <;> simp [Atlas.w,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring
  have he := inv_factor c x hx
  let S := tan (chartDepth c x/2)/(chartDepth c x*lam c x)
  have ht : S*(2*atanFactor (fiberSquare c x))*lam c x=1 := he
  unfold point
  rw [radius_normal,lam_at_base,Core.normal,hf]
  ext i
  fin_cases i
  · rfl
  · rfl
  · change S * ((2*atanFactor (fiberSquare c x)) * (lam c x * x 2)) = x 2
    linear_combination x 2*ht
  · change -orient c * S * ((2*atanFactor (fiberSquare c x)) * -(lam c x * (orient c*x 3))) = x 3
    linear_combination x 3*orient c^2*ht+x 3*(CoreBack.orient_sq c)

end Twisted.Metric10.PolarFirst
end

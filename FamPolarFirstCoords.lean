import FamPolarFirstLinear
/- An explicit inverse chart for the physical Cartesian normal coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
open scoped ContDiff ComplexConjugate

open CoreBack (lam orient)
open Real

def radius (v : Pole.Pair) := √(v 0^2+v 1^2)
def point (c : Chart) (z : ℂ) (v : Pole.Pair) : X :=
  let r := radius v
  let S := tan (r/2)/(r*lam c (pack z 1))
  pack z ⟨S*v 0,-orient c*S*v 1⟩

lemma radius_cont : Continuous radius := by unfold radius;fun_prop
lemma radius_nonneg (v : Pole.Pair) : 0 ≤ radius v := sqrt_nonneg _
lemma radius_sq (v : Pole.Pair) : radius v^2 = v 0^2+v 1^2 := sq_sqrt (by positivity)

lemma radius_zero {v : Pole.Pair} (hv : radius v=0) : v=0 := by
  have h := radius_sq v
  rw [hv] at h
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]

lemma point_z (c : Chart) (z : ℂ) (v : Pole.Pair) : Atlas.z (point c z v) = z := by
  simp [point,pack_z]

lemma point_lam (c : Chart) (z : ℂ) (v : Pole.Pair) :
    lam c (point c z v) = lam c (pack z 1) := by
  exact CoreBack.lam_base c _ _ (by simp [point,pack]) (by simp [point,pack])

lemma point_square (c : Chart) (z : ℂ) (v : Pole.Pair) :
    fiberSquare c (point c z v)=tan (radius v/2)^2 := by
  rcases (radius_nonneg v).eq_or_lt with h|h
  · simp [point,h.symm,fiberSquare,Atlas.w,pack]
  have hl := CoreBack.lam_pos c (pack z 1)
  rw [CoreBack.square_eq,point_lam]
  let S := tan (radius v/2)/(radius v*lam c (pack z 1))
  change lam c (pack z 1)^2 * ((S*v 0)^2 + (-orient c*S*v 1)^2) = _
  simp only [mul_pow,neg_sq,CoreBack.orient_sq,one_mul]
  unfold S
  field_simp
  linear_combination -tan (radius v/2)^2 * radius_sq v

lemma point_depth (c : Chart) (z : ℂ) {v : Pole.Pair} (hv : radius v < π) :
    chartDepth c (point c z v) = radius v := by
  have hn := radius_nonneg v
  have he : 0 ≤ tan (radius v/2) := by
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    exact (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  rw [chartDepth,point_square,sqrt_sq he,arctan_tan (by linarith [pi_pos]) (by linarith)]
  ring

lemma point_normal (c : Chart) (z : ℂ) {v : Pole.Pair} (hv : radius v < π) :
    Core.normal c (point c z v) = v := by
  rcases (radius_nonneg v).eq_or_lt with h|h
  · obtain rfl := radius_zero h.symm
    apply Core.normal_zero
    simp [point,pack_w];rfl
  have hu := tan_pos_of_pos_of_lt_pi_div_two (half_pos h) (by linarith : radius v /2 < π/2)
  have he : 2*atanFactor (tan (radius v/2)^2)*tan (radius v/2)=radius v := by
    rw [mul_right_comm, mul_assoc,← arctan_factor,arctan_tan (by linarith [pi_pos]) (by linarith)]
    ring
  have hl := CoreBack.lam_pos c (pack z 1)
  have hf (x : X) : Core.fiber c x = ⟨lam c x*x 2,lam c x*(orient c*x 3)⟩ := by
    unfold Core.fiber lam orient
    split <;> apply Complex.ext <;> simp [Atlas.w,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring
  rw [Core.normal,point_square,hf,point_lam]
  ext i
  simp [pack] at hl
  fin_cases i <;> simp [point,pack] <;> field_simp
  · linear_combination v 0*he
  · linear_combination v 1*he + 2*v 1*atanFactor (tan (radius v/2)^2)*tan (radius v/2)*CoreBack.orient_sq c

end Twisted.Metric10.PolarFirst
end

import FamGauss

/-! Compatibility of the radius-1/2 base projection with the existing atlas
    and the direction rotation under a change of spin angle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Glide.Base

def stereographic (c : Bool) (w : ℂ) : V :=
  let D := 1 + Complex.normSq w
  if c then ![(Complex.normSq w-1)/(2*D), w.im/D, -w.re/D]
  else ![(1-Complex.normSq w)/(2*D), -w.im/D, -w.re/D]

theorem projection_chart (q : Label) (r : ℝ) :
    stereographic (Hopf.chart q).1 (Atlas.z (Hopf.point r q)) = project q.val := by
  have h := Hopf.unit q
  have h0 : (project q.val) 0 =
      (Complex.normSq (Hopf.a q) - Complex.normSq (Hopf.b q))/2 := by
    simp [project,normal,Hopf.a,Hopf.b,Complex.normSq_apply]
    ring
  have h1 : (project q.val) 1 =
      (Hopf.b q).re * (Hopf.a q).im - (Hopf.b q).im * (Hopf.a q).re := by
    simp [project,normal,Hopf.a,Hopf.b]
    ring
  have h2 : (project q.val) 2 =
      -((Hopf.b q).re * (Hopf.a q).re + (Hopf.b q).im * (Hopf.a q).im) := by
    simp [project,normal,z,Hopf.a,Hopf.b]
    ring
  by_cases ha : Hopf.a q = 0
  · have hb : Complex.normSq (Hopf.b q) = 1 := by simpa [ha] using h
    simp only [Hopf.chart,Hopf.point,ha,if_true,Atlas.pack_z,zero_div,stereographic]
    funext i
    fin_cases i <;> simp [h0,h1,h2,ha,hb]
  have hn := Complex.normSq_pos.mpr ha
  have hh : 1 + Complex.normSq (Hopf.b q) / Complex.normSq (Hopf.a q) =
      1 / Complex.normSq (Hopf.a q) := by
    field_simp
    linarith
  simp only [Hopf.chart,Hopf.point,if_neg ha,Atlas.pack_z,stereographic,
    Bool.false_eq_true,if_false,Complex.normSq_div,hh]
  funext i
  fin_cases i <;> simp [h0,h1,h2,Complex.div_re,Complex.div_im] <;> field_simp

theorem normal_spinI (x : Atlas.X) (t : ℝ) :
    normal (End8.rotateI t x) = normal x := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) • normal x := by
      funext i
      fin_cases i <;>
        simp [normal,z,End8.rotateI,End8.generatorI,-Real.sin_sq_add_cos_sq] <;> ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]

theorem v_spinI (x : Atlas.X) (t : ℝ) :
    v (End8.rotateI t x) = Real.cos (2*t) • v x - Real.sin (2*t) • e x := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  funext i
  fin_cases i <;> simp [v,e,y,m,End8.rotateI,End8.generatorI] <;> ring

theorem e_spinI (x : Atlas.X) (t : ℝ) :
    e (End8.rotateI t x) = Real.sin (2*t) • v x + Real.cos (2*t) • e x := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  funext i
  fin_cases i <;> simp [v,e,y,m,End8.rotateI,End8.generatorI] <;> ring

theorem velocity_spinI (a p : ℝ) (x : Atlas.X) (t : ℝ) :
    velocity a p (End8.rotateI t x) =
      Real.cos (2*t) • velocity a p x - Real.sin (2*t) • transverse a p x := by
  rw [velocity,normal_spinI,v_spinI,velocity,transverse]
  funext i
  simp [shrink]
  ring

theorem transverse_spinI (a p : ℝ) (x : Atlas.X) (t : ℝ) :
    transverse a p (End8.rotateI t x) =
      Real.sin (2*t) • velocity a p x + Real.cos (2*t) • transverse a p x := by
  rw [transverse,normal_spinI,e_spinI,velocity,transverse]
  funext i
  simp [shrink]
  ring

end Twisted.Glide.Base
end

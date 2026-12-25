import FamReeb

/-! The Hopf map to the sphere of radius 1/2 and the round orthonormal
    frame with the manuscript's signs (v,e) = (q j q⁻¹, −q k q⁻¹). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Glide.Base
open Return7

abbrev V := Fin 3 → ℝ

def normal (x : Atlas.X) : V :=
  ![x 0^2 + x 1^2 - x 2^2 - x 3^2, 2*(x 1*x 2 + x 0*x 3), z x]

def project (x : Atlas.X) : V := (1/2:ℝ) • normal x

def v (x : Atlas.X) : V :=
  ![2*(x 1*x 2 - x 0*x 3), x 0^2 - x 1^2 + x 2^2 - x 3^2, y x]

def e (x : Atlas.X) : V :=
  ![-2*(x 1*x 3 + x 0*x 2), -2*(x 2*x 3 - x 0*x 1), -m x]

def dProject (x u : Atlas.X) : V :=
  ![x 0*u 0 + x 1*u 1 - x 2*u 2 - x 3*u 3,
    x 1*u 2 + x 2*u 1 + x 0*u 3 + x 3*u 0, radialZ x u]

theorem project_deriv {f : ℝ → Atlas.X} {t : ℝ} {u : Atlas.X}
    (hf : HasDerivAt f u t) :
    HasDerivAt (fun s => project (f s)) (dProject (f t) u) t := by
  have h := hasDerivAt_pi.mp hf
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((((h 0).fun_pow 2).fun_add ((h 1).fun_pow 2)).fun_sub
      ((h 2).fun_pow 2)).fun_sub ((h 3).fun_pow 2)).const_mul (1/2:ℝ) |>.congr_deriv
    simp [dProject]
    ring
  · apply (((((h 1).fun_mul (h 2)).fun_add ((h 0).fun_mul (h 3))).const_mul 2).const_mul
      (1/2:ℝ)).congr_deriv
    simp [dProject]
    ring
  · apply (((((h 1).fun_mul (h 3)).fun_sub ((h 0).fun_mul (h 2))).const_mul 2).const_mul
      (1/2:ℝ)).congr_deriv
    simp [dProject,radialZ]
    ring

theorem normal_unit (q : Label) : normal q.val ⬝ᵥ normal q.val = 1 := by
  calc
    _ = (∑ i, q.val i ^ 2)^2 := by simp [dotProduct,Fin.sum_univ_succ,normal,z]; ring
    _ = _ := by rw [q.property,one_pow]

theorem project_radius (q : Label) : project q.val ⬝ᵥ project q.val = 1/4 := by
  rw [project,smul_dotProduct,dotProduct_smul,normal_unit]
  norm_num

theorem v_unit (q : Label) : v q.val ⬝ᵥ v q.val = 1 := by
  calc
    _ = (∑ i, q.val i ^ 2)^2 := by simp [dotProduct,Fin.sum_univ_succ,v,y]; ring
    _ = _ := by rw [q.property,one_pow]

theorem e_unit (q : Label) : e q.val ⬝ᵥ e q.val = 1 := by
  calc
    _ = (∑ i, q.val i ^ 2)^2 := by simp [dotProduct,Fin.sum_univ_succ,e,m]; ring
    _ = _ := by rw [q.property,one_pow]

theorem normal_v (x : Atlas.X) : normal x ⬝ᵥ v x = 0 := by
  simp [dotProduct,Fin.sum_univ_succ,normal,z,v,y]
  ring

theorem normal_e (x : Atlas.X) : normal x ⬝ᵥ e x = 0 := by
  simp [dotProduct,Fin.sum_univ_succ,normal,z,e,m]
  ring

theorem v_e (x : Atlas.X) : v x ⬝ᵥ e x = 0 := by
  simp [dotProduct,Fin.sum_univ_succ,v,y,e,m]
  ring

theorem decompose (q : Label) (u : V) :
    (normal q.val ⬝ᵥ u) • normal q.val + (v q.val ⬝ᵥ u) • v q.val +
      (e q.val ⬝ᵥ u) • e q.val = u := by
  calc
    _ = ((∑ i, q.val i ^ 2)^2) • u := by
      funext i
      fin_cases i <;> simp [dotProduct,Fin.sum_univ_succ,v,y,e,m,normal,z] <;> ring
    _ = _ := by rw [q.property,one_pow,one_smul]

theorem normal_dProject (q : Label) (u : Atlas.X) :
    normal q.val ⬝ᵥ dProject q.val u = q.val ⬝ᵥ u := by
  calc
    _ = (∑ i, q.val i ^ 2) * (q.val ⬝ᵥ u) := by
      simp [dotProduct,Fin.sum_univ_succ,normal,z,dProject,radialZ]
      ring
    _ = _ := by rw [q.property,one_mul]

theorem v_dProject (q : Label) (u : Atlas.X) :
    v q.val ⬝ᵥ dProject q.val u = Hopf.generator q.val ⬝ᵥ u := by
  calc
    _ = (∑ i, q.val i ^ 2) * (Hopf.generator q.val ⬝ᵥ u) := by
      simp [dotProduct,Fin.sum_univ_succ,v,y,dProject,radialZ]
      ring
    _ = _ := by rw [q.property,one_mul]

theorem e_dProject (q : Label) (u : Atlas.X) :
    e q.val ⬝ᵥ dProject q.val u = Gauge9.generatorJ q.val ⬝ᵥ u := by
  calc
    _ = (∑ i, q.val i ^ 2) * (Gauge9.generatorJ q.val ⬝ᵥ u) := by
      simp [dotProduct,Fin.sum_univ_succ,e,m,dProject,radialZ,Gauge9.generatorJ]
      ring
    _ = _ := by rw [q.property,one_mul]

theorem dProject_I (x : Atlas.X) : dProject x (End8.generatorI x) = 0 := by
  funext i
  fin_cases i <;> simp [dProject,radialZ,End8.generatorI] <;> ring

theorem dProject_J (x : Atlas.X) : dProject x (Gauge9.generatorJ x) = e x := by
  funext i
  fin_cases i <;> simp [dProject,radialZ,e,m,Gauge9.generatorJ] <;> ring

theorem dProject_K (x : Atlas.X) : dProject x (Hopf.generator x) = v x := by
  funext i
  fin_cases i <;> simp [dProject,radialZ,v,y] <;> ring

theorem dProject_longitude (x : Atlas.X) :
    dProject x (leftGen x) = ![-normal x 1,normal x 0,0] := by
  funext i
  fin_cases i <;> simp [dProject,radialZ,normal] <;> ring

end Twisted.Glide.Base
end

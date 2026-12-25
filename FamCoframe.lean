import FamLatitude

/-! The perturbed coframe and the derivative of its second tautological component. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Glide

def dBeta (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => beta a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => beta a p (x + s • v) u) 0

theorem dir_m (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => m (x + s • u)) (2*radialM x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply (((((h 0).fun_pow 2).fun_sub ((h 1).fun_pow 2)).fun_sub
    ((h 2).fun_pow 2)).fun_add ((h 3).fun_pow 2)).congr_deriv
  simp [radialM]
  ring

theorem dir_J (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => Gauge9.generatorJ (x + s • u) ⬝ᵥ v)
      (Gauge9.generatorJ u ⬝ᵥ v) 0 := by
  have he (s : ℝ) : Gauge9.generatorJ (x + s • u) =
      Gauge9.generatorJ x + s • Gauge9.generatorJ u := by
    funext i
    fin_cases i <;> simp [Gauge9.generatorJ] <;> ring
  simp_rw [he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (Gauge9.generatorJ u ⬝ᵥ v)).const_add
      (Gauge9.generatorJ x ⬝ᵥ v)

theorem dir_beta {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    deriv (fun s : ℝ => beta a p (x + s • u) v) 0 =
      Gauge9.generatorJ u ⬝ᵥ v - p^2 * (deriv (quotient a) (1-z x^2) *
      (-2*z x*(2*radialZ x u))*m x*radialZ x v + quotient a (1-z x^2) *
      (2*radialM x u*radialZ x v+m x*radialZ u v)) := by
  have hz := ((dir_z x u).fun_pow 2).const_sub 1
  have hq := ((quotient_smooth ha 1).differentiable (by simp)
    (1-z (x+(0:ℝ) • u)^2)).hasDerivAt.comp 0 hz
  have hd := (dir_J x u v).fun_sub
    (((hq.const_mul (p^2)).fun_mul (dir_m x u)).fun_mul (dir_radialZ x u v))
  apply HasDerivAt.deriv
  apply hd.congr_deriv
  simp
  ring

theorem dBeta_formula {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    dBeta a p x u v =
      2 * (Gauge9.generatorJ u ⬝ᵥ v - p^2 * quotient a (1-z x^2) *
        (radialM x u * radialZ x v - radialM x v * radialZ x u)) := by
  have hk : Gauge9.generatorJ v ⬝ᵥ u = -(Gauge9.generatorJ u ⬝ᵥ v) := by
    simp [Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ]
    ring
  have hr : radialZ v u = radialZ u v := by unfold radialZ; ring
  rw [dBeta,dir_beta ha,dir_beta ha,hk,hr]
  ring

namespace Coframe
def i (x u : Atlas.X) := End8.generatorI x ⬝ᵥ u
def j (x u : Atlas.X) := Gauge9.generatorJ x ⬝ᵥ u
def k (x u : Atlas.X) := Hopf.generator x ⬝ᵥ u

theorem Z (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialZ q.val u = y q.val*k q.val u - m q.val*j q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialZ q.val u - z q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; ring
    _ = _ := by
      simp [y,m,z,k,j,radialZ,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
      ring

theorem Y (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialY q.val u = m q.val*i q.val u - z q.val*k q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialY q.val u - y q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; ring
    _ = _ := by
      simp [y,m,z,k,i,radialY,dotProduct,Fin.sum_univ_succ,End8.generatorI]
      ring

theorem M (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialM q.val u = -y q.val*i q.val u + z q.val*j q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialM q.val u - m q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; ring
    _ = _ := by
      simp [y,m,z,j,i,radialM,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      ring

theorem K (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    Hopf.generator u ⬝ᵥ v = j q.val u*i q.val v - i q.val u*j q.val v := by
  calc
    _ = (∑ r, q.val r^2) * (Hopf.generator u ⬝ᵥ v) -
        (q.val ⬝ᵥ u)*k q.val v + k q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; ring
    _ = _ := by
      simp [j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      ring

theorem J (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    Gauge9.generatorJ u ⬝ᵥ v = i q.val u*k q.val v - k q.val u*i q.val v := by
  calc
    _ = (∑ r, q.val r^2) * (Gauge9.generatorJ u ⬝ᵥ v) -
        (q.val ⬝ᵥ u)*j q.val v + j q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; ring
    _ = _ := by
      simp [j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      ring

end Coframe
end Twisted.Glide
end

import FamCollarGlobal
import GeoKoszulGamma
import GeoSix

/-! The diagonal metric with variable orbit lengths on the cylinder.
We use the project's ring of smooth cylinder functions and genuine
directional derivatives T,K,I,J. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation Filter Topology

structure Radius where
  val : ℝ → ℝ
  smooth : SmoothTime val
  pos : ∀ {t}, regular t → 0 < val t

variable (u v : Radius) {t : ℝ} (ht : regular t) (q : Label)

def coeff (u : Radius) : R :=
  liftR (Kernel9.RegularField.radial (u := fun x => u.val x ^ 2)
    (fun x hx => (u.smooth x hx).pow 2))

@[simp] theorem coeff_at : atR ht q (coeff u) = u.val t ^ 2 := rfl

@[simp] theorem coeff_D : atR ht q (D (coeff u)) = 2*u.val t*deriv u.val t := by
  rw [coeff,D_lift]
  have hd := ((u.smooth t ht).differentiableAt (by simp)).hasDerivAt
  simpa using (hd.fun_pow 2).deriv

@[simp] theorem coeff_DD : atR ht q (D (D (coeff u))) =
    2*u.val t*deriv (deriv u.val) t + 2*(deriv u.val t)^2 := by
  obtain ⟨g,hg,eg⟩ := exists_liftR (D (coeff u))
  rw [eg,D_lift]
  have he : (fun x => g x q) =ᶠ[𝓝 t] (fun x => 2*u.val x*deriv u.val x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (congrArg (atR hx q) eg.symm).trans (coeff_D u hx q)
  have hd := ((u.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((u.smooth.derivative t ht).differentiableAt (by simp)).hasDerivAt
  refine he.deriv_eq.trans ?_
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  ring

@[simp] theorem coeff_L : L (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,L_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

@[simp] theorem coeff_M : M (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,M_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

@[simp] theorem coeff_U : U (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,U_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

def metric : Form :=
  ![![1,0,0,0],![0,1,0,0],![0,0,coeff u,0],![0,0,0,coeff v]]

theorem metric_posDef : (atMat ht q (metric u v)).PosDef := by
  have h : atMat ht q (metric u v) = Matrix.diagonal ![1,1,u.val t ^ 2,v.val t ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atMat,metric]
  rw [h]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp [sq_pos_of_pos (u.pos ht),sq_pos_of_pos (v.pos ht)]

def inverse (t : ℝ) : Matrix Idx Idx ℝ :=
  Matrix.diagonal ![1,1,(u.val t ^ 2)⁻¹,(v.val t ^ 2)⁻¹]

theorem inverse_matrix_eq : atMat ht q (metric u v) * inverse u v t = 1 := by
  have h1 := (u.pos ht).ne'
  have h2 := (v.pos ht).ne'
  ext i j
  rw [inverse, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [atMat,metric,h1,h2]

theorem metric_pair (a b : Geo.Koszul.Vec) : pair ht q (metric u v) a b =
    atR ht q (a 0) * atR ht q (b 0) + atR ht q (a 1) * atR ht q (b 1) +
    atR ht q (a 2) * atR ht q (b 2) / u.val t ^ 2 +
    atR ht q (a 3) * atR ht q (b 3) / v.val t ^ 2 := by
  rw [pair,Matrix.inv_eq_right_inv (inverse_matrix_eq u v ht q)]
  simp [inverse, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

variable {ε r : ℝ}
def leftRadius (hε : 0 < ε) (hr : 0 < r) : Radius :=
  ⟨left ε r, fun _ h => (lengths hε hr h).2.2.1,fun h => (lengths hε hr h).1⟩
def rightRadius (hε : 0 < ε) (hr : 0 < r) : Radius :=
  ⟨right ε r, fun _ h => (lengths hε hr h).2.2.2,fun h => (lengths hε hr h).2.1⟩
def diagonal (hε : 0 < ε) (hr : 0 < r) : Form :=
  metric (leftRadius hε hr) (rightRadius hε hr)

end Twisted.FamCollar
end

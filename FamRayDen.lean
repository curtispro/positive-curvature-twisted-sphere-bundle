import FamRayUpper
import FamRayLimit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}


def factors (f v : ℝ) : Vec := ![f,v,f,f*v,v]
def mulMat (a : Vec) (T : Mat) : Mat := Matrix.of fun i j => T i j * a i * a j
theorem mul_grid (a : Vec) (r s t u b c g h j l v : ℝ) :
    mulMat a (grid r s t u b c g h j l v) =
    grid (r*a 0*a 0) (s*a 0*a 1) (t*a 1*a 1) (u*a 1*a 2)
      (b*a 1*a 3) (c*a 1*a 4) (g*a 2*a 2) (h*a 2*a 3)
      (j*a 2*a 4) (l*a 3*a 3) (v*a 4*a 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [grid,mulMat] <;> ring

def simpler (t U L R w α η γ b J V q : ℝ) (o : Angular) :=
  let H := o 0
  let k := o 3
  grid R
    (J*(3*U*L*H/2 + t^2*w*U*η*H + (-t*w*η + t*w*α*L/2)*k))
    (J^2*(-3*t*U^2*H^2+2*t^2*U*w*α*H*k+8*U*b*H+t^3*(w*α)^2*k^2)/4)
    (J*(U*o 2 + t*w*α*k*o 6)/2)
    (J*V⁻¹*(-U*o 1+t*w*α*o 5)/2)
    (-t*q*η*o 6)
    (J^2*(U^2*H^2-2*t*U*w*α*H*k+w*α*(3*b+1)*k^2)/4)
    (-J^2*V*α*w*o 4/2)
    (J*q*((t*U*H-(3*b+1)*k)*η/2+L*α*k))
    (J^2*(U^2*H^2+2*t*U*w*α*H*k-w*α*(b+3)*k^2)/4+L*w*η)
    (γ+t^2*w*η^2)

namespace Point

def Fits (a : Point) (x U L R w α η γ b : ℝ) : Prop :=
  a.F = x^2*U ∧ a.F₁ = 2*x*U*L ∧ a.F₂ = 2*U*L^2 - 2*x^2*U*R ∧
  a.b = b ∧ a.b₁ = -2*x^3*w*b*η ∧ a.b₂ = -2*x^2*w*b*γ ∧ 1-b=x^4*w*α

theorem Fits.table_eq {a : Point} {s v L R α η γ q : ℝ}
    (h : a.Fits x (s^2) L R (q^2) α η γ (v^2)) (hx : 0 < x) (hs : 0 < s) (hv : 0 < v) :
    a.table = mulMat (factors (x*s) v * ![1,1,x,x,x*q])
      (simpler (x^2) (s^2) L R (q^2) α η γ (v^2) (s*v)⁻¹ v q a.o) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have h₇ : v^2-1 = -(x^4*q^2*α) := by linarith only [h₆]
  simp only [table,simpler,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,mul_grid,Pi.mul_apply]
  simp [factors]
  congr 1 <;> field_simp <;> ring

end Point
end Twisted.Inward
end

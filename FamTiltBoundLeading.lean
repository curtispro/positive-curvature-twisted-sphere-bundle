import FamTiltBoundBase

/-! Unscaled entries in the basis N,-E,V_b,U. In the wedge convention
of Section4 this gives coordinates (-NE,-UV_b,EU,-EV_b,NV_b). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

def leading (x χ d e K U V k l : ℝ) (v : Vec) :=
  form K (3*K/4) (37/16) (v 1) (v 0) +
  x * (U*v 1*v 2-V*v 1*v 3)/2 +
  x^2 * ((K^2/16+k^2*χ/16)*(v 2)^2 + l*χ/16 * v 2 * v 3 +
    (K^2/16+((4-2*k^2)*χ+d)/32)*(v 3)^2 -
    k*(3*χ+d)/8 * v 2 * v 4 + r χ d e * (v 4)^2)

def m₂ (χ K k : ℝ) := ((K^2-4^2)+(k^2-2^2)*χ)/16
def m₃ (χ K k : ℝ) := ((K^2-4^2)-(k^2-2^2)*χ)/16
def mz (χ d e k : ℝ) := -((k-2)*((3*χ+d)/Real.sqrt (W χ d e)))/16

def shift (χ d e K U V k l : ℝ) : Mat :=
  !![0,3*(K-4)/4,0,0,0;
     3*(K-4)/4,K-4,U/4,-V/4,0;
     0,U/4,m₂ χ K k,l*χ/32,mz χ d e k;
     0,-V/4,l*χ/32,m₃ χ K k,0;
     0,0,mz χ d e k,0,0]

theorem scaled_leading (hw : 0 < W χ d e) (x K U V k l : ℝ) (v : Vec) :
    leading x χ d e K U V k l v = (reference x χ d e).value v +
      perturbation (shift χ d e K U V k l) (scale x (W χ d e) v) := by
  have he : mz χ d e k * Real.sqrt (W χ d e) = -((k-2)*(3*χ+d))/16 := by
    have hp := Real.sqrt_pos.mpr hw
    unfold mz
    field_simp
  simp [leading,reference,Blocks.value,form,a,b,a₃,perturbation,Fin.sum_univ_succ,shift,scale,m₂,m₃]
  linear_combination -2*x^2*v 2*v 4*he

end Twisted.TiltBound
end

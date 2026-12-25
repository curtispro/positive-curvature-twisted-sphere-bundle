import FamEndReduction

/-! Normalized inward operator. The unnormalized brackets are [A,V] = k U,
[A,U] = -k V, [V,U] = H A + m V. All angular factors are continuous
even along sequences on which the cutoff weight tends to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}

abbrev Angular := Fin 7 → ℝ
def origin : Angular := ![2,0,0,2,0,0,0]

def grid (r s t a b c g h j l v : ℝ) : Mat :=
  !![r,s,0,0,0;
     s,t,a,b,c;
     0,a,g,h,j;
     0,b,h,l,0;
     0,c,j,0,v]

def mat (z : K) (p : P) (o : Angular) : Mat :=
  let t := p 0
  let U := p 1
  let L := p 2
  let J := p 6
  let w := z 0
  let α := z 1 * p 3
  let η := ((4*z 1+z 2)*p 3 + z 1*p 4) * p 7 / 2
  let γ := ((12*z 1+7*z 2+z 3)*p 3 + (7*z 1+2*z 2)*p 4 + z 1*p 5) * p 7 / 2
  let b := 1 - t^2*w*α
  let H := o 0
  let k := o 3
  grid (p 8)
    (J*(3*U*L*H/2 + t^2*w*U*η*H + (-t*w*η + t*w*α*L/2)*k))
    (J^2*(-3*t*U^2*H^2+2*t^2*U*w*α*H*k+8*U*b*H+t^3*(w*α)^2*k^2)/4)
    (J*(U*o 2 + t*w*α*k*o 6)/2)
    (J*Real.sqrt (p 7)*(-U*o 1+t*w*α*o 5)/2)
    (-t*Real.sqrt w*η*o 6)
    (J^2*(U^2*H^2-2*t*U*w*α*H*k+w*α*(3*b+1)*k^2)/4)
    (-J^2*Real.sqrt b*α*w*o 4/2)
    (J*Real.sqrt w*((t*U*H-(3*b+1)*k)*η/2+L*α*k))
    (J^2*(U^2*H^2+2*t*U*w*α*H*k-w*α*(b+3)*k^2)/4+L*w*η)
    (γ+t^2*w*η^2)

theorem at_origin (z : K) :
    mat z base origin =
    grid (37/16) 3 4 0 0 0 (a (z 0*z 1)) 0 (Real.sqrt (z 0)*b (z 1) (z 2))
      (a₃ (z 0*z 1) (z 0*z 2)) (r (z 1) (z 2) (z 3)) := by
  simp [mat,base,origin,a,b,a₃,r]
  congr 1 <;> ring

theorem grid_apply (r s t a b c g h j l v : ℝ) (ξ : Vec) :
    perturbation (grid r s t a b c g h j l v) ξ =
      r * ξ 0 ^ 2 + 2*s*ξ 0*ξ 1 + t * ξ 1 ^ 2 +
      2*a*ξ 1*ξ 2 + 2*b*ξ 1*ξ 3 + 2*c*ξ 1*ξ 4 +
      g * ξ 2 ^ 2 + 2*h*ξ 2*ξ 3 + 2*j*ξ 2*ξ 4 + l*ξ 3^2 + v*ξ 4^2 := by
  simp [grid,perturbation,Fin.sum_univ_succ]
  ring

theorem at_round (hw : 0 < W χ d e) (x : ℝ) (ξ : Vec) :
    perturbation (mat (params χ d e) base origin) (scale x (W χ d e) ξ) =
      (TiltBound.reference x χ d e).value ξ := by
  rw [at_origin,grid_apply]
  simp [params,scale,TiltBound.reference,Blocks.value,form,a,b,a₃,r]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hw.le]
  ring

end Twisted.Inward
end

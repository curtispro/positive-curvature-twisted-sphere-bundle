import FamCollarConnection

/-! Evaluate the cylinder curvature on an arbitrary bivector before
imposing decomposability. Its four-form summand is explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8800000
namespace Twisted.FamCollar
open Geo Geo.Koszul
variable (u v : Radius) {t : ℝ} (ht : regular t) (q : Label)

def transverse (a b : ℝ) (z : Six) : ScaledBlocks.Vec :=
  ![a*z 1,b*z 4,-a*z 3,a*b*z 5,b*z 2]

def adjusted (t : ℝ) :=
  cyclic (u.val t) (v.val t) (deriv u.val t / u.val t) (deriv v.val t / v.val t)
    (-deriv (deriv u.val) t / u.val t) (-deriv (deriv v.val) t / v.val t)

def cross (t : ℝ) :=
  let a := u.val t
  let b := v.val t
  (-(1/(a*b)+a/b-b/a)*(deriv u.val t/a) - (b/a+1/(a*b)-a/b)*(deriv v.val t/b))

attribute [local simp] conn_00 conn_01 conn_02 conn_03 conn_10 conn_11 conn_12 conn_13
  conn_20 conn_21 conn_22 conn_23 conn_30 conn_31 conn_32 conn_33

theorem curvature_formula (z : Six) :
    sixSquare z (curvature ht q (metric u v)) =
      (adjusted u v t).value (transverse (u.val t) (v.val t) z) +
        2*u.val t*v.val t*cross u v t*(z 0*z 5 + z 1*z 4 - z 2*z 3) := by
  have hu := u.pos ht
  have hv := v.pos ht
  simp [sixSquare,sixEval,curvature,linear,metric_pair,dir,bracket,← D_U,← D_L,← D_M,
    adjusted,transverse,cyclic,ScaledBlocks.Blocks.value,ScaledBlocks.form,cross]
  field_simp
  ring

end Twisted.FamCollar
end

import GeoChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace Twisted.Geo.Change
variable (h : Change)

/-- Before minimization, the flat coefficient changes by a quadratic
translation of the four tilt coordinates and the linearized Lie term. -/
theorem transport :
    h.P*h.Q*(intrinsic h.raw + h.twiceL) +
    h.Q*((ba h.raw)^2 - (ba h.gauged)^2 - aa h.raw * ca h.raw) +
    h.P*((bb h.raw)^2 - (bb h.gauged)^2 - ab h.raw * cb h.raw) =
    -h.m * h.sumE1 - h.n * h.sumE2 + D h.c * h.sumG1 + D h.d * h.sumG2 := by
  simp only [intrinsic,aa,ab,ba,bb,ca,cb,twiceL,llTK,llTT,llKK,flow,raw,gauged,bare,
    sumE1,sumE2,sumG1,sumG2,za,zb,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring


end Twisted.Geo.Change
end

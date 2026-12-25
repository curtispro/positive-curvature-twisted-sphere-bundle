import GeoChange

/-! Change in the linear term of each of the two curvature blocks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo.Change
open PolarCalculation

/-- The values and first two derivatives of the orbit weights at the
point. No conditions on the other six components are used here. -/
structure MathAt (h : Change) {t : ℝ} (ht : regular t) (q : Label) : Prop where
  P : atR ht q h.P = (f₁ t)^2
  Q : atR ht q h.Q = (f₂ t)^2
  DP : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t
  DQ : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t
  DDP : atR ht q (D (D h.P)) = 2*f₁ t*deriv (deriv f₁) t + 2*(deriv f₁ t)^2
  DDQ : atR ht q (D (D h.Q)) = 2*f₂ t*deriv (deriv f₂) t + 2*(deriv f₂ t)^2

namespace MathAt
variable {h : Change} {t : ℝ} {ht : regular t} {q : Label} (hM : h.MathAt ht q)
include hM
set_option linter.unusedSimpArgs false

theorem E1_shift :
    E1 ht q h.raw = E1 ht q h.gauged +
      rad₁ t * (-f₁ t * atR ht q h.m) + off₁ t * (f₂ t * atR ht q (D h.d)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [E1,E1,h.aa_eq,h.ba_eq,h.ab_eq]
  simp only [rowA,rowB,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_mul,D_one,
    D_ofNat,U_add,U_sub,U_mul,U_one,U_ofNat,D_U,h.pconst,h.qconst,zero_add,add_zero,
    zero_mul,mul_zero,neg_zero,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,
    hM.P,hM.Q,hM.DP,hM.DQ,hM.DDP,hM.DDQ,
    rad₁,rad₂,off₁,off₂,ang₁,ang₂,curv₃,curv₁,curv₂,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂]
  field_simp
  ring

theorem E2_shift :
    E2 ht q h.raw = E2 ht q h.gauged +
      rad₂ t * (-f₂ t * atR ht q h.n) + off₂ t * (-f₁ t * atR ht q (D h.c)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [E2,E2,h.ab_eq,h.bb_eq,h.aa_eq]
  simp only [rowA,rowB,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_mul,D_one,
    D_ofNat,U_add,U_sub,U_mul,U_one,U_ofNat,D_U,h.pconst,h.qconst,zero_add,add_zero,
    zero_mul,mul_zero,neg_zero,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,
    hM.P,hM.Q,hM.DP,hM.DQ,hM.DDP,hM.DDQ,
    rad₁,rad₂,off₁,off₂,ang₁,ang₂,curv₃,curv₁,curv₂,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂]
  field_simp
  ring

theorem G2_shift :
    G2 ht q h.raw = G2 ht q h.gauged +
      off₁ t * (-f₁ t * atR ht q h.m) + ang₁ t * (f₂ t * atR ht q (D h.d)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [G2,G2,h.bb_eq,h.cb_eq,h.ba_eq]
  simp only [rowA,rowB,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_mul,D_one,
    D_ofNat,U_add,U_sub,U_mul,U_one,U_ofNat,D_U,h.pconst,h.qconst,zero_add,add_zero,
    zero_mul,mul_zero,neg_zero,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,
    hM.P,hM.Q,hM.DP,hM.DQ,hM.DDP,hM.DDQ,
    rad₁,rad₂,off₁,off₂,ang₁,ang₂,curv₃,curv₁,curv₂,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂]
  field_simp
  ring

theorem negG1_shift :
    -G1 ht q h.raw = -G1 ht q h.gauged +
      off₂ t * (-f₂ t * atR ht q h.n) + ang₂ t * (-f₁ t * atR ht q (D h.c)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [G1,G1,h.ba_eq,h.ca_eq,h.bb_eq]
  simp only [rowA,rowB,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_mul,D_one,
    D_ofNat,U_add,U_sub,U_mul,U_one,U_ofNat,D_U,h.pconst,h.qconst,zero_add,add_zero,
    zero_mul,mul_zero,neg_zero,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,
    hM.P,hM.Q,hM.DP,hM.DQ,hM.DDP,hM.DDQ,
    rad₁,rad₂,off₁,off₂,ang₁,ang₂,curv₃,curv₁,curv₂,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂]
  field_simp
  ring

end MathAt
end Twisted.Geo.Change
end

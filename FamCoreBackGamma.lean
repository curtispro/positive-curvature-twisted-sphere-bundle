import FamCoreBackJet
/- Christoffel symbols along the splitting, and second normal derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

lemma dzP (c : Chart) {m : I4} (hm : 2 ≤ m.val) :
    P c m = fun _ => 0 := by ext; simp [P,radial_zero c _ hm]

lemma pd2_norm (k l : I4) (x : X) :
    partialD l (partialD k norm2) x = 2*D k l := by
  rw [pd_norm2,pd_mul contDiff_const (smInner _),pd_inner,pd_const,Dswap l k]
  simp [D]

include hx in
lemma dd_nn (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (k l : I4) :
    ddg (pol a p) c x m n k l =
      2*partialD l (P c k) x*D m n +
      K c x*(-30*D k l*D m n + 7*(D k m*D l n+D l m*D k n)) := by
  have hs := scale_smooth c
  have hk := smK c
  have hz := smNorm
  have hm' := smInner (Atlas.e m)
  have hn' := smInner (Atlas.e n)
  have hp := smoothP c k
  simp only [ddg,dg,pol_nn a p c _ hm hn]
  simp (disch := fun_prop) only [pd2_add,pd2_mul,pd2_norm]
  simp (disch := fun_prop) only [pd_mul,pd_add,pd_const,pd_norm2,
    pd_inner,pd_scale,norm2_zero hx,inner_zero hx,D]
  ring

lemma dg_swap (a p : ℝ) (c : Chart) (x : X) (i j k : I4) :
    dg (pol a p) c x j i k = dg (pol a p) c x i j k := by
  unfold dg
  simp_rw [pol_sym a p c _ i j]
lemma dd_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    ddg (pol a p) c x j i k l = ddg (pol a p) c x i j k l := by
  unfold ddg
  simp_rw [dg_swap a p c _ i j]
lemma gamma_swap (a p : ℝ) (c : Chart) (x : X) (i j k : I4) :
    christoffel (pol a p) c x j i k = christoffel (pol a p) c x i j k := by
  unfold christoffel;rw [dg_swap a p c x i j k,add_comm]

include ha hx
lemma gamma_nn (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (k : I4) :
    christoffel (pol a p) c x m n k = 0 := by
  unfold christoffel
  rw [dg_nn p c hx hm hn]
  rcases lt_or_ge k.val 2 with hk|hk
  · rw [dg_swap a p c x k n,dg_swap a p c x k m,
      dg_bn ha p c hx hk hn,dg_bn ha p c hx hk hm,Dswap m n,Aswap m n]
    ring
  · rw [dg_nn p c hx hn hk,dg_nn p c hx hm hk,dzP c hm,dzP c hn,dzP c hk];ring

lemma gamma_bn (hi : i.val < 2) (hm : 2 ≤ m.val) (k : I4) :
    christoffel (pol a p) c x i m k = P c i x*D m k + Q a p c i x*A m k := by
  unfold christoffel
  rw [dg_bn ha p c hx hi hm]
  rcases lt_or_ge k.val 2 with hk|hk
  · rw [dg_swap a p c x k m,dg_bn ha p c hx hk hm,dg_bb ha p c hx hi hk,
      (baseB a p c i k).zero (smoothBase ha p c i k) hm,Dswap k m,Aswap k m]
    simp [Dz hk,Dz hi,Az hk,Az hi]
  · rw [dg_nn p c hx hm hk,dg_bn ha p c hx hi hk,Dswap m k,Aswap m k]
    ring

lemma gamma_bb (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) :
    christoffel (pol a p) c x i j m = 0 := by
  unfold christoffel
  rw [dg_bn ha p c hx hj hm,dg_bn ha p c hx hi hm,dg_bb ha p c hx hi hj,
    (baseB a p c i j).zero (smoothBase ha p c i j) hm]
  simp [Dz hi,Dz hj,Az hi,Az hj]

end Twisted.Metric10.CoreBack
end

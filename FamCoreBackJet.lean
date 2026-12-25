import FamCoreBackCalculus
/- The metric first derivatives and mixed second derivatives at a core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


lemma smoothP (c : Chart) (i : I4) : ContDiff ℝ ∞ (P c i) :=
  (scale_smooth c).mul (radial_smooth c _)
lemma smoothQ {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i : I4) :
    ContDiff ℝ ∞ (Q a p c i) := (scale_smooth c).mul (W_smooth ha p c _)
lemma smoothT {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (T a p c i j) := (scale_smooth c).mul
      (((radial_smooth c _).mul (radial_smooth c _)).add ((W_smooth ha p c _).mul (W_smooth ha p c _)))
lemma smoothBase {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (base a p c i j) :=
  (((horiz_smooth ha p c _).sub (horiz_smooth ha p c _)).sub (horiz_smooth ha p c _)).div_const _
lemma baseB (a p : ℝ) (c : Chart) (i j : I4) : Base (base a p c i j) := by
  intro x y h₀ h₁;unfold base;simp only [horiz_base a p c _ x y h₀ h₁]
lemma smNorm : ContDiff ℝ ∞ norm2 := by unfold norm2;fun_prop
lemma smInner (v : X) : ContDiff ℝ ∞ (fun y => innerF y v) := by unfold innerF;fun_prop
lemma smArea (v : X) : ContDiff ℝ ∞ (fun y => areaF y v) := by unfold areaF;fun_prop
lemma smK (c : Chart) : ContDiff ℝ ∞ (K c) := ((lam_smooth c).pow 2).pow 2

def D (i j : I4) := innerF (Atlas.e i) (Atlas.e j)
def A (i j : I4) := areaF (Atlas.e i) (Atlas.e j)
lemma Dswap (i j : I4) : D j i = D i j := by unfold D innerF;ring
lemma Aswap (i j : I4) : A j i = -A i j := by unfold A areaF;ring
lemma Dz {i : I4} (hi : i.val < 2) (j : I4) : D i j = 0 := by
  fin_cases i <;> simp [D,innerF,Atlas.e] at *
lemma Az {i : I4} (hi : i.val < 2) (j : I4) : A i j = 0 := by
  fin_cases i <;> simp [A,areaF,Atlas.e] at *

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include hx in
lemma inner_zero (v : X) : innerF x v=0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [innerF,h₁,h₂]

include hx in
lemma area_zero (v : X) : areaF x v=0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [areaF,h₁,h₂]

include ha hx

lemma dg_bb (hi : i.val<2) (hj : j.val<2) (k : I4) :
    dg (pol a p) c x i j k = partialD k (base a p c i j) x := by
  simp only [dg,pol_bb a p c _ hi hj]
  rw [pd_add (smoothBase ha p c i j) ((smoothT ha p c i j).mul smNorm),
    pd_mul (smoothT ha p c i j) smNorm,pd_norm2]
  simp [norm2_zero hx,inner_zero hx]

lemma dg_bn (hi : i.val<2) (hm : 2≤ m.val) (k : I4) :
    dg (pol a p) c x i m k = P c i x*D k m + Q a p c i x*A k m := by
  simp only [dg,pol_bn a p c _ hi hm]
  rw [pd_add ((smoothP c i).mul (smInner _)) ((smoothQ ha p c i).mul (smArea _)),
    pd_mul (smoothP c i) (smInner _),pd_mul (smoothQ ha p c i) (smArea _),pd_inner,pd_area]
  simp [D,A,inner_zero hx,area_zero hx]

omit ha in
lemma dg_nn (hm : 2≤ m.val) (hn : 2≤n.val) (k : I4) :
    dg (pol a p) c x m n k = 2*P c k x*D m n := by
  have hs := scale_smooth c
  have hk := smK c
  have hz := smNorm
  have hm' := smInner (Atlas.e m)
  have hn' := smInner (Atlas.e n)
  simp only [dg,pol_nn a p c _ hm hn]
  simp (disch := fun_prop) only [pd_add,pd_mul,pd_const,pd_norm2,pd_inner,pd_scale,
    norm2_zero hx,inner_zero hx,D]
  ring

lemma dd_bb (hi : i.val<2) (hj : j.val<2) (k l : I4) :
    ddg (pol a p) c x i j k l =
      partialD l (partialD k (base a p c i j)) x + 2*T a p c i j x*D k l := by
  simp only [ddg,dg,pol_bb a p c _ hi hj]
  rw [pd2_add (smoothBase ha p c i j) ((smoothT ha p c i j).mul smNorm),
    pd2_mul (smoothT ha p c i j) smNorm,pd_norm2,pd_norm2]
  rw [pd_mul contDiff_const (smInner _),pd_inner,pd_const]
  simp only [norm2_zero hx,inner_zero hx,D]
  unfold innerF
  ring

lemma dd_bn (hi : i.val<2) (hm : 2≤ m.val) (k l : I4) :
    ddg (pol a p) c x i m k l =
      partialD k (P c i) x*D l m + partialD k (Q a p c i) x*A l m +
      (partialD l (P c i) x*D k m + partialD l (Q a p c i) x*A k m) := by
  simp only [ddg,dg,pol_bn a p c _ hi hm]
  rw [pd2_add ((smoothP c i).mul (smInner _)) ((smoothQ ha p c i).mul (smArea _)),
    pd2_mul (smoothP c i) (smInner _),pd2_mul (smoothQ ha p c i) (smArea _)]
  simp only [pd_inner,pd_area,pd_const,inner_zero hx,area_zero hx,D,A]
  ring

end Twisted.Metric10.CoreBack
end

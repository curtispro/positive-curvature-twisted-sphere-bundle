import FamCoreBackCross
/- Round base curvature in affine coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def r (x : X) := 1+x 0^2+x 1^2
def f (x : X) := 1/r x^2
lemma rpos (x : X) : 0 < r x := by unfold r;positivity
lemma fpos (x : X) : 0 < f x := by have := rpos x;unfold f;positivity
lemma r_smooth : ContDiff ℝ ∞ r := by unfold r;fun_prop
lemma f_smooth : ContDiff ℝ ∞ f :=
  contDiff_const.div (r_smooth.pow 2) fun x => pow_ne_zero _ (rpos x).ne'

lemma Dsq (c : Chart) (x : X) : Core.D c x^4 = r x^2 := by
  rw [show 4=2*2 from rfl,pow_mul,Core.D_sq,Complex.normSq_apply]
  simp only [Atlas.z,r]
  ring

lemma pd_r (i : I4) (x : X) :
    partialD i r x = 2*(x 0*Atlas.e i 0 + x 1*Atlas.e i 1) := by
  unfold r
  simp (disch := fun_prop) only [sq,pd_add,pd_mul,pd_const,pd_coord]
  ring

lemma pd_invpow (i : I4) (x : X) (n : ℕ) :
    partialD i (fun y => 1/r y^n) x =
      -(n:ℝ)*partialD i r x/r x^(n+1) := by
  have hi := along r_smooth x (Atlas.e i)
  have hs : ContDiff ℝ ∞ (fun y => 1/r y^n) :=
    contDiff_const.div (r_smooth.pow n) fun x => pow_ne_zero _ (rpos x).ne'
  have hu := rpos x
  have hd := (hasDerivAt_const (0:ℝ) 1).div (hi.pow n) (by simpa using pow_ne_zero n hu.ne')
  have he := (along hs x (Atlas.e i)).unique hd
  unfold partialD
  rw [he]
  simp only [zero_smul,add_zero,Pi.pow_apply]
  cases n
  · simp
  · simp only [Nat.succ_sub_one,pow_succ]
    field_simp
    ring

lemma pd_f {i : I4} (hi : i.val < 2) : partialD i f = fun x => -4*x i/r x^3 := by
  ext x
  unfold f;rw [pd_invpow,pd_r]
  fin_cases i <;> simp [Atlas.e] at * <;> ring

lemma pd2_f {i : I4} (hi : i.val < 2) (x : X) :
    partialD i (partialD i f) x = -4/r x^3+24*x i^2/r x^4 := by
  have hv : ContDiff ℝ ∞ (fun y => 1/r y^3) :=
    contDiff_const.div (r_smooth.pow 3) fun y => pow_ne_zero _ (rpos y).ne'
  have he : partialD i f = fun y => (-4*y i)*(1/r y^3) := by
    rw [pd_f hi];ext;ring
  rw [he,pd_mul (contDiff_const.mul (contDiff_apply ℝ ℝ i)) hv,
    pd_mul contDiff_const (contDiff_apply ℝ ℝ i),pd_coord,pd_const,pd_invpow,pd_r]
  fin_cases i <;> simp [Atlas.e] at * <;> ring

lemma base_diag (a : ℝ) (c : Chart) {i : I4} (hi : i.val<2) : base a 0 c i i = f := by
  ext x
  fin_cases i <;> simp [base_expr,f,Dsq,latitude,Atlas.e] at *

lemma base_zero (a : ℝ) (c : Chart) : base a 0 c 0 1 = fun _ => 0 := by
  ext x; simp [base_expr,Dsq,latitude,Atlas.e]

lemma base_zero' (a : ℝ) (c : Chart) : base a 0 c 1 0 = fun _ => 0 := by
  ext x; simp [base_expr,Dsq,latitude,Atlas.e]

end Twisted.Metric10.CoreBack
end

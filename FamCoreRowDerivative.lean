import FamCoreRowCurvature
/- The first variation of the numerator is the contraction of a single
   four-tensor. The exact centered formula uses no numerical differentiation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


def Centered (f : ℝ → ℝ) := HasDerivAt f ((f 1 - f (-1))/2) 0

namespace Centered
variable {f k : ℝ → ℝ}
lemma add (h : Centered f) (g : Centered k) : Centered (fun r => f r+k r) :=
  (HasDerivAt.fun_add h g).congr_deriv (by ring)
lemma sub (h : Centered f) (g : Centered k) : Centered (fun r => f r-k r) :=
  (HasDerivAt.fun_sub h g).congr_deriv (by ring)
lemma half (h : Centered f) : Centered (fun r => f r/2) :=
  (HasDerivAt.div_const h 2).congr_deriv (by ring)
lemma sum {f : I4 → ℝ → ℝ} (h : ∀ i, Centered (f i)) :
    Centered (fun s => ∑ i, f i s) := by
  unfold Centered at *
  simpa only [Finset.sum_div,← Finset.sum_sub_distrib] using
    HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)

lemma affine (A B : ℝ) : Centered (fun r => A+r*B) :=
  (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A).congr_deriv (by ring)

lemma quad (A B C D E : ℝ) : Centered (fun r => (A+r*B)*C*(D+r*E)) :=
  ((((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A).mul_const C |>.fun_mul
    (((hasDerivAt_id' (0:ℝ)).mul_const E).const_add D)).congr_deriv (by ring)
end Centered

def quad (T : Four) (u v w z : X) :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l*u i*v j*w k*z l

namespace Parity
variable {g h : Atlas.Tensor} {c : Chart} {x : X} (d : Parity g h c x)
include d

lemma centered_dd (i j k l : I4) :
    Centered (fun s => ddg (family g h 0 s) c x i j k l) := by
  have hz : ddg 0 c x i j k l = 0 := by simp [ddg,dg,partialD]
  simp only [ddg_family d.metric.variation d.variation zero_variation,hz,mul_zero,add_zero]
  exact Centered.affine _ _

lemma centered_cont (i j k l : I4) :
    Centered (fun s => contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l) := by
  have hz (i j k : I4) : christoffel 0 c x i j k = 0 := by simp [christoffel,dg,partialD]
  simp only [contract,christoffel_family d.metric.variation d.variation zero_variation,
    hz,mul_zero,add_zero,d.inv_frozen]
  exact Centered.sum fun _ => Centered.sum fun _ => Centered.quad _ _ _ _ _

lemma R_derivative (i j k l : I4) :
    HasDerivAt (fun s => R g h c x s i j k l) (changeR g h c x i j k l) 0 := by
  exact ((((((d.centered_dd j k i l).add (d.centered_dd i l j k)).sub
    (d.centered_dd j l i k)).sub (d.centered_dd i k j l)).half).add
    (d.centered_cont i l j k)).sub (d.centered_cont i k j l)

lemma derivative {u v : X} (hx : (x,u,v) ∈ unitFrames g c) :
    deriv (N g h (unitFrame g c (x,u,v) hx)) 0 = quad (changeR g h c x) u v u v := by
  apply HasDerivAt.deriv
  unfold N numerator quad
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.fun_sum
  intro l _
  exact ((((d.R_derivative i j k l).mul_const (u i)).mul_const (v j)).mul_const (u k)).mul_const (v l)

end Parity

end Twisted.Metric10.CoreRow
end

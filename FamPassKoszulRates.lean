import FamPassKoszulBlock
import FamPassTaylor

/-! Exact radial first derivatives and the fixed quadratic coefficient.
The determinant is differentiated as well as the two numerators. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology
open scoped ContDiff

variable (b d e x P Q R : ℝ)

def det (s : ℝ) := (b+s*(x*P))*(1+s*(x*R)) - (s*(x*Q))^2

def a44 (s : ℝ) :=
  -e/2 + quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (d+s*P) (s*Q) (d+s*P) (s*Q)

def a45 (s : ℝ) :=
  quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (d+s*P) (s*Q) (s*Q) (s*R)

def a55 (s : ℝ) :=
  quotient (b+s*(x*P)) (s*(x*Q)) (1+s*(x*R)) (s*Q) (s*R) (s*Q) (s*R)

variable {b} (hb : b ≠ 0)
include hb in
theorem det_ne : ∀ᶠ s in 𝓝 (0:ℝ), det b x P Q R s ≠ 0 := by
  have hc : Continuous (det b x P Q R) := by unfold det; fun_prop
  exact hc.continuousAt.eventually_ne (by simpa [det])

theorem det_deriv :
    HasDerivAt (det b x P Q R) (x*P+b*(x*R)) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  exact ((((hs.mul_const (x*P)).const_add b).fun_mul
    ((hs.mul_const (x*R)).const_add 1)).fun_sub ((hs.mul_const (x*Q)).fun_pow 2)).congr_deriv
      (by norm_num)

include hb in
theorem a44_deriv :
    HasDerivAt (a44 b d e x P Q R) ((2*(d/b)*P - x*(d/b)^2*P)/4) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  have A := (hs.mul_const (x*P)).const_add b
  have C := hs.mul_const (x*Q)
  have D := (hs.mul_const (x*R)).const_add 1
  have u := (hs.mul_const P).const_add d
  have v := hs.mul_const Q
  have hn := (((D.fun_mul u).fun_mul u).fun_sub
    (C.fun_mul ((u.fun_mul v).fun_add (v.fun_mul u)))).fun_add ((A.fun_mul v).fun_mul v)
  have hd := (det_deriv (b:=b) x P Q R).const_mul 4
  refine ((hn.fun_div hd (by simp [det,hb])).const_add (-e/2)).congr_deriv ?_
  simp [det]
  field_simp
  ring

include hb in
theorem a45_deriv :
    HasDerivAt (a45 b d x P Q R) ((d/b)*Q/4) 0 := by
  have hs := hasDerivAt_id' (0:ℝ)
  have A := (hs.mul_const (x*P)).const_add b
  have C := hs.mul_const (x*Q)
  have D := (hs.mul_const (x*R)).const_add 1
  have u := (hs.mul_const P).const_add d
  have v := hs.mul_const Q
  have w := hs.mul_const R
  have hn := (((D.fun_mul u).fun_mul v).fun_sub
    (C.fun_mul ((u.fun_mul w).fun_add (v.fun_mul v)))).fun_add ((A.fun_mul v).fun_mul w)
  have hd := (det_deriv (b:=b) x P Q R).const_mul 4
  refine (hn.fun_div hd (by simp [det,hb])).congr_deriv ?_
  simp [det]
  field_simp

def left55 (b x P Q R s : ℝ) :=
  ((1+s*(x*R))*Q*Q - s*(x*Q)*(Q*R+R*Q) + (b+s*(x*P))*R*R)/(4*det b x P Q R s)

theorem a55_fact (s : ℝ) : a55 b x P Q R s = s^2 * left55 b x P Q R s := by
  unfold a55 left55 quotient det
  rw [← mul_div_assoc]
  ring

include hb in
theorem left55_smooth : ContDiffAt ℝ 2 (left55 b x P Q R) 0 := by
  unfold left55 det
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by simp [hb])

include hb in
theorem a55_deriv :
    HasDerivAt (a55 b x P Q R) 0 0 := by
  rw [show a55 b x P Q R = _ from funext (a55_fact (b:=b) x P Q R)]
  refine (((hasDerivAt_id' (0:ℝ)).fun_pow 2).fun_mul
    ((left55_smooth x P Q R hb).differentiableAt (by norm_num)).hasDerivAt).congr_deriv ?_
  norm_num

include hb in
theorem a55_second :
    deriv (deriv (a55 b x P Q R)) 0 / 2 = (Q^2/b+R^2)/4 := by
  have h := left55_smooth x P Q R hb
  apply Pass.second_eq
  · rw [show a55 b x P Q R = _ from funext (a55_fact (b:=b) x P Q R)]
    exact (contDiffAt_id.pow 2).mul h
  have hh : left55 b x P Q R 0 = (Q^2/b+R^2)/4 := by
    simp [left55,det]
    field_simp
  rw [← hh]
  refine (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [a55_fact,mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]

end Twisted.Atlas.Moving.Radial
end


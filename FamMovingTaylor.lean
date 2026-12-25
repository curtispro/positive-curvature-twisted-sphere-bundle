import FamPassSamples
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Atlas Weighted Filter Topology

theorem segment_two {f : ℝ → ℝ} {h L δ : ℝ} (hd : 0 < δ)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (t*h))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |deriv (deriv f) (t*h) - L| ≤ δ) :
    |f h - f 0 - deriv f 0*h - L/2*h^2| ≤ δ*h^2 := by
  let a (t : ℝ) := deriv f (t*h)-deriv f 0-L*t*h
  let b (t : ℝ) := f (t*h)-f 0-deriv f 0*(t*h)-L/2*(t*h)^2
  have ha (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt a ((deriv (deriv f) (t*h)-L)*h) t := by
    have hs : ContDiffAt ℝ 1 (deriv f) (t*h) :=
      ((hf t ht).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    have hh := hasDerivAt_id' t
    convert ((((hs.differentiableAt le_rfl).hasDerivAt.comp t
      (hh.mul_const h)).sub_const (deriv f 0)).sub ((hh.const_mul L).mul_const h)) using 1
    ring
  have hab (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |a t| ≤ δ*|h| := by
    have he : a 0 = 0 := by simp [a]
    have hu := Motion.increment (F:=a) (D:=δ*|h|) (by positivity)
      (fun z hz => (ha z hz).differentiableAt) (fun z hz => by
        rw [(ha z hz).deriv,abs_mul]
        exact mul_le_mul_of_nonneg_right (hb z hz) (abs_nonneg _)) t ht
    rwa [he,sub_zero] at hu
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt b (a t*h) t := by
    have hh := (hasDerivAt_id' t).mul_const h
    convert (((((hf t ht).differentiableAt (by norm_num)).hasDerivAt.comp t hh).sub_const
      (f 0)).sub (hh.const_mul (deriv f 0))).sub ((hh.pow 2).const_mul (L/2)) using 1
    unfold a
    ring
  have hr := Motion.increment (F:=b) (D:=δ*h^2) (by positivity)
    (fun z hz => (ht z hz).differentiableAt) (fun z hz => by
      rw [(ht z hz).deriv,abs_mul]
      exact (mul_le_mul_of_nonneg_right (hab z hz) (abs_nonneg h)).trans_eq
        (by rw [mul_assoc,← sq,sq_abs])) 1 ⟨zero_le_one,le_rfl⟩
  simpa [b] using hr

end Twisted.Pass
end

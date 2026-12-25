import FamClock
import FamReturnWeights

/-! Smooth cap cutoff and the ambient spin coordinate identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Glide
open Return7 Filter Topology
def z (x : Atlas.X) : ℝ := 2*(x 1*x 3 - x 0*x 2)
def y (x : Atlas.X) : ℝ := 2*(x 2*x 3 + x 0*x 1)
def m (x : Atlas.X) : ℝ := x 0^2 - x 1^2 - x 2^2 + x 3^2
def W (x : Atlas.X) : ℝ := y x ^ 2 + m x ^ 2

theorem unit (q : Label) : z q.val ^ 2 + W q.val = 1 := by
  have h := q.property
  simp only [Fin.sum_univ_succ] at h
  change q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))) = 1 at h
  calc
    _ = (q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))))^2 := by
      unfold W z y m
      ring
    _ = 1 := by rw [h,one_pow]

theorem smooth_m (n : ℕ) : ContDiff ℝ n m := by unfold m; fun_prop
theorem smooth_W (n : ℕ) : ContDiff ℝ n W := by unfold W y m; fun_prop

@[simp] theorem y_left (u : ℝ) (x : Atlas.X) : y (left u x) = y x := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*y x := by simp [y,left,leftGen,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

@[simp] theorem m_left (u : ℝ) (x : Atlas.X) : m (left u x) = m x := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*m x := by simp [m,left,leftGen,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

@[simp] theorem W_left (u : ℝ) (x : Atlas.X) : W (left u x) = W x := by simp [W]

@[simp] theorem m_spin (u : ℝ) (x : Atlas.X) : m (Hopf.rotate u x) = m x := by
  unfold m
  linarith only [Hopf.rotate_inner u x,Hopf.rotate_outer u x]

theorem y_spin (u : ℝ) (x : Atlas.X) :
    y (Hopf.rotate u x) = y x * Real.cos (2*u) - z x * Real.sin (2*u) := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  simp [y,z,Hopf.rotate]
  ring

theorem z_spin (u : ℝ) (x : Atlas.X) :
    z (Hopf.rotate u x) = z x * Real.cos (2*u) + y x * Real.sin (2*u) := by
  rw [Real.cos_two_mul',Real.sin_two_mul]
  simp [y,z,Hopf.rotate]
  ring

theorem dz (x : Atlas.X) (u : ℝ) : HasDerivAt (fun r => z (Hopf.rotate r x))
    (2*y (Hopf.rotate u x)) u := by
  simp_rw [z_spin,y_spin]
  have hd := (hasDerivAt_id' u).const_mul 2
  convert ((hd.cos.const_mul (z x)).add (hd.sin.const_mul (y x))) using 1
  ring

theorem dy (x : Atlas.X) (u : ℝ) : HasDerivAt (fun r => y (Hopf.rotate r x))
    (-2*z (Hopf.rotate u x)) u := by
  simp_rw [y_spin,z_spin]
  have hd := (hasDerivAt_id' u).const_mul 2
  convert ((hd.cos.const_mul (y x)).sub (hd.sin.const_mul (z x))) using 1
  ring
def cap (a w : ℝ) : ℝ := Real.smoothTransition (2*w/a-1)
def quotient (a w : ℝ) : ℝ := cap a w / w
variable {a : ℝ}
theorem cap_zero (ha : 0 < a) {w : ℝ} (hw : w ≤ a/2) : cap a w = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith)))
theorem cap_one (ha : 0 < a) {w : ℝ} (hw : a ≤ w) : cap a w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h : 2 ≤ 2*w/a := (le_div_iff₀ ha).mpr (by linarith)
    linarith)
theorem cap_lt (ha : 0 < a) {w : ℝ} (hw : w < a) : cap a w < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by
    have h : 2*w/a < 2 := (div_lt_iff₀ ha).mpr (by linarith)
    linarith)
theorem cap_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ n (cap a) := by
  have H : ContDiff ℝ n Real.smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := (n : ℕ∞)))
  exact H.comp (show ContDiff ℝ n (fun w : ℝ => 2*w/a-1) by fun_prop)

theorem quotient_smooth (ha : 0 < a) (n : ℕ) : ContDiff ℝ n (quotient a) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst w
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (half_pos ha)] with t ht
    simp [quotient,cap_zero ha (le_of_lt ht)]
  · exact (cap_smooth a n).contDiffAt.div contDiffAt_id hw
end Twisted.Glide
end

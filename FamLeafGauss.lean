import FamLeafLinear
import Twisted.JointSection

/-! Exact first variation on a flat leaf. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

structure Parallel (g : Tensor) (d : Chart) (F : X → X) (p i j : X) : Prop where
  ii : accel g (inverseField g) d F p i i = 0
  ij : accel g (inverseField g) d F p i j = 0
  ji : accel g (inverseField g) d F p j i = 0
  jj : accel g (inverseField g) d F p j j = 0

theorem bend_zero {a b i j : X} (ha : accel g (inverseField g) d F p a b = 0) :
    bend g k d F p a b i j 0 = 0 := by
  simp [bend,pair,family_at_zero,ha]

theorem first_variation (hg : IsMetric g h) (hk : Variation k) (hf : ContDiffAt ℝ 3 F p)
    {i j : X} (ha : Parallel g d F p i j) (hl : intrinsic g d F p i j = 0)
    (hu : areaSquared g d (F p) (transD F p i) (transD F p j) = 1) :
    HasDerivAt (frameSection g k 0 d (F p,transD F p i,transD F p j))
      (intrinsic k d F p i j) 0 := by
  let A := fun s => areaSquared (family g k 0 s) d (F p) (transD F p i) (transD F p j)
  have hA : DifferentiableAt ℝ A 0 := by
    simp only [A,areaSquared,eval_family]
    fun_prop
  have hz : A 0 = 1 := by simp only [A,family_at_zero,hu]
  have hl' := (((hasDerivAt_id' (0:ℝ)).mul_const (intrinsic k d F p i j)).fun_add
    (bend_deriv hg hk ha.ij ha.ji)).fun_sub (bend_deriv hg hk ha.ii ha.jj)
  have hd := hl'.fun_div hA.hasDerivAt (ne_of_eq_of_ne hz one_ne_zero)
  apply HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_)
  · filter_upwards [nearby hg hk] with s hs
    simp only [frameSection,sectionalAt_directional hs,gauss hs hf,intrinsic_family hg.variation hk hf,
      hl,zero_add,bend,A]
  · simp only [bend_zero ha.ij,bend_zero ha.ii,hz,zero_mul,one_mul,mul_one,sub_zero,add_zero,
      one_pow,div_one]

theorem along_line {f : X → ℝ} (hd : DifferentiableAt ℝ f p) (v : X) :
    deriv (fun s : ℝ => f (p + s • v)) 0 = fderiv ℝ f p v := by
  have h : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv

theorem along_twice (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b w z : X) :
    deriv (fun r : ℝ => deriv (fun s : ℝ => coeff k d F a b (r • z + s • w)) 0) 0 =
      D₂ k d F 0 a b w z := by
  let f := coeff k d F a b
  have he : (fun r : ℝ => deriv (fun s : ℝ => f (r • z + s • w)) 0) =ᶠ[𝓝 0]
       fun r => D₁ k d F (r • z) a b w := by
    have hh : Tendsto (fun r : ℝ => r • z) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const :
        Continuous (fun r : ℝ => r • z)).tendsto 0)
    filter_upwards [hh.eventually (hf.eventually (by simp))] with r hr
    exact along_line ((coeff_smooth hk hr a b).differentiableAt (by norm_num)) w
  refine he.deriv_eq.trans ?_
  simpa only [zero_add] using along_line (D₁_diff (d:=d) hk hf a b w) z

theorem D₂_swap (hk : Variation k) (hf : ContDiffAt ℝ 3 F p) (a b w z : X) :
    D₂ k d F p a b w z = D₂ k d F p a b z w := by
  have h := coeff_smooth (d:=d) hk hf a b
  have H := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  unfold D₂ D₁
  rw [fderiv_clm_apply H (differentiableAt_const w), fderiv_clm_apply H (differentiableAt_const z)]
  simpa using h.isSymmSndFDerivAt (by norm_num) z w

theorem coeff_swap (hk : Variation k) (F : X → X) (a b : X) :
    coeff k d F a b = coeff k d F b a := by
  funext x
  simp only [coeff,coordinateForm_eval,eval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hk.symmetry]
  ring

theorem intrinsic_eq (hk : Variation k) (hf : ContDiffAt ℝ 3 F p) (i j : X) :
    intrinsic k d F p i j = D₂ k d F p i j j i - D₂ k d F p j j i i / 2 -
      D₂ k d F p i i j j / 2 := by
  have hh : D₂ k d F p j i i j = D₂ k d F p i j j i := by
    rw [D₂_swap hk hf]
    unfold D₂ D₁
    rw [coeff_swap hk F j i]
  unfold intrinsic
  rw [hh]
  ring

end Twisted.Atlas.Leaf
end

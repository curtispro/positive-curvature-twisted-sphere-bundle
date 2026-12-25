import FamPolarRowsInput
/- The affine metric differs from its unflattened version by a depth
squared factor times a smooth function of compact inputs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open TiltBound (Valid)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

def errorTerm (a : ℝ) (c : Chart) (i j : I4) (z : Args) :=
  (remainder a c (frameMix (Atlas.e i) (Atlas.e j) 1 1) z -
    remainder a c (Atlas.e i) z - remainder a c (Atlas.e j) z)/2

lemma error_smooth (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (errorTerm a c i j) :=
  (((remainder_smooth ha c _).sub (remainder_smooth ha c _)).sub (remainder_smooth ha c _)).div_const 2

lemma error_germ (hi : SmoothInverse A) (ht : Ends A G) (hg : Strict G) (ε b : ℝ)
    (hx : chartDepth c x < 1/2) (i j : I4) :
    (fun y => metric G A ε b c y i j) =ᶠ[𝓝 x] fun y =>
      conn a p c y i j - chartDepth c y ^ 2 * errorTerm a c i j (inputs G A ε b c y) := by
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  let g := metric G A ε b
  let u := Atlas.e i
  let v := Atlas.e j
  have hh (i j : I4) : eval g c y (Atlas.e i) (Atlas.e j) = g c y i j := by
    simp [eval,Atlas.e,mul_ite]
  have hl : g c y i j = (eval g c y (frameMix u v 1 1) (frameMix u v 1 1) -
      eval g c y u u - eval g c y v v)/2 := by
    unfold u v
    rw [eval_frameMix,hh,hh,hh,hh,show g c y j i = g c y i j from symmetric _ _ _ _ _ _ _ _]
    ring
  change g c y i j = _
  rw [hl]
  simp only [g,u,v,cart_eq hi ht hg ε b c (x:=y) hy,remainder_eq,conn,errorTerm]
  ring

lemma error_bound (ha : 0 < a) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ c : Chart, ∀ i j : I4, ∀ z ∈ Metric.closedBall (0:Args) 1,
      |errorTerm a c i j z| ≤ L ∧ ‖fderiv ℝ (errorTerm a c i j) z‖ ≤ L := by
  let F := fun z : Args => fun c : Chart => fun i j : I4 =>
    (errorTerm a c i j z,fderiv ℝ (errorTerm a c i j) z)
  have hh : Continuous F :=
    continuous_pi fun c => continuous_pi fun i => continuous_pi fun j =>
      (error_smooth ha c i j).continuous.prodMk
        ((error_smooth ha c i j).fderiv_right (m:=∞) (by simp)).continuous
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Args) 1).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro c i j z hz
  have he := (norm_le_pi_norm (F z c i) j).trans ((norm_le_pi_norm (F z c) i).trans
    ((norm_le_pi_norm (F z) c).trans ((hD z hz).trans (le_max_right 1 D))))
  simpa only [F,Prod.norm_def,max_le_iff,Real.norm_eq_abs] using he

lemma pd_square {f g : X → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (k : I4) :
    partialD k (fun y => f y ^ 2 * g y) x =
      2 * f x * partialD k f x * g x + f x ^ 2 * partialD k g x := by
  simp only [sq,partialD,((hf.hasFDerivAt.fun_mul hf.hasFDerivAt).fun_mul hg.hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

lemma pd_estimate {f g : X → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : I4) (ht : 0 < f x) {R L : ℝ} (hd : |partialD i f x| ≤ R)
    (hu : |g x| ≤ L) (he : f x * |partialD i g x| ≤ L*R) :
    |partialD i (fun y => f y ^ 2 * g y) x| ≤ 3*L*R*f x := by
  rw [pd_square hf hg]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos ht,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_pow]
  have hl := (abs_nonneg _).trans hu
  have hr := (abs_nonneg _).trans hd
  have hb := mul_le_mul hd hu (abs_nonneg _) hr
  linear_combination 2*f x*hb + f x*he

end Twisted.Metric10.PolarRows
end

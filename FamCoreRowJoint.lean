import FamCoreRowExtend
/- Continuity of the actual coordinate row extension in all parameters.
   The variables are amplitude, affine-chart point, and dual coframe. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


lemma joint_partial {f : ℝ → X → ℝ} (hf : ContDiff ℝ ∞ (fun t : Param => f t.1 t.2))
    (i : I4) : ContDiff ℝ ∞ (fun t : Param => partialD i (f t.1) t.2) := by
  let F := fun t : Param => f t.1 t.2
  have hh : ContDiff ℝ ∞ (fun t : Param => fderiv ℝ F t (0,Atlas.e i)) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=(0,Atlas.e i)))
  have he (t : Param) : partialD i (f t.1) t.2 = fderiv ℝ F t (0,Atlas.e i) := by
    have h := (hasFDerivAt_const (𝕜:=ℝ) t.1 t.2).prodMk (hasFDerivAt_id t.2)
    have hu := (((hf.differentiable (by simp)) t).hasFDerivAt.comp t.2 h).fderiv
    exact congrArg (fun d : X →L[ℝ] ℝ => d (Atlas.e i)) hu
  simp_rw [he]
  exact hh

variable {a : ℝ} (ha : 0 < a) (s : ℝ) (c : Chart)
include ha

lemma pencil_joint (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => pencil a t.1 s c t.2 i j) :=
  ((conn_joint ha c i j).add (contDiff_const.mul (tang_joint ha c i j))).add
    (contDiff_const (c:=s^2*0))

lemma dg_joint (i j k : I4) :
    ContDiff ℝ ∞ (fun t : Param => dg (pencil a t.1 s) c t.2 i j k) :=
  joint_partial (f:=fun p x => pencil a p s c x i j) (pencil_joint ha s c i j) k

lemma ddg_joint (i j k l : I4) :
    ContDiff ℝ ∞ (fun t : Param => ddg (pencil a t.1 s) c t.2 i j k l) :=
  joint_partial (f:=fun p x => dg (pencil a p s) c x i j k) (dg_joint ha s c i j k) l

lemma gamma_joint (i j k : I4) :
    Continuous (fun t : Param × Axes => christoffel (pencil a t.1.1 s) c t.1.2 i j k) :=
  (((((dg_joint ha s c j k i).add (dg_joint ha s c i k j)).sub
    (dg_joint ha s c i j k)).div_const 2).continuous).comp continuous_fst

lemma cont_joint (i j k l : I4) :
    Continuous (fun t : Param × Axes => contract (pencil a t.1.1 s) (contr t.2) c t.1.2 i j k l) := by
  unfold contract
  refine continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun b _ => ?_
  have he : Continuous (fun t : Param × Axes => contr t.2 c t.1.2 r b) := by
    unfold contr
    exact continuous_finset_sum _ fun _ _ => by fun_prop
  exact ((gamma_joint ha s c i j r).mul he).mul (gamma_joint ha s c k l b)

lemma curvature_joint (i j k l : I4) :
    Continuous (fun t : Param × Axes => curvature (pencil a t.1.1 s) (contr t.2) c t.1.2 i j k l) := by
  have hd (i j k l : I4) := (ddg_joint ha s c i j k l).continuous.comp
    (continuous_fst (Y:=Axes))
  exact (((((hd j k i l).add (hd i l j k)).sub (hd j l i k)).sub (hd i k j l) |>.div_const 2).add
    (cont_joint ha s c i l j k)).sub (cont_joint ha s c i k j l)

lemma cross_joint (i j k l : I4) : Continuous (fun t => cross a c t i j k l) :=
  ((curvature_joint ha 1 c i j k l).sub (curvature_joint ha (-1) c i j k l)).div_const 2

lemma entries_joint :
    Continuous (fun t : Param × Axes => fun c : Chart => entries a c t) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold entries quad
  refine continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ =>
    continuous_finset_sum _ fun w _ => continuous_finset_sum _ fun z _ => ?_
  exact ((((cross_joint ha c u v w z).mul (by fun_prop)).mul (by fun_prop)).mul
    (by fun_prop)).mul (by fun_prop)

end Twisted.Metric10.CoreRow
end

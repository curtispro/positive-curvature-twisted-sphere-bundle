import FamCoreBackDet
/- Joint dependence on amplitude and affine point, up to second derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

open CoreRow (Param joint_partial)
variable {a : ℝ} (ha : 0 < a) (c : Chart)

lemma omega_smooth (v : X) : ContDiff ℝ ∞ (fun y => omega c y v) := by
  have h := Core.section_smooth c
  have hd : ContDiff ℝ ∞ (fun y => qvel c y v) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  unfold omega σ₁
  fun_prop

include ha
lemma W_joint (v : X) : ContDiff ℝ ∞ (fun t : Param => W a t.1 c t.2 v) :=
  contDiff_const.mul (((omega_smooth c v).comp contDiff_snd).sub (CoreRow.spin_joint ha c v))

lemma tr_joint (v : X) : ContDiff ℝ ∞ (fun t : Param => tr a t.1 c v t.2) := by
  have h := W_joint ha c v
  have hl := radial_smooth c v
  have hs := scale_smooth c
  have hk := lam_smooth c
  have he := CoreRow.stretch_joint ha c v
  have hn := smNorm
  have hi := smInner v
  have hj := smArea v
  have hr : ContDiff ℝ ∞ (fun x => round c x v) :=
    contDiff_const.div ((Core.D_smooth c).pow 4) fun x => pow_ne_zero _ (Core.D_pos c x).ne'
  unfold tr coupling horiz
  fun_prop

lemma pol_joint (i j : I4) : ContDiff ℝ ∞ (fun t : Param => pol a t.1 c t.2 i j) :=
  (((tr_joint ha c _).sub (tr_joint ha c _)).sub (tr_joint ha c _)).div_const _

lemma first_joint (i j k : I4) : ContDiff ℝ ∞ (fun t : Param => dg (pol a t.1) c t.2 i j k) :=
  joint_partial (f:=fun p x => pol a p c x i j) (pol_joint ha c i j) k

lemma second_joint (i j k l : I4) :
    Continuous (fun t : Param => ddg (pol a t.1) c t.2 i j k l) :=
  (joint_partial (f:=fun p x => dg (pol a p) c x i j k) (first_joint ha c i j k) l).continuous

lemma tensor_cont {t : Param} (hx : Atlas.w t.2 = 0) (i j k l : I4) :
    ContinuousAt (fun t : Param => tensor a t.1 c t.2 i j k l) t := by
  let M := fun t : Param => matrixAt (pol a t.1) c t.2
  have hh : ∀ i j, ContDiffAt ℝ 0 (fun z => M z i j) t :=
    fun i j => (contDiff_infty.mp (pol_joint ha c i j) 0).contDiffAt
  have hd : (M t).det ≠ 0 := (pos _ _ c hx).det_pos.ne'
  have hi (i j : I4) :
      ContinuousAt (fun z : Param => inverseField (pol a z.1) c z.2 i j) t :=
    (inverse_contDiffAt hh hd i j).continuousAt
  have hg (i j k : I4) : Continuous (fun z : Param => christoffel (pol a z.1) c z.2 i j k) :=
    ((((first_joint ha c j k i).add (first_joint ha c i k j)).sub
      (first_joint ha c i j k)).div_const 2).continuous
  have hc (i j k l : I4) : ContinuousAt (fun z : Param =>
      contract (pol a z.1) (inverseField (pol a z.1)) c z.2 i j k l) t := by
    unfold contract
    have hg' (r s b : I4) : ContinuousAt (fun z : Param => christoffel (pol a z.1) c z.2 r s b) t := (hg r s b).continuousAt
    fun_prop
  have h₂ := second_joint ha c
  exact ((((((h₂ j k i l).add (h₂ i l j k)).sub (h₂ j l i k)).sub (h₂ i k j l)).div_const 2).continuousAt.add
    (hc i l j k)).sub (hc i k j l)

lemma curl_cont (i j : I4) : Continuous (fun t : Param => curl a t.1 c i j t.2) := by
  have hs := scale_smooth c
  have hc (i j : I4) : Continuous (fun t : Param => partialD i (Q a t.1 c j) t.2) :=
    (joint_partial (f:=fun p x => Q a p c j x)
      ((hs.comp contDiff_snd).mul (W_joint ha c (Atlas.e j))) i).continuous
  have hw (v : X) := (W_joint ha c v).continuous
  have hl (v : X) := (radial_smooth c v).continuous
  have hh : Continuous (fun t : Param => U a t.1 c i j t.2) :=
    (hs.continuous.comp continuous_snd).mul
      (((hw _).mul ((hl _).comp continuous_snd)).sub (((hl _).comp continuous_snd).mul (hw _)))
  exact ((hc i j).sub (hc j i)).add (continuous_const.mul hh)

lemma disc_cont {t : Param} (hx : Atlas.w t.2 = 0) :
    ContinuousAt (fun z : Param => disc a z.1 c z.2) t := by
  have hh (i : I4) := (CoreRow.horiz_joint ha c (Atlas.e i)).continuous
  have hb : Continuous (fun z : Param => detB a z.1 c z.2) := by
    unfold detB area
    simp only [baseLinear,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have hl : Continuous (fun z : Param => left c z.2) := by
    simp only [left_eq]
    exact continuous_const.mul (((scale_smooth c).continuous.comp continuous_snd).pow 2)
  have hr := (tensor_cont ha c hx 0 1 0 1).sub
    ((continuousAt_const (y:=kappa)).mul (hb.continuousAt.pow 2))
  exact (((continuousAt_const.mul hl.continuousAt).mul hr).sub
    (continuousAt_const.mul ((curl_cont ha c 0 1).continuousAt.pow 2)))

end Twisted.Metric10.CoreBack
end

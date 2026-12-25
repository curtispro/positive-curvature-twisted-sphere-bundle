import FamRealMetricBasis
/- Reflection of the two normal coordinates in each affine chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


def sign (i : I4) : ℝ := if i < 2 then 1 else -1

def flip : X →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun v i => sign i * v i
    map_add' := by intros;ext;simp [mul_add]
    map_smul' := by intros;ext;simp [mul_left_comm] }

lemma flip_apply (x : X) (i : I4) : flip x i = sign i*x i := rfl

lemma flip_sign (i : I4) : sign i * sign i = 1 := by unfold sign;split <;> norm_num
lemma flip_e (i : I4) : flip (Atlas.e i) = sign i • Atlas.e i := by
  ext j;by_cases hi : i=j <;> simp [flip_apply,Atlas.e,hi]

lemma flip_single (i : I4) : flip (Pi.single i 1) = sign i • (Pi.single i 1 : X) := by
  ext j;by_cases hi : j=i <;> simp [flip_apply,hi]

lemma flip_z (x : X) : Atlas.z (flip x) = Atlas.z x := by
  simp [Atlas.z,flip_apply,sign]

lemma flip_w (x : X) : Atlas.w (flip x) = - Atlas.w x := by
  apply Complex.ext <;> simp [Atlas.w,flip_apply,sign]

lemma flip_at_core {x : X} (hx : Atlas.w x=0) : flip x = x := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  ext i;fin_cases i <;> simp [flip_apply,sign,h₂,h₃]

lemma flip_base (x : X) : Core.base (flip x) = Core.base x := by
  simp [Core.base,flip_z]

lemma flip_label (c : Chart) (x : X) : Core.sectionLabel c (flip x) = Core.sectionLabel c x := by
  unfold Core.sectionLabel
  congr 1
  exact flip_base x

lemma flip_sec (c : Chart) (x : X) : Core.sectionValue c (flip x) = Core.sectionValue c x :=
  congrArg Subtype.val (flip_label c x)

lemma flip_D (c : Chart) (x : X) : Core.D c (flip x) = Core.D c x := by rw [Core.D,flip_base];rfl

lemma flip_square (c : Chart) (x : X) : fiberSquare c (flip x) = fiberSquare c x := by
  simp [fiberSquare,flip_z,flip_w]

lemma flip_depth (c : Chart) (x : X) : chartDepth c (flip x) = chartDepth c x := by
  rw [chartDepth,flip_square];rfl

lemma flip_fiber (c : Chart) (x : X) : Core.fiber c (flip x) = -Core.fiber c x := by
  unfold Core.fiber
  split <;> simp [flip_w,flip_D,neg_div]

lemma flip_normal (c : Chart) (x : X) : Core.normal c (flip x) = -Core.normal c x := by
  ext i;fin_cases i <;> simp [Core.normal,flip_square,flip_fiber]

lemma flip_B (c : Chart) (x : X) : RoundAtlas.B c (flip x) = -RoundAtlas.B c x := by
  simp [RoundAtlas.B,flip_sec,flip_fiber,add_comm]

lemma flip_diff (f : X → X) (h : ContDiff ℝ ∞ f) (x v : X) :
    fderiv ℝ f (flip x) (flip v) = fderiv ℝ (f ∘ flip) x v := by
  rw [fderiv_comp x ((h.differentiable (by simp)) _) (flip.differentiable _),flip.fderiv]
  rfl

lemma flip_dB (c : Chart) (x v : X) :
    fderiv ℝ (RoundAtlas.B c) (flip x) (flip v) = -fderiv ℝ (RoundAtlas.B c) x v := by
  rw [flip_diff _ (RoundAtlas.B_smooth c),show (RoundAtlas.B c ∘ flip) = -RoundAtlas.B c from
    funext (flip_B c),fderiv_neg]
  rfl

lemma flip_horizontal (c : Chart) (x v : X) :
    Core.horizontal c (flip x) (flip v) = Core.horizontal c x v := by
  rw [Core.horizontal,flip_sec,flip_diff _ (Core.section_smooth c),
    show (Core.sectionValue c ∘ flip)=Core.sectionValue c from funext (flip_sec c)]
  rfl

end Twisted.Metric10.CoreRow
end

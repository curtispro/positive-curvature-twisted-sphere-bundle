import FamReturnLift

/-! Smooth extension of the transported end lift in physical Cartesian
    coordinates, including both cores of the twisted bundle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf Kernel9 Filter Topology
open scoped ContDiff

def horizontal (a p : ℝ) (c : Chart) (x v : Atlas.X) : Pair :=
  warp a p (Core.sectionValue c x) (Core.horizontal c x v)

def cartesian (a p : ℝ) (T : Label → Pole.Tensor) (c : Chart) (x u v : Atlas.X) :=
  T (Core.sectionLabel c x) (Core.normal c x)
    (horizontal a p c x u) (horizontal a p c x v)

theorem cartesian_eq (a p : ℝ) (T : Label → Pole.Tensor)
    (he : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    cartesian a p T c x u v = chartDepth c x *
      T (label c x hw) axis (angular a p c x u) (angular a p c x v) := by
  have hq : labelValue c x = rotateI (Core.angle c x) (Core.sectionValue c x) :=
    congrArg Subtype.val (Core.label_spin c hw)
  have hu (w : Atlas.X) : angular a p c x w =
      Pole.rotate (-(2*Core.angle c x)) (horizontal a p c x w) := by
    change warp a p (labelValue c x) (Core.angular c x w) = _
    unfold horizontal
    rw [hq,← warp_frame,← Core.rotate_angular c hw w,rotate_add,neg_add_cancel,rotate_zero]
  rw [hu,hu,Core.label_spin c hw,he,rotate_add,rotate_add,add_neg_cancel,rotate_zero,
    rotate_zero,cartesian,Core.normal_eq c hw,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul]

variable {a : ℝ} (ha : 0 < a) (p : ℝ)
variable {T : Label → Pole.Tensor}

include ha in
theorem cartesian_smooth
    (hs : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧
      ∀ q : Label, B q.val = asContinuous (T q))
    (c : Chart) (u v : Atlas.X) : ContDiff ℝ ∞ (fun x => cartesian a p T c x u v) := by
  obtain ⟨B,hB,he⟩ := hs
  have hm (w : Atlas.X) : ContDiff ℝ ∞ (fun x => horizontal a p c x w) :=
    (warp_smooth ha p).comp (f := fun x => (Core.sectionValue c x,Core.horizontal c x w))
      ((Core.section_smooth c).prodMk (Core.horizontal_smooth c w))
  have eq : (fun x => cartesian a p T c x u v) = fun x =>
      B (Core.sectionValue c x) (Core.normal c x)
        (horizontal a p c x u) (horizontal a p c x v) := by
    funext x; rw [Core.sectionValue,he]; rfl
  rw [eq]
  exact (((hB.comp (Core.section_smooth c)).clm_apply
    (Core.normal_smooth c)).clm_apply (hm u)).clm_apply (hm v)

include ha in
theorem angular_smooth (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => angular a p c y u) x := by
  have h : ContDiffAt ℝ ∞ (fun y => Core.angular c y u) x := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact form_smooth .angular c hw u
    · exact form_smooth .second c hw u
  exact (warp_smooth ha p).contDiffAt.comp x
    (f := fun y => (labelValue c y, Core.angular c y u)) ((labelValue_smooth c hw).prodMk h)

include ha in
theorem regular_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧ ∀ q : Label, B q.val = asContinuous (T q))
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => valueAt a p b T c y u v) x := by
  obtain ⟨B,hB,he⟩ := hs
  have hx := ((hB.contDiffAt.comp x (labelValue_smooth c hw)).clm_apply
      (contDiffAt_const (c := axis))).clm_apply (angular_smooth ha p c hw u)
  have hh := (hb.contDiffAt.comp x (time_smooth c hw)).mul
    (hx.clm_apply (angular_smooth ha p c hw v))
  apply hh.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [valueAt,dif_pos hy]
  simp only [Function.comp_apply]
  rw [show labelValue c y = (label c y hy).val from rfl,he]
  rfl

theorem local_eq (a p : ℝ) (c : Chart) {x : Atlas.X} (hx : chartDepth c x < 1/4)
    (u v : Atlas.X) :
    valueAt a p bMinus tensorMinus c x u v + valueAt a p bPlus tensorPlus c x u v =
      cartesian a p (if c.2 then tensorPlus else tensorMinus) c x u v := by
  by_cases hw : Atlas.w x ≠ 0
  · rw [valueAt,valueAt,dif_pos hw,dif_pos hw]
    by_cases h : c.2 = true
    · rw [if_pos h,cartesian_eq a p _ tensorPlus_equivariant c hw,chartDepth_eq c hw,if_pos h]
      rw [chartDepth_eq c hw,if_pos h] at hx
      obtain ⟨hm,hp,_,_⟩ := right_profiles (t:= time c x) (by linarith)
      rw [hm,hp,zero_mul,zero_add]
    · rw [if_neg h,cartesian_eq a p _ tensorMinus_equivariant c hw,chartDepth_eq c hw,if_neg h]
      rw [chartDepth_eq c hw,if_neg h] at hx
      obtain ⟨hm,hp,_,_⟩ := left_profiles hx
      rw [hm,hp,zero_mul,add_zero]
  · push Not at hw
    simp [valueAt,cartesian,hw,Core.normal_zero c hw]

include ha in
theorem variation : Atlas.Variation (tangential a p) := by
  refine ⟨?_,fun c x i j => congrArg₂ (· + ·)
    (symmetric a p _ tensorMinus_trace c x i j) (symmetric a p _ tensorPlus_trace c x i j),
    compatible_add (compatible _ _ _ _) (compatible _ _ _ _)⟩
  intro c i j n
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hw : Atlas.w x ≠ 0
  · exact contDiffAt_infty.mp
      ((regular_smooth ha p bMinus_smooth tensorMinus_smooth c hw (Pi.single i 1) (Pi.single j 1)).add
       (regular_smooth ha p bPlus_smooth tensorPlus_smooth c hw (Pi.single i 1) (Pi.single j 1))) n
  · push Not at hw
    have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    have hh : ∀ᶠ y in 𝓝 x, chartDepth c y < 1/4 :=
      hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; norm_num))
    have hT : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧
        ∀ q : Label, B q.val = asContinuous ((if c.2 then tensorPlus else tensorMinus) q) := by
      split
      · exact tensorPlus_smooth
      · exact tensorMinus_smooth
    apply (contDiff_infty.mp (cartesian_smooth ha p hT c (Pi.single i 1)
      (Pi.single j 1)) n).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    exact local_eq a p c hy _ _

end Twisted.Glide.Lift

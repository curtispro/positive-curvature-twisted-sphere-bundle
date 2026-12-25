import FamPoleLift

/- Smooth extension of the actual band tensor to the core of each chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Schedule.Spin.BandJet.Bundle
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
open Twisted.Pole (Pair axis perp rotate_add rotate_zero)
open scoped ContDiff

variable (f : Bundle) (L : ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ)

include ha in
lemma cart_smooth (c : Chart) (u v : Atlas.X) : ContDiff ℝ ∞ (fun x => f.cart L a p c x u v) := by
  have hh (w : Atlas.X) : ContDiff ℝ ∞ (fun x => Lift.horizontal a p c x w) :=
    (warp_smooth ha p).comp (f := fun x => (Core.sectionValue c x,Core.horizontal c x w))
      ((Core.section_smooth c).prodMk (Core.horizontal_smooth c w))
  let i : Side := if c.2 then .plus else .minus
  have hz := (f.hs i).comp (Core.section_smooth c)
  have hn (j : Fin 2) := contDiff_pi.mp (Core.normal_smooth c) j
  have hm := ((hn 0).mul (Complex.reCLM.contDiff.comp hz)).add
    ((hn 1).mul (Complex.imCLM.contDiff.comp hz))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact form_smooth L (Core.section_smooth c).contDiffAt hm.contDiffAt
    (hh u).contDiffAt (hh v).contDiffAt

include ha in
lemma regular_smooth (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => f.value L a p c y u v) x := by
  have ht := time_smooth c hw
  have hl := labelValue_smooth c hw
  have h (i : Side) {d : Atlas.X → ℝ} (hd : ContDiffAt ℝ ∞ d x) :
      ContDiffAt ℝ ∞ (fun y => width.χ (d y) *
        form L (labelValue c y) (d y * (f.F i (labelValue c y)).re)
        (Lift.angular a p c y u) (Lift.angular a p c y v)) x := by
    have hj := (Complex.reCLM.contDiff.comp (f.hs i)).comp_contDiffAt x hl
    exact (width_smooth.comp_contDiffAt x hd).mul
      (form_smooth L hl (hd.mul hj) (Lift.angular_smooth ha p c hw u)
        (Lift.angular_smooth ha p c hw v))
  apply ((h .minus ht).add (h .plus (contDiffAt_const (c := Real.pi) |>.sub ht))).congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [value,if_neg hy,pair_eval]

lemma near (t : ℝ) (q : Atlas.X) (b : Bool)
    (ht : (if b then Real.pi-t else t) < 1/8) (u v : Pair) :
    f.pair L t q u v = form L q
      ((if b then Real.pi-t else t) * (f.F (if b then .plus else .minus) q).re) u v := by
  cases b
  · change t < 1/8 at ht
    rw [pair_eval,width.near (show t ≤ 1/8 from ht.le),
      width.far (show 2*(1/8) ≤ Real.pi-t from by linarith [Real.pi_gt_three]),one_mul,zero_mul,add_zero]
    rfl
  · change Real.pi-t < 1/8 at ht
    rw [pair_eval,width.near (show Real.pi-t ≤ 1/8 from ht.le),
      width.far (show 2*(1/8) ≤ t from by linarith [Real.pi_gt_three]),one_mul,zero_mul,zero_add]
    rfl

lemma cart_eq (a p : ℝ) (c : Chart) {x : Atlas.X} (hx : chartDepth c x < 1/8)
    (u v : Atlas.X) : f.value L a p c x u v = f.cart L a p c x u v := by
  by_cases hw : Atlas.w x = 0
  · rw [value,if_pos hw]
  have hq : labelValue c x = rotateI (Core.angle c x) (Core.sectionValue c x) :=
    congrArg Subtype.val (Core.label_spin c hw)
  have hu (w : Atlas.X) : Lift.angular a p c x w =
      Twisted.Pole.rotate (-(2*Core.angle c x)) (Lift.horizontal a p c x w) := by
    change warp a p (labelValue c x) (Core.angular c x w) = _
    unfold Lift.horizontal
    rw [hq,← warp_frame,← Core.rotate_angular c hw w,rotate_add,neg_add_cancel,rotate_zero]
  have he (i : Side) :
      chartDepth c x * (f.F i (rotateI (Core.angle c x) (Core.sectionValue c x))).re =
      Core.normal c x 0 * (f.F i (Core.sectionValue c x)).re +
      Core.normal c x 1 * (f.F i (Core.sectionValue c x)).im := by
    rw [f.equiv,Core.normal_eq c hw]
    simp [Twisted.Pole.rotate,Twisted.Pole.axis,wave_eq,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring
  have ht := chartDepth_eq c hw
  rw [value,if_neg hw,hu,hu,hq,f.near L _ _ c.2 (ht ▸ hx),← ht,form_rot,he]
  rfl

include ha in
lemma tensor_smooth (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun x => f.tensor L a p c x i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hw : Atlas.w x = 0
  · have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    have hh : ∀ᶠ y in 𝓝 x, chartDepth c y < 1/8 :=
      hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; norm_num))
    apply (f.cart_smooth L ha p c (Pi.single i 1) (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    exact f.cart_eq L a p c hy _ _
  · exact f.regular_smooth L ha p c hw _ _

end Twisted.Schedule.Spin.BandJet.Bundle
end

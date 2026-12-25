import StepRegular
import StepCommute
import StepRealMoments
import StepVariation

/-!
# Smoothness of the prescribed fields on the open cylinder

The end amplitudes and their transverse derivatives have smooth extensions
to quaternion space. The two gauge primitives are differentiated only at
regular times. This is sufficient for chartwise smoothness off the cores.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted
open scoped ContDiff
open Filter Topology

namespace Kernel9.SmoothLabel
variable {f g : Label → ℝ}

theorem of_extension (h : ∃ F : Atlas.X → ℝ, ContDiff ℝ ∞ F ∧ ∀ q : Label, F q.val = f q) :
    SmoothLabel f := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨F,contDiff_infty.mp hF,e⟩

theorem const (r : ℝ) : SmoothLabel (fun _ => r) :=
  ⟨fun _ => r, fun _ => contDiff_const, fun _ => rfl⟩

theorem add (hf : SmoothLabel f) (hg : SmoothLabel g) : SmoothLabel (f+g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F+G,fun n => (hF n).add (hG n),fun p => congrArg₂ (· + ·) (eF p) (eG p)⟩

theorem sub (hf : SmoothLabel f) (hg : SmoothLabel g) : SmoothLabel (f-g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F-G,fun n => (hF n).sub (hG n),fun p => congrArg₂ (· - ·) (eF p) (eG p)⟩

theorem mul (hf : SmoothLabel f) (hg : SmoothLabel g) : SmoothLabel (f*g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨F*G,fun n => (hF n).mul (hG n),fun p => congrArg₂ (· * ·) (eF p) (eG p)⟩

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Label → ℝ)
    (h : ∀ i ∈ s, SmoothLabel (F i)) : SmoothLabel (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem neg (hf : SmoothLabel f) : SmoothLabel (-f) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨-F,fun n => (hF n).neg,fun p => congrArg Neg.neg (eF p)⟩

theorem div_const (hf : SmoothLabel f) (c : ℝ) : SmoothLabel (fun p => f p / c) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨fun x => F x/c,fun n => (hF n).div_const _,fun p => congrArg (· / c) (eF p)⟩

theorem const_mul (hf : SmoothLabel f) (c : ℝ) : SmoothLabel (fun p => c * f p) :=
  (const c).mul hf

theorem spin (hf : SmoothLabel f) (s : ℝ) : SmoothLabel (fun p => f (Hopf.spin s p)) :=
  RealMoments.spin_pullback hf s

theorem turnI (hf : SmoothLabel f) (s : ℝ) : SmoothLabel (fun p => f (End8.spinI s p)) := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨fun x => F (End8.rotateI s x),?_,fun p => eF (End8.spinI s p)⟩
  intro n
  exact (hF n).comp ((contDiff_infty.mp End8.rotateI_smooth n).comp
    (f:=fun x : Atlas.X => (s,x)) (contDiff_const.prodMk contDiff_id))

theorem alongI (hf : SmoothLabel f) : SmoothLabel (Gauge9.I f) := Gauge9.smooth_I hf
theorem alongJ (hf : SmoothLabel f) : SmoothLabel (Gauge9.J f) := Gauge9.smooth_J hf
theorem alongK (hf : SmoothLabel f) : SmoothLabel (Gauge9.K f) := Gauge9.smooth_K hf

end Kernel9.SmoothLabel

open Kernel9

namespace Kernel9.RegularField
open Gauge9
variable {f : FieldOnCylinder}

theorem alongI (hf : RegularField f) : RegularField (fun t => I (f t)) := by
  refine hf.angular (D:=End8.generatorI) End8.spinI_zero ?_ ?_
  · intro q
    have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
      ((Real.hasDerivAt_sin 0).smul_const (End8.generatorI q.val))
    simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [End8.generatorI] <;> fun_prop

theorem alongJ (hf : RegularField f) : RegularField (fun t => J (f t)) := by
  refine hf.angular (φ:=spinJ) (D:=generatorJ) ?_ ?_ ?_
  · intro q
    apply Subtype.ext
    simp [spinJ,rotateJ]
  · intro q
    have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
      ((Real.hasDerivAt_sin 0).smul_const (generatorJ q.val))
    simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [generatorJ] <;> fun_prop

theorem alongK (hf : RegularField f) : RegularField (fun t => K (f t)) := by
  refine hf.angular (D:=Hopf.generator) Hopf.spin_zero ?_ (contDiff_infty.mpr Hopf.generator_smooth)
  intro q
  simpa only [Hopf.spin_zero] using Hopf.spin_hasDerivAt q 0

end Kernel9.RegularField

namespace Gauge9

theorem f₁sq_smooth (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ f₁sq t := by
  have hz : ContDiffAt ℝ ∞ z t := (contDiffAt_infty.mpr (Hopf.ρ_smooth ht)).pow 2
  have hp := z_pos ht
  have h : ContDiffAt ℝ ∞ (fun u => z u * (z u+4) / ((z u)^2 + 4*z u + 1)) t :=
    (hz.mul (hz.add contDiffAt_const)).div (((hz.pow 2).add
      (contDiffAt_const.mul hz)).add contDiffAt_const) (by dsimp; positivity)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using f₁sq_eq hx

theorem f₂sq_smooth (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ f₂sq t :=
  (f₁sq_smooth _ (reflected_regular ht)).comp t (f:=fun u => Real.pi-u)
    (contDiffAt_const.sub contDiffAt_id)

theorem primitive_smooth_of_inverse {G f : ℝ → ℝ}
    (hd : ∀ {t}, regular t → HasDerivAt G (f t)⁻¹ t)
    (hf : ∀ t, regular t → ContDiffAt ℝ ∞ f t) (hp : ∀ {t}, regular t → 0 < f t)
    (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ G t := by
  have h : ContDiffOn ℝ ∞ G (Set.Ioo 0 Real.pi) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun u hu => (hd hu).differentiableAt.differentiableWithinAt,?_⟩
    have h' : ContDiffOn ℝ ∞ (fun u => (f u)⁻¹) (Set.Ioo 0 Real.pi) :=
      fun u hu => ((hf u hu).inv (hp hu).ne').contDiffWithinAt
    exact h'.congr (fun _ hu => (hd hu).deriv)
  exact h.contDiffAt (Ioo_mem_nhds ht.1 ht.2)

theorem G₁_smooth (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ G₁ t :=
  primitive_smooth_of_inverse G₁_derivative f₁sq_smooth f₁sq_pos t ht

theorem G₂_smooth (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ G₂ t :=
  primitive_smooth_of_inverse G₂_derivative f₂sq_smooth f₂sq_pos t ht

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (f:=fun t : ℝ => 2-4*t) (by fun_prop)

theorem radial_reflect {u : ℝ → ℝ} (hu : ∀ t, regular t → ContDiffAt ℝ ∞ u t) :
    RegularField (fun t _ => u (Real.pi-t)) :=
  RegularField.radial (fun t ht => (hu _ (reflected_regular ht)).comp t
    (f:=fun v => Real.pi-v) (contDiffAt_const.sub contDiffAt_id))

variable {Fm Fp Y₁ Y₂ : Label → ℝ}

theorem A_smooth (hm : SmoothLabel Fm) : SmoothLabel (A Fm) :=
  hm.U_smooth.neg.div_const 2

theorem R_smooth (hp : SmoothLabel Fp) : SmoothLabel (R Fp) :=
  hp.U_smooth.div_const 2

theorem c₀_smooth (h : SmoothLabel Y₁) : SmoothLabel (c₀ Y₁) :=
  h.primitive_smooth.const_mul _

theorem dπ_smooth (h : SmoothLabel Y₂) : SmoothLabel (dπ Y₂) :=
  h.primitive_smooth.const_mul _

open RegularField (radial radial_of_smooth label)

theorem a_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) :
    RegularField (a Fm Fp) := by
  have hl := radial_of_smooth (contDiff_infty_iff_deriv.mp bMinus_smooth).2
  have hr := radial_of_smooth (contDiff_infty_iff_deriv.mp bPlus_smooth).2
  exact ((hl.mul (label hm.U_smooth)).add (hr.mul (label hp.U_smooth))).neg.div_const 2

theorem b_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) :
    RegularField (b Fm Fp) :=
  (((radial_of_smooth bMinus_smooth).mul (label hm.primitive_smooth)).add
    ((radial_of_smooth bPlus_smooth).mul (label hp.primitive_smooth))).div_const 2

theorem c_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) (h : SmoothLabel Y₁) :
    RegularField (c Fm Fp Y₁ Y₂) := by
  have hl := (radial_of_smooth χ_smooth).mul
    (((radial G₁_smooth).neg.mul (label (A_smooth hm).alongI)).add (label (c₀_smooth h)))
  have hr := ((radial_reflect (fun _ _ => χ_smooth.contDiffAt)).mul (radial_reflect G₂_smooth)).mul
    (label (R_smooth hp).alongI)
  exact hl.add hr

theorem d_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) (h : SmoothLabel Y₂) :
    RegularField (d Fm Fp Y₁ Y₂) := by
  have hl := (radial_of_smooth χ_smooth).mul
    ((radial G₂_smooth).neg.mul (label (A_smooth hm).alongJ))
  have hr := (radial_reflect (fun _ _ => χ_smooth.contDiffAt)).mul
    (((radial_reflect G₁_smooth).mul (label (R_smooth hp).alongJ)).add (label (dπ_smooth h)))
  exact hl.add hr

theorem TI_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) (h : SmoothLabel Y₁) :
    RegularField (TI Fm Fp Y₁ Y₂) :=
  ((radial f₁sq_smooth).mul (c_regular (Y₂:=Y₂) hm hp h).radial_deriv).add
    (a_regular hm hp).alongI

theorem TJ_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp) (h : SmoothLabel Y₂) :
    RegularField (TJ Fm Fp Y₁ Y₂) :=
  ((radial f₂sq_smooth).mul (d_regular (Y₁:=Y₁) hm hp h).radial_deriv).add
    (a_regular hm hp).alongJ

theorem LKI_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp)
    (h₁ : SmoothLabel Y₁) (h₂ : SmoothLabel Y₂) : RegularField (LKI Fm Fp Y₁ Y₂) := by
  have hf := radial f₁sq_smooth
  have hc := c_regular (Y₂:=Y₂) hm hp h₁
  have hd := d_regular (Y₁:=Y₁) hm hp h₂
  exact ((b_regular hm hp).alongI.add (hf.mul hc.alongK)).add
    (((RegularField.const 2).mul ((RegularField.const 1).sub hf)).mul hd)

theorem LKJ_regular (hm : SmoothLabel Fm) (hp : SmoothLabel Fp)
    (h₁ : SmoothLabel Y₁) (h₂ : SmoothLabel Y₂) : RegularField (LKJ Fm Fp Y₁ Y₂) := by
  have hf := radial f₂sq_smooth
  have hc := c_regular (Y₂:=Y₂) hm hp h₁
  have hd := d_regular (Y₁:=Y₁) hm hp h₂
  exact ((b_regular hm hp).alongJ.add (hf.mul hd.alongK)).sub
    (((RegularField.const 2).mul ((RegularField.const 1).sub hf)).mul hc)

end Gauge9

namespace First9
open End8 PolarCalculation RegularField
open Radial.Scaled (radialMap radial_den)

theorem fm_smooth : SmoothLabel minus := SmoothLabel.of_extension minus_smooth
theorem fp_smooth : SmoothLabel Fp := (SmoothLabel.of_extension plus_smooth).spin _
theorem hm_smooth : SmoothLabel Hm := SmoothLabel.of_extension Hm_smooth
theorem hp_smooth : SmoothLabel Hp' := (SmoothLabel.of_extension Hp_smooth).spin _
theorem y₁_smooth : SmoothLabel y₁ := RealMoments.y₁_smooth
theorem y₂_smooth : SmoothLabel y₂ := RealMoments.y₂_smooth
theorem y₁_odd : Kernel9.Odd y₁ := RealMoments.y₁_odd
theorem y₂_odd : Kernel9.Odd y₂ := RealMoments.y₂_odd

theorem ti_regular : RegularField ti := Gauge9.TI_regular (Y₂:=y₂) fm_smooth fp_smooth y₁_smooth
theorem tj_regular : RegularField tj := Gauge9.TJ_regular (Y₁:=y₁) fm_smooth fp_smooth y₂_smooth

theorem li_regular : RegularField li :=
  Gauge9.LKI_regular fm_smooth fp_smooth y₁_smooth y₂_smooth
theorem lj_regular : RegularField lj :=
  Gauge9.LKJ_regular fm_smooth fp_smooth y₁_smooth y₂_smooth

theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  (Real.smoothTransition.contDiff.comp (f:=fun t : ℝ => t/δ - 1) (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (f:=fun t : ℝ => (Real.pi-t)/δ - 1) (by fun_prop))

theorem W_smooth (t : ℝ) (ht : regular t) : ContDiffAt ℝ ∞ targetW t := by
  have h : ContDiffAt ℝ ∞ radialMap t := by
    have ha : ContDiffAt ℝ ∞ (fun t : ℝ => t/2) t := contDiffAt_id.div_const _
    exact ha.sin.div (ha.sin.add ha.cos) (radial_den
      (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)).ne'
  have hp : ContDiff ℝ ∞ Radial.profile := by unfold Radial.profile; fun_prop
  exact hp.contDiffAt.comp _ h

theorem ki_regular (δ : ℝ) : RegularField (ki δ) := by
  have hc := radial_of_smooth (cutoff_smooth δ)
  have hl := ((radial_of_smooth bPlus_smooth).mul (label hp_smooth)).neg
  have hw := ((RegularField.const 2).mul (radial W_smooth)).mul (label y₁_smooth)
  exact (((RegularField.const 1).sub hc).mul hl).add (hc.mul (li_regular.add hw))

theorem kj_regular (δ : ℝ) : RegularField (kj δ) := by
  have hc := radial_of_smooth (cutoff_smooth δ)
  have hl := (radial_of_smooth bMinus_smooth).mul (label hm_smooth)
  have hw := ((RegularField.const (-2)).mul (Gauge9.radial_reflect W_smooth)).mul (label y₂_smooth)
  exact (((RegularField.const 1).sub hc).mul hl).add (hc.mul (lj_regular.add hw))

theorem ii_regular : RegularField ii :=
  ((radial_of_smooth bPlus_smooth).mul (label fp_smooth)).neg

theorem jj_regular : RegularField jj :=
  ((radial_of_smooth bMinus_smooth).mul (label fm_smooth)).neg

theorem coeffs_regular (δ : ℝ) : (coeffs δ).Regular :=
  ofMixed_regular fm_smooth fp_smooth ti_regular tj_regular
    (ki_regular δ) (kj_regular δ) ii_regular jj_regular

theorem regular_chart (δ : ℝ) (c : Atlas.Chart) {p : Atlas.X} (hw : Atlas.w p ≠ 0)
    (i j : Atlas.I4) : ContDiffAt ℝ ∞ (fun y => (coeffs δ).tensor c y i j) p :=
  (coeffs_regular δ).regular c hw i j

end First9
end Twisted
end

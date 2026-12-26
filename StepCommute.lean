import StepMatched

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000

/-!
# The spin commutator and the leading gauge coefficients

The generators are evaluated in the ambient quaternion space. Symmetry of
the second derivative cancels the terms containing two derivatives of
the field. The two derivatives of the generators leave the Lie bracket.
-/

namespace Twisted.Gauge9
open Kernel9

theorem spinJ_zero' (q : Label) : spinJ 0 q = q := by
  apply Subtype.ext
  simp [spinJ,rotateJ]

theorem vel_I (q : Label) :
    HasDerivAt (fun t => (End8.spinI t q).val) (End8.generatorI q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (End8.generatorI q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

theorem vel_J (q : Label) :
    HasDerivAt (fun t => (spinJ t q).val) (generatorJ q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (generatorJ q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

theorem vel_K (q : Label) :
    HasDerivAt (fun t => (Hopf.spin t q).val) (Hopf.generator q.val) 0 := by
  simpa only [Hopf.spin_zero] using Hopf.spin_hasDerivAt q 0

private theorem gen_KI (q : Label) :
    HasDerivAt (fun t => Hopf.generator (End8.spinI t q).val) (-generatorJ q.val) 0 := by
  have h := hasDerivAt_pi.mp (vel_I q)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using (h 3).neg
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using h 2
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using (h 1).neg
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using h 0

private theorem gen_IK (q : Label) :
    HasDerivAt (fun t => End8.generatorI (Hopf.spin t q).val) (generatorJ q.val) 0 := by
  have h := hasDerivAt_pi.mp (vel_K q)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact h 3
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using (h 2).neg

private theorem eval_along {F : Label → ℝ} {f : Atlas.X → ℝ}
    (hf : ContDiff ℝ ∞ f) (he : ∀ q : Label, f q.val = F q)
    {φ : SpinFlow} {D : Atlas.X → Atlas.X} (h₀ : ∀ q, φ 0 q = q)
    (hd : ∀ q, HasDerivAt (fun t => (φ t q).val) (D q.val) 0) :
    along φ F = fun q => fderiv ℝ f q.val (D q.val) := by
  funext q
  have h := (hf.differentiable (by simp) (φ 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (hd q)
  simpa only [along,Function.comp_def,he,h₀] using h.deriv

/-- The sign is determined by right multiplication by i, j, k. -/
theorem IK_commutator {F : Label → ℝ} (hF : SmoothLabel F) (q : Label) :
    I (K F) q - K (I F) q + 2 * J F q = 0 := by
  obtain ⟨f,hf,he⟩ := hF
  have h := contDiff_infty.mpr hf
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hs := ((hf 2).contDiffAt (x := q.val)).isSymmSndFDerivAt (by norm_num)
  have hi := (hd (End8.spinI 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (vel_I q)
  have hk := (hd (Hopf.spin 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (vel_K q)
  have hIK := (hi.clm_apply (gen_KI q)).deriv
  have hKI := (hk.clm_apply (gen_IK q)).deriv
  simp only [Function.comp_def,End8.spinI_zero,Hopf.spin_zero,map_neg] at hIK hKI
  rw [show K F = _ from eval_along h he Hopf.spin_zero vel_K,
    show I F = _ from eval_along h he End8.spinI_zero vel_I,
    show J F = _ from eval_along h he spinJ_zero' vel_J]
  unfold I K along
  rw [hIK,hKI,hs.eq]
  poly_close

theorem smooth_along {F : Label → ℝ} (hF : SmoothLabel F)
    {φ : SpinFlow} {D : Atlas.X → Atlas.X} (h₀ : ∀ q, φ 0 q = q)
    (hd : ∀ q, HasDerivAt (fun t => (φ t q).val) (D q.val) 0)
    (hs : ContDiff ℝ ∞ D) : SmoothLabel (along φ F) := by
  obtain ⟨f,hf,he⟩ := hF
  have h := contDiff_infty.mpr hf
  rw [eval_along h he h₀ hd]
  exact ⟨_,contDiff_infty.mp ((h.fderiv_right (m := ∞) (by simp)).clm_apply hs),fun _ => rfl⟩

theorem smooth_K {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (K F) :=
  smooth_along hF Hopf.spin_zero vel_K (contDiff_infty.mpr Hopf.generator_smooth)

theorem smooth_I {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (I F) := by
  apply smooth_along hF End8.spinI_zero vel_I
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [End8.generatorI] <;> fun_prop

theorem smooth_J {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (J F) := by
  apply smooth_along hF spinJ_zero' vel_J
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [generatorJ] <;> fun_prop

private theorem alongK_hasDeriv {F : Label → ℝ} (hF : SmoothLabel F) (q : Label) :
    HasDerivAt (fun t => F (Hopf.spin t q)) (K F q) 0 := by
  obtain ⟨f,hf,he⟩ := hF
  have h := contDiff_infty.mpr hf
  have hd := (h.differentiable (by simp) (Hopf.spin 0 q).val).hasFDerivAt.comp_hasDerivAt
    0 (vel_K q)
  rw [show K F = _ from eval_along h he Hopf.spin_zero vel_K]
  simpa only [Function.comp_def,he,Hopf.spin_zero] using hd

private theorem K_sub' {F G : Label → ℝ} (hF : SmoothLabel F) (hG : SmoothLabel G) :
    K (F - G) = K F - K G := by
  funext q
  exact ((alongK_hasDeriv hF q).fun_sub (alongK_hasDeriv hG q)).deriv

theorem KKI_commutator {F : Label → ℝ} (hF : SmoothLabel F) (q : Label) :
    K (K (I F)) q - I (K (K F)) q = 2 * (K (J F) q + J (K F) q) := by
  have he : K (I F) = fun p => I (K F) p + 2 * J F p := by
    funext p
    linarith only [IK_commutator hF p]
  have h₁ : K (K (I F)) q = K (I (K F)) q + 2 * K (J F) q := by
    rw [he]
    exact ((alongK_hasDeriv (smooth_I (smooth_K hF)) q).fun_add
      ((alongK_hasDeriv (smooth_J hF) q).const_mul 2)).deriv
  linarith only [h₁,IK_commutator (smooth_K hF) q]

private def Q (f : Label → ℝ) (q : Label) := f (End8.spinI (Real.pi/2) q)

private theorem smooth_Q {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (Q F) := by
  obtain ⟨f,hf,he⟩ := hF
  have h : ContDiff ℝ ∞ (End8.rotateI (Real.pi/2)) := by
    have heq : End8.rotateI (Real.pi/2) = End8.generatorI := by
      funext x
      simp [End8.rotateI]
    rw [heq]
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [End8.generatorI] <;> fun_prop
  exact ⟨f ∘ End8.rotateI (Real.pi/2),contDiff_infty.mp ((contDiff_infty.mpr hf).comp h),
    fun q => he (End8.spinI (Real.pi/2) q)⟩

private theorem reverse_K (t : ℝ) (q : Label) :
    End8.spinI (Real.pi/2) (Hopf.spin t q) = Hopf.spin (-t) (End8.spinI (Real.pi/2) q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [End8.spinI,End8.rotateI,Hopf.spin,Hopf.rotate] <;> poly_close

theorem K_Qi (F : Label → ℝ) : K (fun p => F (End8.spinI (Real.pi/2) p)) =
    fun p => - K F (End8.spinI (Real.pi/2) p) := by
  funext q
  unfold K along
  simp_rw [reverse_K]
  simpa only [neg_zero] using deriv_comp_neg
    (fun t => F (Hopf.spin t (End8.spinI (Real.pi/2) q))) 0

private theorem KK_Q (F : Label → ℝ) : K (K (Q F)) = Q (K (K F)) := by
  change K (K (fun p => F (End8.spinI (Real.pi/2) p))) = _
  rw [K_Qi]
  funext q
  change deriv (fun t => - K F (End8.spinI (Real.pi/2) (Hopf.spin t q))) 0 = _
  rw [deriv.fun_neg]
  change - K (fun p => K F (End8.spinI (Real.pi/2) p)) q = _
  rw [K_Qi,neg_neg]
  rfl

private theorem along_half (φ : SpinFlow) (F : Label → ℝ) :
    along φ (fun q => - F q / 2) = fun q => - along φ F q / 2 := by
  funext q
  simp only [along,deriv_div_const,deriv.fun_neg]

private theorem KJ_A (F : Label → ℝ) :
    K (J (A F)) = fun q => - K (J (U F)) q / 2 := by
  unfold K J A
  rw [along_half,along_half]

private theorem JK_A (F : Label → ℝ) :
    J (K (A F)) = fun q => - J (K (U F)) q / 2 := by
  unfold K J A
  rw [along_half,along_half]

private theorem smooth_A {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (A F) := by
  obtain ⟨f,hf,he⟩ := hF.U_smooth
  exact ⟨fun x => -f x / 2,fun n => (hf n).neg.div_const 2, fun q => by simp only [A,he]⟩

/-- The leading mixed term is determined by the tensor entry prescribed
by the normal weight decomposition and the two ordered derivatives of A. -/
theorem Y_commutator {F H : Label → ℝ} (hs : SmoothLabel F) (ho : Kernel9.Odd F)
    (hh : ∀ q, H q = (F (End8.spinI (Real.pi/2) q) - I F q) / 4) (q : Label) :
    2 * Spectral8.realY F q = H q + K (J (A F)) q + J (K (A F)) q := by
  have hu := hs.U_smooth
  have hkk : K (K (U F)) = F := along_twice_U hs.continuous ho
  have hc := KKI_commutator hu q
  rw [hkk] at hc
  have hy : 8 * Spectral8.realY F q = Q F q - K (K (I (U F))) q := by
    change 8 * (K (K (Q (U F) - I (U F))) q / 8) = _
    rw [K_sub' (smooth_Q hu) (smooth_I hu),
      K_sub' (smooth_K (smooth_Q hu)) (smooth_K (smooth_I hu)),KK_Q,hkk,Pi.sub_apply]
    poly_close
  have hh' : H q = (Q F q - I F q) / 4 := hh q
  rw [KJ_A,JK_A]
  linarith only [hc,hy,hh']

private theorem smooth_minus : SmoothLabel End8.minus := by
  obtain ⟨f,hf,he⟩ := End8.minus_smooth
  exact ⟨f,contDiff_infty.mp hf,he⟩

private theorem smooth_plus : SmoothLabel End8.plus := by
  obtain ⟨f,hf,he⟩ := End8.plus_smooth
  exact ⟨f,contDiff_infty.mp hf,he⟩

theorem IK_minus (q : Label) :
    I (K (A End8.minus)) q - K (I (A End8.minus)) q + 2 * J (A End8.minus) q = 0 :=
  IK_commutator (smooth_A smooth_minus) q

theorem IK_plus (q : Label) :
    I (K (A End8.plus)) q - K (I (A End8.plus)) q + 2 * J (A End8.plus) q = 0 :=
  IK_commutator (smooth_A smooth_plus) q

theorem Y_minus (q : Label) :
    2 * Spectral8.realY End8.minus q =
      End8.Hm q + K (J (A End8.minus)) q + J (K (A End8.minus)) q :=
  Y_commutator smooth_minus (odd_iff_antipodal.mpr End8.minus_odd) End8.Hm_eq q

theorem Y_plus (q : Label) :
    2 * Spectral8.realY End8.plus q =
      End8.Hp q + K (J (A End8.plus)) q + J (K (A End8.plus)) q :=
  Y_commutator smooth_plus (odd_iff_antipodal.mpr End8.plus_odd) End8.Hp_eq q

end Twisted.Gauge9

/-!
# Smoothness of the prescribed fields on the open cylinder

The end amplitudes and their transverse derivatives have smooth extensions
to quaternion space. The two gauge primitives are differentiated only at
regular times. This is sufficient for chartwise smoothness off the cores.
-/
namespace Twisted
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
  refine hf.angular (D:=End8.generatorI) End8.spinI_zero Gauge9.vel_I ?_
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [End8.generatorI] <;> fun_prop

theorem alongJ (hf : RegularField f) : RegularField (fun t => J (f t)) := by
  refine hf.angular (φ:=spinJ) (D:=generatorJ) Gauge9.spinJ_zero' Gauge9.vel_J ?_
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [generatorJ] <;> fun_prop

theorem alongK (hf : RegularField f) : RegularField (fun t => K (f t)) :=
  hf.angular (D:=Hopf.generator) Hopf.spin_zero Gauge9.vel_K (contDiff_infty.mpr Hopf.generator_smooth)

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

end First9
end Twisted

/-! # Joint interior smoothness of the spin density
Both derivatives in each tilt block are taken on the open cylinder.
The determinant inequalities ensure the inverse block costs are smooth.
-/
namespace Twisted.PolarCalculation
open Kernel9 Filter Topology

def SmoothSpin (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, regular p.2 → ContDiffAt ℝ ∞ (Function.uncurry u) p

def SmoothTime (f : ℝ → ℝ) : Prop :=
  ∀ t, regular t → ContDiffAt ℝ ∞ f t

theorem SmoothTime.derivative {f : ℝ → ℝ} (h : SmoothTime f) : SmoothTime (deriv f) := by
  have hc : ContDiffOn ℝ ∞ f (Set.Ioo 0 Real.pi) := fun t ht => (h t ht).contDiffWithinAt
  exact fun _ ht => (hc.deriv_of_isOpen isOpen_Ioo (m:=∞) (by simp)).contDiffAt
    (Ioo_mem_nhds ht.1 ht.2)

theorem f₁_smooth : SmoothTime f₁ :=
  fun t ht => (Gauge9.f₁sq_smooth t ht).sqrt (Gauge9.f₁sq_pos ht).ne'

theorem f₂_smooth : SmoothTime f₂ :=
  fun t ht => (Gauge9.f₂sq_smooth t ht).sqrt (Gauge9.f₂sq_pos ht).ne'

theorem d₁_smooth : SmoothTime d₁ :=
  fun t ht => (f₁_smooth t ht).div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem d₂_smooth : SmoothTime d₂ :=
  fun t ht => (f₂_smooth t ht).div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem d₃_smooth : SmoothTime d₃ :=
  fun t ht => contDiffAt_const.div ((f₁_smooth t ht).mul (f₂_smooth t ht))
    (mul_ne_zero (f₁_pos ht).ne' (f₂_pos ht).ne')

theorem lam₁_smooth : SmoothTime lam₁ :=
  fun t ht => ((d₂_smooth t ht).add (d₃_smooth t ht)).sub (d₁_smooth t ht)

theorem lam₂_smooth : SmoothTime lam₂ :=
  fun t ht => ((d₃_smooth t ht).add (d₁_smooth t ht)).sub (d₂_smooth t ht)

theorem lam₃_smooth : SmoothTime lam₃ :=
  fun t ht => ((d₁_smooth t ht).add (d₂_smooth t ht)).sub (d₃_smooth t ht)

theorem rate₁_smooth : SmoothTime rate₁ :=
  fun t ht => (f₁_smooth.derivative t ht).div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem rate₂_smooth : SmoothTime rate₂ :=
  fun t ht => (f₂_smooth.derivative t ht).div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem rad₁_smooth : SmoothTime rad₁ :=
  fun t ht => (f₁_smooth.derivative.derivative t ht).neg.div (f₁_smooth t ht) (f₁_pos ht).ne'

theorem rad₂_smooth : SmoothTime rad₂ :=
  fun t ht => (f₂_smooth.derivative.derivative t ht).neg.div (f₂_smooth t ht) (f₂_pos ht).ne'

theorem ang₁_smooth : SmoothTime ang₁ :=
  fun t ht => ((contDiffAt_const.mul (d₁_smooth t ht)).mul (lam₁_smooth t ht)).sub
    ((lam₂_smooth t ht).mul (lam₃_smooth t ht))

theorem ang₂_smooth : SmoothTime ang₂ :=
  fun t ht => ((contDiffAt_const.mul (d₂_smooth t ht)).mul (lam₂_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (lam₁_smooth t ht))

theorem curv₁_smooth : SmoothTime curv₁ :=
  fun t ht => ((contDiffAt_const.mul (d₁_smooth t ht)).mul (rate₁_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (rate₂_smooth t ht))

theorem curv₂_smooth : SmoothTime curv₂ :=
  fun t ht => ((contDiffAt_const.mul (d₂_smooth t ht)).mul (rate₂_smooth t ht)).sub
    ((lam₃_smooth t ht).mul (rate₁_smooth t ht))

theorem curv₃_smooth : SmoothTime curv₃ :=
  fun t ht => ((lam₂_smooth t ht).neg.mul (rate₁_smooth t ht)).sub
    ((lam₁_smooth t ht).mul (rate₂_smooth t ht))

theorem off₁_smooth : SmoothTime off₁ :=
  fun t ht => (curv₃_smooth t ht).sub (curv₁_smooth t ht)

theorem off₂_smooth : SmoothTime off₂ :=
  fun t ht => (curv₃_smooth t ht).sub (curv₂_smooth t ht)

namespace SmoothSpin
variable {u v : ℝ → ℝ → ℝ}

theorem field {F : FieldOnCylinder} (hf : RegularField F) (q : Label) :
    SmoothSpin (fun s t => F t (Hopf.spin s q)) := by
  obtain ⟨G,hG,eG⟩ := hf
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2,Hopf.rotate p.1 q.val)) :=
    contDiff_snd.prodMk ((contDiff_infty.mpr Hopf.rotate_smooth).comp
      (f:=fun p : ℝ × ℝ => (p.1,q.val)) (contDiff_fst.prodMk contDiff_const))
  intro p hp
  apply ((hG (p.2,Hopf.rotate p.1 q.val) hp).comp p hs.contDiffAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact (eG x.2 (Hopf.spin x.1 q) hx).symm

theorem dt (hu : SmoothSpin u) : SmoothSpin (fun s t => deriv (u s) t) := by
  intro p hp
  have hf := (hu p hp).fderiv_right (m:=∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c:=((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact ((hu x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) |>.deriv

theorem ds (hu : SmoothSpin u) : SmoothSpin (fun s t => deriv (fun z => u z t) s) := by
  intro p hp
  have hf := (hu p hp).fderiv_right (m:=∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c:=((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds hp.1 hp.2)] with x hx
  exact ((hu x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (l:=Function.uncurry u) x.1 ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) |>.deriv

theorem time {f : ℝ → ℝ} (hf : SmoothTime f) : SmoothSpin (fun _ t => f t) :=
  fun p hp => (hf p.2 hp).comp p contDiffAt_snd

theorem const (a : ℝ) : SmoothSpin (fun _ _ => a) := fun _ _ => contDiffAt_const
theorem add (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t + v s t) :=
  fun p hp => (hu p hp).add (hv p hp)
theorem sub (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t - v s t) :=
  fun p hp => (hu p hp).sub (hv p hp)
theorem mul (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (fun s t => u s t * v s t) :=
  fun p hp => (hu p hp).mul (hv p hp)
theorem neg (hu : SmoothSpin u) : SmoothSpin (fun s t => -u s t) :=
  fun p hp => (hu p hp).neg
theorem sq (hu : SmoothSpin u) : SmoothSpin (fun s t => (u s t)^2) :=
  fun p hp => (hu p hp).pow 2
theorem div (hu : SmoothSpin u) (hv : SmoothSpin v)
    (hne : ∀ s t, regular t → v s t ≠ 0) : SmoothSpin (fun s t => u s t / v s t) :=
  fun p hp => (hu p hp).div (hv p hp) (hne p.1 p.2 hp)

theorem B {f : ℝ → ℝ} (hu : SmoothSpin u) (hf : SmoothTime f)
    (hp : ∀ {t}, regular t → 0 < f t) : SmoothSpin (spinB f u) :=
  hu.dt.div ((const 2).mul (time hf)) (fun _ _ h => mul_ne_zero two_ne_zero (hp h).ne')

theorem C₁ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinC₁ u v) :=
  (hu.ds.sub ((const 2).mul hv)).div (time f₁_smooth) (fun _ _ h => (f₁_pos h).ne')

theorem C₂ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinC₂ u v) :=
  (hv.ds.add ((const 2).mul hu)).div (time f₂_smooth) (fun _ _ h => (f₂_pos h).ne')

theorem G₁ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinG₁ u v) :=
  (hu.C₁ hv).dt.sub ((hu.B f₁_smooth f₁_pos).ds.sub
    ((time lam₃_smooth).mul (hv.B f₂_smooth f₂_pos)))

theorem G₂ (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinG₂ u v) :=
  (hu.C₂ hv).dt.sub ((hv.B f₂_smooth f₂_pos).ds.add
    ((time lam₃_smooth).mul (hu.B f₁_smooth f₁_pos)))

theorem inverse_block {R c A : ℝ → ℝ} (hR : SmoothTime R) (hc : SmoothTime c)
    (hA : SmoothTime A) (hd : ∀ {t}, regular t → 0 < R t * A t - c t ^ 2)
    (hu : SmoothSpin u) (hv : SmoothSpin v) :
    SmoothSpin (fun s t => cost (R t) (c t) (A t) (u s t) (v s t)) := by
  have hr := time hR
  have ha := time hA
  have h := time hc
  have h₁ := ha.mul hu.sq
  have h₂ := (((const 2).mul h).mul hu).mul hv
  have h₃ := hr.mul hv.sq
  exact ((h₁.sub h₂).add h₃).div ((hr.mul ha).sub h.sq) (fun _ _ ht => (hd ht).ne')

theorem Q (hu : SmoothSpin u) (hv : SmoothSpin v) : SmoothSpin (spinQ u v) := by
  have hb := hu.B f₁_smooth f₁_pos
  have hc := hv.B f₂_smooth f₂_pos
  exact (((hb.sq.add hc.sq).sub
    (inverse_block rad₁_smooth off₁_smooth ang₁_smooth det₁_pos hb.dt (hu.G₂ hv))).sub
    (inverse_block rad₂_smooth off₂_smooth ang₂_smooth det₂_pos hc.dt (hu.G₁ hv).neg))

theorem continuous_open (hu : SmoothSpin u) :
    Continuous (fun p : First9.OpenTime × ℝ => u p.2 p.1.val) := by
  have h : Continuous (fun p : First9.OpenTime × ℝ => (p.2,p.1.val)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hu (p.2,p.1.val) p.1.property).continuousAt.comp (f:=fun p : First9.OpenTime × ℝ => (p.2,p.1.val)) h.continuousAt

end SmoothSpin
end Twisted.PolarCalculation

namespace Twisted.First9
open PolarCalculation Kernel9

theorem u_smooth (δ : ℝ) (q : Label) : SmoothSpin (u δ q) :=
  SmoothSpin.field ((ki_regular δ).sub li_regular) q

theorem v_smooth (δ : ℝ) (q : Label) : SmoothSpin (v δ q) :=
  SmoothSpin.field ((kj_regular δ).sub lj_regular) q

theorem matched_smooth (δ : ℝ) (q : Label) : SmoothSpin (matchedDensity δ q) :=
  (u_smooth δ q).Q (v_smooth δ q)

theorem density_smooth (q : Label) : SmoothSpin (RealMoments.density q) := by
  have h₁ := ((RegularField.const 2).mul (RegularField.radial W_smooth)).mul
    (RegularField.label y₁_smooth)
  have h₂ := ((RegularField.const (-2)).mul (Gauge9.radial_reflect W_smooth)).mul
    (RegularField.label y₂_smooth)
  exact (SmoothSpin.field h₁ q).Q (SmoothSpin.field h₂ q)

theorem interior (δ : ℝ) (q : Label) : Interior δ q := by
  have h := ((matched_smooth δ q).sub (density_smooth q)).continuous_open
  apply h.congr
  intro p
  rw [loss, if_pos (show 0 < p.1.val ∧ p.1.val < Real.pi from p.1.property)]

theorem width_of_bound {C ε : ℝ} (he : 0 < ε) (hC : 0 < C)
    (hb : ∀ d, 0 < d → d < ε → ∀ p, special p →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss d p t s| ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i :=
  choose_width he hC (fun d _ _ q _ => interior d q) hb

/-!
# A single matching width for the two ends

The reflected spin coordinate is negative, so the compact angular set
must contain the full interval from −2π to 2π. Away from the collars the
loss is zero. At either end, subtracting the ideal density costs at most
the supremum of its continuous radial extension.
-/

open PolarCalculation Radial.Scaled

def Small (U V : ℝ → Label → ℝ → ℝ → ℝ) : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ q : Label,
    ∀ s ∈ Rescale9.angles, ∀ t : ℝ, 0 < t → t ≤ 3*δ →
      |spinQ (U δ q) (V δ q) s t| ≤ C

theorem radial_bound : ∃ C : ℝ, 0 < C ∧ ∀ t, regular t → |radialH t| ≤ C := by
  have hc := density_cont.comp radial_cont (Set.mapsTo_image radialMap _)
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hc.mul speed_cont)
  refine ⟨|M|+1,by positivity,?_⟩
  intro t ht
  have hb := hM t (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  rw [Real.norm_eq_abs] at hb
  rw [radialH,orbit_identity _ (radial_interior ht)]
  exact hb.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

theorem ideal_bound : ∃ C : ℝ, 0 < C ∧ ∀ p, special p → ∀ s t, regular t →
    |RealMoments.density p s t| ≤ C := by
  obtain ⟨C,hC,h⟩ := radial_bound
  refine ⟨C,hC,?_⟩
  intro p hp s t ht
  obtain ⟨o,φ,x,he⟩ := Level8.euler_of_special hp
  rw [RealMoments.density_model he,ModelMoments.density_formula o φ x s ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Real.sin (s+Level8.θ o φ x))),
    abs_of_nonneg (sq_nonneg (Real.cos (s+Level8.θ o φ x)))]
  have ha := mul_le_mul_of_nonneg_right (h t ht) (sq_nonneg (Real.sin (s+Level8.θ o φ x)))
  have hb := mul_le_mul_of_nonneg_right (h (Real.pi-t) (reflected_regular ht))
    (sq_nonneg (Real.cos (s+Level8.θ o φ x)))
  apply (add_le_add ha hb).trans
  rw [← mul_add,Real.sin_sq_add_cos_sq,mul_one]

theorem joint_loss (hl : Small u v)
    (hr : Small (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q))) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ q, special q →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi),
        |loss δ q t s| ≤ C := by
  obtain ⟨L,ε,hL,hε,hleft⟩ := hl
  obtain ⟨R,η,hR,hη,hright⟩ := hr
  obtain ⟨M,hM,hideal⟩ := ideal_bound
  refine ⟨max L R + M,min ε η,by positivity,lt_min hε hη,?_⟩
  intro δ hδ hsmall q hq t _ s hs
  have hs' : s ∈ Rescale9.angles :=
    ⟨le_trans (neg_nonpos.mpr (by positivity)) hs.1,hs.2⟩
  have hn : -s ∈ Rescale9.angles :=
    ⟨neg_le_neg hs.2,le_trans (neg_nonpos.mpr hs.1) (by positivity)⟩
  obtain ⟨hε',hη'⟩ := lt_min_iff.mp hsmall
  unfold loss
  split_ifs with ht
  · by_cases hm : 2*δ < t ∧ 2*δ < Real.pi-t
    · rw [middle hδ hm.1 hm.2,sub_self,abs_zero]
      positivity
    have hb : |matchedDensity δ q s t| ≤ max L R := by
      unfold matchedDensity
      by_cases ht' : t ≤ 3*δ
      · exact (hleft δ hδ hε' q s hs' t ht.1 ht').trans (le_max_left L R)
      have ht'' : Real.pi-t ≤ 3*δ := by
        by_contra! hc
        exact hm ⟨by linarith,by linarith⟩
      have hh : regular (Real.pi-t) := reflected_regular ht
      have h := hright δ hδ hη' q (-s) hn (Real.pi-t) hh.1 ht''
      rw [spinQ_mirror _ _ _ hh,neg_neg,sub_sub_cancel] at h
      exact h.trans (le_max_right L R)
    exact (abs_sub _ _).trans (add_le_add hb (hideal q hq s t ht))
  · rw [abs_zero]
    positivity

theorem joint (hl : Small u v)
    (hr : Small (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q))) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i := by
  obtain ⟨C,ε,hC,hε,h⟩ := joint_loss hl hr
  exact width_of_bound hε hC h

end Twisted.First9

/-!
# Endpoint factors for the gauge and curvature profiles

Remainders have smooth two-sided germs at zero. The identities are only
needed on the regular side, where the polar gauge does not meet its pole.
-/

namespace Twisted.Factor9
open Gauge9 PolarCalculation Filter Topology

theorem near_regular : ∀ᶠ t in 𝓝[>] (0 : ℝ), regular t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)] with t h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem divided {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

private theorem expansion (f : ℝ → ℝ) (t : ℝ) : f t = f 0 + t * dslope f 0 t := by
  have h := sub_smul_dslope f 0 t
  rw [sub_zero,smul_eq_mul] at h
  linarith

private theorem ρ_analytic : AnalyticAt ℝ Hopf.ρ 0 := by
  have hh : AnalyticAt ℝ (fun t : ℝ => t/2) 0 :=
    analyticAt_id.div analyticAt_const (by norm_num)
  unfold Hopf.ρ
  simp only [Real.tan_eq_sin_div_cos]
  exact (Real.analyticAt_sin.comp hh).div (Real.analyticAt_cos.comp hh) (by simp)

@[simp] private theorem ρ_zero : Hopf.ρ 0 = 0 := by simp [Hopf.ρ]

private def S := dslope Hopf.ρ 0
private def D := dslope S 0
private def H := dslope D 0

private theorem S_analytic : AnalyticAt ℝ S 0 := divided ρ_analytic
private theorem H_analytic : AnalyticAt ℝ H 0 := divided (divided S_analytic)
private theorem z_analytic : AnalyticAt ℝ z 0 := ρ_analytic.pow 2

@[simp] private theorem S_zero : S 0 = 1/2 := by
  have h := (Real.hasDerivAt_tan (by simp : Real.cos ((0:ℝ)/2) ≠ 0)).comp
    0 ((hasDerivAt_id' (0:ℝ)).div_const 2)
  rw [S,dslope_same]
  simpa [Hopf.ρ,Function.comp_def] using h.deriv

private theorem S_even (t : ℝ) : S (-t) = S t := by
  by_cases ht : t = 0
  · simp [ht]
  unfold S
  rw [dslope_of_ne _ (neg_ne_zero.mpr ht),dslope_of_ne _ ht,
    slope_def_field,slope_def_field]
  simp [Hopf.ρ,neg_div,div_neg]

private theorem D_zero : D 0 = 0 := by
  have hd := S_analytic.differentiableAt.hasDerivAt
  have hd' : HasDerivAt S (deriv S 0) (-(0:ℝ)) := by simpa using hd
  have hz := hd'.comp (0:ℝ) (h:=fun u => -u) (hasDerivAt_id' (0:ℝ)).neg
  have he : S ∘ (fun u : ℝ => -u) = S := funext S_even
  rw [he] at hz
  rw [D,dslope_same]
  linarith [hd.unique hz]

private theorem ρ_expansion (t : ℝ) : Hopf.ρ t = t * S t := by
  simpa [S] using expansion Hopf.ρ t

private theorem S_expansion (t : ℝ) : S t = 1/2 + t^2 * H t := by
  calc
    S t = S 0 + t * D t := expansion S t
    _ = 1/2 + t^2 * H t := by rw [S_zero,expansion D t,D_zero]; unfold H; ring

private theorem z_sq (t : ℝ) : (z t)^2 = t^4 * (S t)^4 := by rw [z,ρ_expansion]; ring

theorem f₁sq_factor : ∃ L : ℝ → ℝ, ContDiffAt ℝ ∞ L 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁sq t = t^2 + t^4 * L t := by
  refine ⟨fun t => 4*H t*(S t+1/2) + S t^4*((-4*z t-15)/(z t^2+4*z t+1)),?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hh : ContDiffAt ℝ ∞ H 0 := H_analytic.contDiffAt
    have hz : ContDiffAt ℝ ∞ z 0 := z_analytic.contDiffAt
    fun_prop (disch := norm_num [z])
  filter_upwards [near_regular] with t ht
  have hz := z_pos ht
  have he : f₁sq t = 4*z t + (z t)^2*((-4*z t-15)/(z t^2+4*z t+1)) := by
    rw [f₁sq_eq ht]; field_simp; poly_close
  have hfour : 4*z t = t^2 + t^4 * (4*H t*(S t+1/2)) := by
    rw [z,ρ_expansion,S_expansion]
    poly_close
  rw [he,hfour,z_sq]
  -- Rewriting 4*z also changes occurrences in the denominator.
  poly_close

theorem f₂sq_factor : ∃ M : ℝ → ℝ, ContDiffAt ℝ ∞ M 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂sq t = 1 + t^4 * M t := by
  refine ⟨fun t => -S t ^ 4 / (z t^2+4*z t+1),?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hz : ContDiffAt ℝ ∞ z 0 := z_analytic.contDiffAt
    fun_prop (disch := norm_num [z])
  filter_upwards [near_regular] with t ht
  have hz := z_pos ht
  rw [f₂sq_eq ht]
  field_simp
  rw [←z_sq]
  poly_close

private theorem smooth_extension {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ f =ᶠ[𝓝 0] F := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let b : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun t => b t * f t, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro t
    by_cases ht : dist t 0 < r
    · have ha : AnalyticAt ℝ f t := he (Metric.mem_ball.mpr ht)
      exact b.contDiff.contDiffAt.mul ha.contDiffAt
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have hn : ∀ᶠ x in 𝓝 t, r/2 < dist x 0 :=
        (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds (by
          change r/2 < dist t 0
          linarith))
      filter_upwards [hn] with x hx
      rw [b.zero_of_le_dist hx.le,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with t ht
    rw [ht]
    simp

/-- An integral of a function vanishing to order n vanishes to order n+1.
A constant term is retained for the noncollapsing length. -/
theorem primitive_factor {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (n : ℕ) (c : ℝ) :
    ∃ K : ℝ → ℝ, ContDiffAt ℝ ∞ K 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ y in (0:ℝ)..t, c+y^n*g y) = c*t + t^(n+1)*K t := by
  obtain ⟨F,hF,hgF⟩ := smooth_extension hg
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hgF
  let K := fun x : ℝ => ∫ u in (0:ℝ)..1, u^n * F (x*u)
  refine ⟨K,?_,?_⟩
  · apply ContDiff.contDiffAt
    apply contDiff_infty.mpr
    intro m
    apply smooth_label_integral 0 1 m (F := fun p : ℝ × ℝ => p.1^n*F (p.2*p.1))
    intro k
    exact (contDiff_fst.pow n).mul ((contDiff_infty.mp hF k).comp
      (contDiff_snd.mul contDiff_fst))
  filter_upwards [near_regular,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht ht'
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun y : ℝ => c + y^n*g y) t
  rw [mul_zero,mul_one,smul_eq_mul] at hs
  rw [← hs]
  have hcongr : (∫ u in (0:ℝ)..1, c + (t*u)^n*g (t*u)) =
      ∫ u in (0:ℝ)..1, c + t^n * (u^n * F (t*u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hr' : dist (t*u) 0 < r := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht.1.le hu.1)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le hu.2) ht'
    have heq : g (t*u) = F (t*u) := he (Metric.mem_ball.mpr hr')
    dsimp only
    rw [heq,mul_pow,mul_assoc]
  have hc : Continuous (fun u : ℝ => t^n * (u^n * F (t*u))) :=
    continuous_const.mul ((continuous_id.pow n).mul
      (hF.continuous.comp (continuous_const.mul continuous_id)))
  rw [hcongr,intervalIntegral.integral_add (intervalIntegrable_const)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul]
  unfold K
  poly_close

private theorem g₁_analytic : AnalyticAt ℝ g₁ 0 := by
  unfold g₁
  exact analyticAt_const.sub (analyticAt_const.div
    (analyticAt_const.mul (z_analytic.add analyticAt_const)) (by norm_num [z]))

theorem G₁_factor : ∃ N : ℝ → ℝ, ContDiffAt ℝ ∞ N 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), G₁ t = -1/t + t*N t := by
  obtain ⟨K,hK,he⟩ := primitive_factor g₁_analytic 0 0
  refine ⟨fun t => H t / S t + K t, (H_analytic.contDiffAt.div
    S_analytic.contDiffAt (by norm_num)).add hK, ?_⟩
  filter_upwards [near_regular,he] with t ht he'
  simp only [pow_zero,one_mul,zero_add,zero_mul,pow_one] at he'
  have hs : S t ≠ 0 := by
    intro hz
    have hp := Hopf.ρ_pos ht
    rw [ρ_expansion,hz,mul_zero] at hp
    exact lt_irrefl _ hp
  rw [G₁,he',ρ_expansion]
  have hp := ht.1
  field_simp
  rw [S_expansion]
  poly_close

theorem G₂_factor : ∃ O : ℝ → ℝ, ContDiffAt ℝ ∞ O 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), G₂ t = t + t^3*O t := by
  let g := fun u : ℝ => u^2 * S u^4 / (4*z u + 1)
  have ha : AnalyticAt ℝ g 0 :=
    ((analyticAt_id.pow 2).mul (S_analytic.pow 4)).div
      ((analyticAt_const.mul z_analytic).add analyticAt_const) (by norm_num [z])
  obtain ⟨K,hK,he⟩ := primitive_factor ha 2 1
  refine ⟨K,hK,?_⟩
  have h : g₂ = fun u => 1 + u^2*g u := by
    ext u
    unfold g₂ g
    rw [z_sq]; poly_close
  filter_upwards [he] with t ht
  rw [G₂,h,ht,one_mul]

private def P (t : ℝ) := S t/(1+Hopf.ρ t)

private theorem P_analytic : AnalyticAt ℝ P 0 :=
  S_analytic.div (analyticAt_const.add ρ_analytic) (by simp)

private theorem radial_identity {t : ℝ} (ht : regular t) :
    Radial.Scaled.radialMap t = Hopf.ρ t / (1+Hopf.ρ t) := by
  have hr := Hopf.ρ_pos ht
  have hc := Real.cos_pos_of_mem_Ioo (Hopf.half_mem ht)
  have hd := Radial.Scaled.radial_den (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  apply (eq_div_iff (show 1+Hopf.ρ t ≠ 0 by positivity)).mpr
  rw [Radial.Scaled.radialMap, Hopf.ρ, Real.tan_eq_sin_div_cos]
  field_simp
  poly_close

private theorem radial_factor {t : ℝ} (ht : regular t) :
    Radial.Scaled.radialMap t = t*P t := by
  rw [radial_identity ht,P,ρ_expansion]
  ring

private def leftPoly (x : ℝ) :=
  (-57 - 78*x + 1871*x^2 - 4665*x^3 + 5070*x^4 - 2655*x^5 + 550*x^6)/5

private def rightPoly (x : ℝ) :=
  (11 - 202*x + 971*x^2 - 2685*x^3 + 3630*x^4 - 2295*x^5 + 550*x^6)/5

private theorem left_id (x : ℝ) :
    Radial.profile x = -36/5*x^2 + x^3*leftPoly x := by
  unfold Radial.profile leftPoly
  poly_close

private theorem right_id (x : ℝ) :
    -Radial.profile (1-x) = 2*x + 2*x^2 + x^3*rightPoly x := by
  unfold Radial.profile rightPoly
  poly_close

theorem targetW_factor : ∃ U : ℝ → ℝ, ContDiffAt ℝ ∞ U 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), targetW t = -9/5*t^2 + t^3*U t := by
  refine ⟨fun t => -36/5 * dslope P 0 t * (P t + 1/2) + P t^3 * leftPoly (t*P t),
    ?_,?_⟩
  · have hp : ContDiffAt ℝ ∞ P 0 := P_analytic.contDiffAt
    have hd : ContDiffAt ℝ ∞ (dslope P 0) 0 := (divided P_analytic).contDiffAt
    have hl : ContDiff ℝ ∞ leftPoly := by unfold leftPoly; fun_prop
    fun_prop
  filter_upwards [near_regular] with t ht
  change Radial.profile (Radial.Scaled.radialMap t) = _
  rw [left_id,radial_factor ht]
  have hp : P t = 1/2 + t*dslope P 0 t := by
    have hz : P 0 = 1/2 := by simp [P]
    rw [← hz]
    exact expansion P t
  rw [hp]
  poly_close

theorem targetW_reflected_factor : ∃ V : ℝ → ℝ, ContDiffAt ℝ ∞ V 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), -targetW (Real.pi-t) = t + t^3*V t := by
  refine ⟨fun t => 2*H t - 2*S t*P t^2 + P t^3*rightPoly (t*P t),?_,?_⟩
  · have hp : ContDiffAt ℝ ∞ P 0 := P_analytic.contDiffAt
    have hs : ContDiffAt ℝ ∞ S 0 := S_analytic.contDiffAt
    have hh : ContDiffAt ℝ ∞ H 0 := H_analytic.contDiffAt
    have hr : ContDiff ℝ ∞ rightPoly := by unfold rightPoly; fun_prop
    fun_prop
  filter_upwards [near_regular] with t ht
  have hr := Hopf.ρ_pos ht
  have he (x : ℝ) (hx : x = Hopf.ρ t / (1 + Hopf.ρ t)) :
      2*x + 2*x^2 = 2*Hopf.ρ t - 2*Hopf.ρ t*x^2 := by
    rw [hx]
    field_simp
    poly_close
  change -Radial.profile (Radial.Scaled.radialMap (Real.pi-t)) = _
  rw [Radial.Scaled.radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩),
    right_id,he _ (radial_identity ht),radial_factor ht,ρ_expansion,S_expansion]
  poly_close

end Twisted.Factor9

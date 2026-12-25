import StepGauge
import StepEnds
import StepActualY

/-!
# The spin commutator and the leading gauge coefficients

The generators are evaluated in the ambient quaternion space. Symmetry of
the second derivative cancels the terms containing two derivatives of
the field. The two derivatives of the generators leave the Lie bracket.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Gauge9
open Kernel9
open scoped ContDiff

private theorem spinJ_zero' (q : Label) : spinJ 0 q = q := by
  apply Subtype.ext
  simp [spinJ,rotateJ]

private theorem vel_I (q : Label) :
    HasDerivAt (fun t => (End8.spinI t q).val) (End8.generatorI q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (End8.generatorI q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

private theorem vel_J (q : Label) :
    HasDerivAt (fun t => (spinJ t q).val) (generatorJ q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (generatorJ q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

private theorem vel_K (q : Label) :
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
  ring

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
  fin_cases i <;> simp [End8.spinI,End8.rotateI,Hopf.spin,Hopf.rotate] <;> ring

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
    ring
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
end

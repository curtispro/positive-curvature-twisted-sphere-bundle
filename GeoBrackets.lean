import GeoKoszul

/-! The structure constants of the moving frame follow by differentiating
the three spin flows and cancelling the symmetric Hessian. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Geo
open Kernel9 PolarCalculation
open scoped ContDiff

section
open Gauge9 (spinJ rotateJ generatorJ I J K)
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

private theorem gen_JI (q : Label) :
    HasDerivAt (fun t => generatorJ (End8.spinI t q).val) (Hopf.generator q.val) 0 := by
  have h := hasDerivAt_pi.mp (vel_I q)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 2).neg
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using (h 3).neg
  · exact h 0
  · exact h 1

private theorem gen_IJ (q : Label) :
    HasDerivAt (fun t => End8.generatorI (spinJ t q).val) (-Hopf.generator q.val) 0 := by
  have h := hasDerivAt_pi.mp (vel_J q)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · simpa [Hopf.generator,End8.generatorI,generatorJ] using h 3
  · exact (h 2).neg

private theorem eval_along {F : Label → ℝ} {f : Atlas.X → ℝ}
    (hf : ContDiff ℝ ∞ f) (he : ∀ q : Label, f q.val = F q)
    {φ : SpinFlow} {D : Atlas.X → Atlas.X} (h₀ : ∀ q, φ 0 q = q)
    (hd : ∀ q, HasDerivAt (fun t => (φ t q).val) (D q.val) 0) :
    along φ F = fun q => fderiv ℝ f q.val (D q.val) := by
  funext q
  have h := (hf.differentiable (by simp) (φ 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (hd q)
  simpa only [along,Function.comp_def,he,h₀] using h.deriv

theorem IJ_commutator {F : Label → ℝ} (hF : SmoothLabel F) (q : Label) :
    I (J F) q = J (I F) q + 2 * K F q := by
  obtain ⟨f,hf,he⟩ := hF
  have h := contDiff_infty.mpr hf
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hs := ((hf 2).contDiffAt (x := q.val)).isSymmSndFDerivAt (by norm_num)
  have hi := (hd (End8.spinI 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (vel_I q)
  have hj := (hd (spinJ 0 q).val).hasFDerivAt.comp_hasDerivAt 0 (vel_J q)
  have hIJ := (hi.clm_apply (gen_JI q)).deriv
  have hJI := (hj.clm_apply (gen_IJ q)).deriv
  simp only [Function.comp_def,End8.spinI_zero,spinJ_zero',map_neg] at hIJ hJI
  rw [show K F = _ from eval_along h he Hopf.spin_zero vel_K,
    show I F = _ from eval_along h he End8.spinI_zero vel_I,
    show J F = _ from eval_along h he spinJ_zero' vel_J]
  unfold I J along
  rw [hIJ,hJI,hs.eq]
  ring

end

theorem L_M (f : R) : L (M f) = M (L f) + 2 * U f := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [M_lift,L_lift,L_lift,M_lift,U_lift]
  apply extR
  intro t ht q
  rw [map_add,map_mul,map_ofNat]
  exact IJ_commutator (smooth_slice hv ht) q

namespace Koszul

theorem dir_bracket (i j : Idx) (f : R) :
    dir i (dir j f) - dir j (dir i f) = bracket (fun m => dir m f) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [dir,bracket,D_U,D_L,D_M,U_L,U_M,L_M]

end Koszul
end Twisted.Geo
end

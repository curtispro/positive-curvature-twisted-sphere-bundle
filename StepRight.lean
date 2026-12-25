import StepLeft
import StepFactor

/-!
# Right collar in reflected coordinates

For inward distance r the angular speed is −K. The other two directions
of the inward frame are J and I. Right translation by exp(kπ/4) sends J
to I and I to −J. These two sign changes are essential in the linear term.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.First9
open Kernel9 Gauge9
open End8 (minus plus Hm Hp)
open scoped ContDiff
open Filter Topology

@[local simp] private theorem gj0 (x : Atlas.X) : generatorJ x 0 = -x 2 := rfl
@[local simp] private theorem gj1 (x : Atlas.X) : generatorJ x 1 = -x 3 := rfl
@[local simp] private theorem gj2 (x : Atlas.X) : generatorJ x 2 = x 0 := rfl
@[local simp] private theorem gj3 (x : Atlas.X) : generatorJ x 3 = x 1 := rfl

theorem P_spinI (t : ℝ) (q : Label) :
    P (End8.spinI t q) = spinJ (-t) (P q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [P,End8.spinI,End8.rotateI,spinJ,rotateJ,
    Hopf.spin,Hopf.rotate,Real.cos_pi_div_four,Real.sin_pi_div_four] <;> ring

theorem P_spinJ (t : ℝ) (q : Label) :
    P (spinJ t q) = End8.spinI t (P q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [P,End8.spinI,End8.rotateI,spinJ,rotateJ,
    Hopf.spin,Hopf.rotate,Real.cos_pi_div_four,Real.sin_pi_div_four] <;> ring

theorem P_spinK (t : ℝ) (q : Label) :
    P (Hopf.spin t q) = Hopf.spin t (P q) := by
  rw [P,P,← Hopf.spin_add,add_comm,Hopf.spin_add]

theorem I_P (F : Label → ℝ) : I (fun q => F (P q)) = fun q => -J F (P q) := by
  funext q
  unfold I J along
  simp_rw [P_spinI]
  simpa only [neg_zero] using deriv_comp_neg (fun t => F (spinJ t (P q))) 0

theorem J_P (F : Label → ℝ) : J (fun q => F (P q)) = fun q => I F (P q) := by
  funext q
  unfold I J along
  simp_rw [P_spinJ]

theorem K_P (F : Label → ℝ) : K (fun q => F (P q)) = fun q => K F (P q) := by
  funext q
  unfold K along
  simp_rw [P_spinK]

theorem primitive_P (F : Label → ℝ) :
    primitive (fun q => F (P q)) = fun q => primitive F (P q) := by
  funext q
  unfold primitive
  simp_rw [P_spinK]

theorem R_P : R Fp = fun q => - A plus (P q) := by
  funext q
  unfold Fp
  simp only [R,A,U,primitive_P]
  ring

theorem I_R : I (R Fp) = fun q => J (A plus) (P q) := by
  funext q
  rw [R_P]
  have h := congrFun (I_P (A plus)) q
  unfold I along at h ⊢
  rw [deriv.fun_neg,h,neg_neg]

theorem J_R : J (R Fp) = fun q => -I (A plus) (P q) := by
  funext q
  rw [R_P]
  have h := congrFun (J_P (A plus)) q
  unfold J along at h ⊢
  rw [deriv.fun_neg,h]

variable {r L M N O : ℝ}

theorem K_affine_P {F G : Label → ℝ} (a : ℝ) (h : SmoothLabel F)
    (k : SmoothLabel G) :
    K (fun q => a*F (P q) + G q) = fun q => a*K F (P q) + K G q := by
  rw [K_affine a (show SmoothLabel (fun q => F (P q)) from
    RealMoments.spin_pullback h (Real.pi/4)) k,K_P]

/-- Cubic coefficient of the reflected quadratic component. -/
def RuRight (r L _M N O : ℝ) (q : Label) :=
  -quadCoeff r L N O (K (I (A plus)) (P q)) (J (A plus) (P q)) (-18/5 * y₂ q)

/-- Cubic coefficient of the reflected linear component. -/
def RvRight (r _L M N O : ℝ) (q : Label) :=
  linCoeff r M N O (K (J (A plus)) (P q)) (I (A plus) (P q)) (dπ y₂ q)

/-- Here r is inward distance and the Hopf cylinder time is π−r. -/
theorem right_expansion (hr : 0 < r) (hl : r < 1/4)
    (h₁ : f₁sq r = r^2+r^4*L) (h₂ : f₂sq r = 1+r^4*M)
    (h₃ : G₁ r = -1/r+r*N) (h₄ : G₂ r = r+r^3*O) (q : Label) :
    lj (Real.pi-r) q = r^2*(-18/5 * y₂ q) + r^3*RuRight r L M N O q ∧
    r*Hp' q + li (Real.pi-r) q = r*(2*y₁ q) + r^3*RvRight r L M N O q := by
  have ht : Real.pi-1/4 < Real.pi-r := by linarith
  have hb : b minus Fp (Real.pi-r) = fun p => -r * K (A plus) (P p) := by
    funext p
    rw [b,(right_profiles ht).1,(right_profiles ht).2.1,sub_sub_cancel,
      K_A End8.plus_continuous (odd_iff_antipodal.mpr End8.plus_odd)]
    unfold Fp
    simp only [primitive_P]
    ring
  have hc : c minus Fp y₁ y₂ (Real.pi-r) = fun p => G₂ r * J (A plus) (P p) := by
    funext p
    rw [c_right _ _ _ _ ht,sub_sub_cancel,I_R]
  have hd : d minus Fp y₁ y₂ (Real.pi-r) =
      fun p => -G₁ r * I (A plus) (P p) + dπ y₂ p := by
    funext p
    rw [d_right _ _ _ _ ht,sub_sub_cancel,J_R]
    ring
  have hw : K (dπ y₂) q = -18/5 * y₂ q := by
    have he : K (dπ y₂) q = Radial.Scaled.slope 0 * y₂ q :=
      (RealMoments.boundary_speeds q).2
    rwa [Radial.Scaled.slope_left] at he
  have hk : SmoothLabel (dπ y₂) := RealMoments.rightFinite_smooth
  constructor
  · simp only [lj,LKJ,hb,hc,hd,J_scale,J_P,K_affine_P _ (smooth_I A_plus_smooth) hk,
      hw,f₂sq_reflect,RuRight]
    linear_combination -quad_alg hr h₁ h₃ h₄ (IK_plus (P q)) (-18/5*y₂ q)
  · simp only [li,LKI,hb,hc,hd,I_scale,I_P,K_scale,K_P,
      show f₁sq (Real.pi-r) = f₂sq r from rfl,RvRight,Hp',y₁]
    linear_combination lin_alg hr h₂ h₃ h₄ (Y_plus (P q)) (I (A plus) (P q)) (dπ y₂ q)

variable {δ : ℝ}

/-- On the right collar the other factor of the cutoff is exactly one. -/
theorem right_cutoff (hδ : 0 < δ) (hδ' : δ < 1/4) (hr : r < 1/4) :
    cutoff δ (Real.pi-r) = Real.smoothTransition (r/δ-1) := by
  have h : 1 ≤ (Real.pi-r)/δ-1 := by
    have : 2 ≤ (Real.pi-r)/δ := (le_div_iff₀ hδ).mpr (by linarith [Real.pi_gt_three])
    linarith
  rw [cutoff,Real.smoothTransition.one_of_one_le h,one_mul,sub_sub_cancel]

/-- The complete reflected fields, throughout the transition annulus as
well as the physical collar and the target region. -/
theorem right_interpolation (hδ : 0 < δ) (hδ' : δ < 1/4) (hr : r < 1/4)
    (q : Label) (s : ℝ) :
    let p := Hopf.spin (-s) q
    let k := Real.smoothTransition (r/δ-1);
    -v δ q (-s) (Real.pi-r) =
      (1-k)*lj (Real.pi-r) p + k*PolarCalculation.w₁ (y₂ p) r ∧
    -u δ q (-s) (Real.pi-r) =
      (1-k)*(r*Hp' p + li (Real.pi-r) p) + k*PolarCalculation.w₂ (y₁ p) r := by
  obtain ⟨hb,hp,_⟩ := right_profiles (show Real.pi-1/4 < Real.pi-r by linarith)
  simp only [u,v,coeffs,Coeffs.ofMixed,ki,kj,hb,hp,sub_sub_cancel,
    right_cutoff hδ hδ' hr,PolarCalculation.w₁,PolarCalculation.w₂,PolarCalculation.reflected]
  constructor <;> ring

end Twisted.First9
end

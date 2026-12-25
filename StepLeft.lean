import StepVariation
import StepCommute
import StepRealMoments

/-! Exact matching of both transverse entries before cutting off the pole jets.
The remainders are finite sums with scalar polynomial coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.First9
open Kernel9 Gauge9
open End8 (minus plus Hm Hp)
open scoped ContDiff

/-- Coefficient of the cubic error in the quadratically vanishing component. -/
def quadCoeff (t L N O D E W : ℝ) :=
  (N-L+t^2*L*N)*D + 2*(O-1-t^2*(L+O)-t^4*L*O)*E - t*L*W

/-- Coefficient of the cubic error in the linearly vanishing component. -/
def linCoeff (t M N O B H C : ℝ) :=
  (O+t^2*M+t^4*M*O)*B + 2*M*(-1+t^2*N)*H - 2*t*M*C

variable {t L M N O : ℝ}

theorem quad_alg (ht : 0 < t) (h₁ : f₁sq t = t^2+t^4*L)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O)
    {P D E : ℝ} (h : P-D+2*E = 0) (W : ℝ) :
    -(-t*P + f₁sq t * (-G₁ t*D + W) + 2*(1-f₁sq t)*(-G₂ t*E)) =
      t^2*(-W) + t^3*quadCoeff t L N O D E W := by
  rw [show P = D - 2*E by linarith, h₁,h₃,h₄,quadCoeff]
  field_simp
  ring

theorem lin_alg (ht : 0 < t) (h₂ : f₂sq t = 1+t^4*M)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O)
    {Y F B P : ℝ} (h : 2*Y = F+B+P) (H C : ℝ) :
    t*F - (-t*P + f₂sq t * (-G₂ t*B) - 2*(1-f₂sq t)*(-G₁ t*H+C)) =
      t*(2*Y) + t^3*linCoeff t M N O B H C := by
  rw [h,h₂,h₃,h₄,linCoeff]
  field_simp
  ring

theorem along_scale (φ : SpinFlow) (a : ℝ) (F : Label → ℝ) :
    along φ (fun q => a * F q) = fun q => a * along φ F q := by
  funext q
  simp only [along,deriv_const_mul_field]

theorem I_scale (a : ℝ) (F : Label → ℝ) :
    I (fun q => a * F q) = fun q => a * I F q := along_scale _ _ _
theorem J_scale (a : ℝ) (F : Label → ℝ) :
    J (fun q => a * F q) = fun q => a * J F q := along_scale _ _ _
theorem K_scale (a : ℝ) (F : Label → ℝ) :
    K (fun q => a * F q) = fun q => a * K F q := along_scale _ _ _

theorem K_A {F : Label → ℝ} (hc : Continuous F) (ho : Kernel9.Odd F) :
    K (A F) = fun q => -primitive F q / 2 := by
  funext q
  rw [← along_U hc ho]
  simp only [K,A,along,deriv_div_const,deriv.fun_neg]

theorem K_diff {F : Label → ℝ} (h : SmoothLabel F) (q : Label) :
    HasDerivAt (fun s => F (Hopf.spin s q)) (K F q) 0 := by
  apply DifferentiableAt.hasDerivAt
  obtain ⟨f,hf,he⟩ := h
  simp_rw [← he]
  exact ((hf 1).differentiable le_rfl _).comp 0 (Hopf.spin_hasDerivAt q 0).differentiableAt

theorem K_affine {F G : Label → ℝ} (a : ℝ) (h : SmoothLabel F)
    (k : SmoothLabel G) :
    K (fun q => a*F q + G q) = fun q => a*K F q + K G q := by
  funext q
  exact (((K_diff h q).const_mul a).fun_add (K_diff k q)).deriv

theorem smooth_A {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (A F) := by
  obtain ⟨f,hf,he⟩ := hF.U_smooth
  exact ⟨fun x => -f x / 2,fun n => (hf n).neg.div_const 2, fun q => by simp only [A,he]⟩

theorem A_minus_smooth : SmoothLabel (A minus) := by
  obtain ⟨f,hf,he⟩ := End8.minus_smooth
  exact smooth_A ⟨f,contDiff_infty.mp hf,he⟩

theorem A_plus_smooth : SmoothLabel (A plus) := by
  obtain ⟨f,hf,he⟩ := End8.plus_smooth
  exact smooth_A ⟨f,contDiff_infty.mp hf,he⟩

def Ru (t L _M N O : ℝ) (q : Label) :=
  quadCoeff t L N O (K (I (A minus)) q) (J (A minus) q) (18/5 * y₁ q)

def Rv (t _L M N O : ℝ) (q : Label) :=
  linCoeff t M N O (K (J (A minus)) q) (I (A minus) q) (c₀ y₁ q)

theorem left_expansion (ht : 0 < t) (hl : t < 1/4)
    (h₁ : f₁sq t = t^2+t^4*L) (h₂ : f₂sq t = 1+t^4*M)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O) (q : Label) :
    -li t q = t^2*(-18/5 * y₁ q) + t^3*Ru t L M N O q ∧
    t*Hm q - lj t q = t*(2*y₂ q) + t^3*Rv t L M N O q := by
  have hb : b minus Fp t = fun p => -t * K (A minus) p := by
    funext p
    rw [b,(left_profiles hl).1,(left_profiles hl).2.1,K_A End8.minus_continuous fm_odd]
    ring
  have hc := funext (c_left minus Fp y₁ y₂ hl)
  have hd := funext (d_left minus Fp y₁ y₂ hl)
  have hw : K (c₀ y₁) q = 18/5 * y₁ q := by
    have he : -K (c₀ y₁) q = Radial.Scaled.slope 0 * y₁ q :=
      (RealMoments.boundary_speeds q).1
    rw [Radial.Scaled.slope_left] at he
    linarith
  have hk : SmoothLabel (c₀ y₁) := RealMoments.leftFinite_smooth
  constructor
  · simp only [li,LKI,hb,hc,hd,K_affine _ (smooth_I A_minus_smooth) hk,hw,I_scale]
    rw [quad_alg ht h₁ h₃ h₄ (IK_minus q)]
    unfold Ru
    ring
  · simp only [lj,LKJ,hb,hc,hd,J_scale,K_scale]
    exact lin_alg ht h₂ h₃ h₄ (Y_minus q) _ _

end Twisted.First9
end

import GeoJetAlgebra
import GeoLie
import StepRight
import StepFieldSmooth
import StepSlope

/-! The right collar in the inward frame.  The transported spin coordinate is
P q.  The transverse directions of the inward frame are I and −J there, and
the angular velocity is −K. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Boundary5

open First9 Gauge9 Geo Kernel9
open End8 (minus plus)
open Filter Topology
open scoped ContDiff

namespace Reflected
variable {r δ : ℝ}

theorem kk_right (hr : r < 1/4) :
    kk (Real.pi-r) = fun p => r * Fp p := by
  funext p
  exact (right_collar minus Fp (show Real.pi-1/4 < Real.pi-r by linarith) p).1.trans
    (by rw [sub_sub_cancel])

theorem Tkk_right (hr : r < 1/4) (q : Label) :
    T kk (Real.pi-r) q = -Fp q := by
  have he : (fun t => kk t q) =ᶠ[𝓝 (Real.pi-r)] fun t => (Real.pi-t) * Fp q := by
    filter_upwards [Ioi_mem_nhds (show Real.pi-1/4 < Real.pi-r by linarith)] with t ht
    exact (right_collar minus Fp ht q).1
  rw [T,he.deriv_eq,(((hasDerivAt_id' (Real.pi-r)).const_sub Real.pi).mul_const _).deriv]
  simp

theorem a_right (hr : r < 1/4) :
    va (Real.pi-r) = fun q => -A plus (P q) :=
  (Gauge9.a_right minus Fp (show Real.pi-1/4 < Real.pi-r by linarith)).trans R_P

theorem b_right (hr : r < 1/4) :
    vb (Real.pi-r) = fun p => -r * K (A plus) (P p) := by
  have ht : Real.pi-1/4 < Real.pi-r := by linarith
  funext p
  rw [vb,b,(right_profiles ht).1,(right_profiles ht).2.1,sub_sub_cancel,
    K_A End8.plus_continuous (odd_iff_antipodal.mpr End8.plus_odd)]
  unfold Fp
  simp only [primitive_P]
  ring

theorem c_right (hr : r < 1/4) :
    vc (Real.pi-r) = fun p => G₂ r * J (A plus) (P p) := by
  funext p
  have ht : Real.pi-1/4 < Real.pi-r := by linarith
  rw [vc,Gauge9.c_right _ _ _ _ ht,sub_sub_cancel,I_R]

theorem d_right (hr : r < 1/4) :
    vd (Real.pi-r) = fun p => -G₁ r * I (A plus) (P p) + dπ y₂ p := by
  funext p
  have ht : Real.pi-1/4 < Real.pi-r := by linarith
  rw [vd,Gauge9.d_right _ _ _ _ ht,sub_sub_cancel,J_R]
  ring

theorem kd_right (q : Label) : K (dπ y₂) q = -18/5*y₂ q := by
  have he : K (dπ y₂) q = Radial.Scaled.slope 0 * y₂ q :=
    (RealMoments.boundary_speeds q).2
  rwa [Radial.Scaled.slope_left] at he

theorem k_right (hδ : 0 < δ) (hr : r ≤ δ) (hl : r < 1/4) (q : Label) :
    ki δ (Real.pi-r) q = -(r * Hp' q) ∧ kj δ (Real.pi-r) q = 0 := by
  have hc := cut_right (t := Real.pi-r) hδ (by simpa only [sub_sub_cancel])
  obtain ⟨hb,hp,_⟩ := right_profiles (show Real.pi-1/4 < Real.pi-r by linarith)
  simp [ki,kj,hc,hb,hp]

theorem vkk_right (hr : r < 1/4) (q : Label) :
    V kk (Real.pi-r) q =
      A plus (P q) * Fp q + (-r * K (A plus) (P q)) * (r * K Fp q) +
      (G₂ r * J (A plus) (P q)) * (r * I Fp q) +
      (-G₁ r * I (A plus) (P q) + dπ y₂ q) * (r * J Fp q) := by
  rw [V,Tkk_right hr,kk_right hr,a_right hr,b_right hr,c_right hr,d_right hr,
    K_scale,I_scale,J_scale,neg_mul_neg]

theorem transport {L M N O : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hl : r < 1/4) (hs : r ≤ δ)
    (h₁ : f₁sq r = r^2+r^4*L) (h₂ : f₂sq r = 1+r^4*M)
    (h₃ : G₁ r = -1/r+r*N) (h₄ : G₂ r = r+r^3*O) (q : Label) :
    lieKK δ (Real.pi-r) q = uncancelled r L M N O
      (Fp q) (A plus (P q)) (K (A plus) (P q)) (I (A plus) (P q))
      (J (A plus) (P q)) (K (I (A plus)) (P q)) (K (J (A plus)) (P q))
      (dπ y₂ q) (K (dπ y₂) q) (y₁ q) (Hp' q)
      (K Fp q) (I plus (P q)) (J plus (P q)) (K (K (A plus)) (P q)) := by
  obtain ⟨hi,hj⟩ := k_right hδ hs hl q
  obtain ⟨hu,hv⟩ := right_expansion hr hl h₁ h₂ h₃ h₄ q
  have he : li (Real.pi-r) q = r*(2*y₁ q) + r^3*RvRight r L M N O q - r*Hp' q :=
    by linarith only [hv]
  have hd : SmoothLabel (dπ y₂) := RealMoments.rightFinite_smooth
  have heI : I Fp q = -J plus (P q) := congrFun (I_P plus) q
  have heJ : J Fp q = I plus (P q) := congrFun (J_P plus) q
  rw [lieKK,vkk_right hl q,heI,heJ,hi,hj,he,hu,kk_right hl,b_right hl,c_right hl,d_right hl]
  simp only [K_scale,K_P,K_affine_P _ A_plus_smooth.alongI hd,uncancelled,kd_right,
    RuRight,RvRight]
  ring

end Reflected


/-- At the right end, the parameter increases inward. The derivative
with respect to cylinder time carries the opposite sign. -/
theorem lieKK_right_jet {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) :
    Jet (fun r q => lieKK δ (Real.pi-r) q)
      (fun q => base plus (RealMoments.P0 q)) RealMoments.rawSlopeRight := by
  obtain ⟨L,hL,eL⟩ := Factor9.f₁sq_factor
  obtain ⟨M,hM,eM⟩ := Factor9.f₂sq_factor
  obtain ⟨N,hN,eN⟩ := Factor9.G₁_factor
  obtain ⟨O,hO,eO⟩ := Factor9.G₂_factor
  have hFp : SmoothLabel plus := SmoothLabel.of_extension End8.plus_smooth
  have hA := A_plus_smooth
  have hC : SmoothLabel (dπ y₂) := RealMoments.rightFinite_smooth
  apply jet_of_remainder right_base_smooth right_slope_smooth
    (residue_smooth hL hM hN hO fp_smooth
      (hA.alongK.spin (Real.pi/4)) (hA.alongI.spin (Real.pi/4))
      (hA.alongJ.spin (Real.pi/4)) (hA.alongI.alongK.spin (Real.pi/4))
      (hA.alongJ.alongK.spin (Real.pi/4)) hC hC.alongK
      y₁_smooth hp_smooth fp_smooth.alongK (hFp.alongI.spin (Real.pi/4))
      (hFp.alongJ.spin (Real.pi/4)) (hA.alongK.alongK.spin (Real.pi/4)))
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [Factor9.near_regular,hs,eL,eM,eN,eO] with r hr hs h₁ h₂ h₃ h₄
  intro q
  rw [Reflected.transport hδ hr.1 (hs.trans hd) hs.le h₁ h₂ h₃ h₄ q]
  exact cancel_poles hr.1 h₃ h₄ _ _ _ _ _ _ _ _ _ _ _
    (RealMoments.turn plus (P q)) _ _ _ _ (End8.Hp_eq (P q))

end Twisted.Boundary5
end

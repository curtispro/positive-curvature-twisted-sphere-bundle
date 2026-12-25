import GeoJetAlgebra
import GeoLie
import StepFactor

/-! The genuine KK Lie derivative on the left collar, including its first jet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Boundary5
open Kernel9 Gauge9 First9 Geo Factor9
open End8 (minus Hm)
open Filter Topology
open scoped ContDiff

variable {δ t L M N O : ℝ}

theorem T_kk_left (ht : t < 1 / 4) (q : Label) : T kk t q = minus q := by
  have he : (fun r => kk r q) =ᶠ[𝓝 t] (fun r => r * minus q) := by
    filter_upwards [Iio_mem_nhds ht] with r hr using (left_collar minus Fp hr q).1
  rw [T,he.deriv_eq,((hasDerivAt_id' t).mul_const _).deriv,one_mul]

theorem uncancelled_left (hδ : 0 < δ) (ht : 0 < t) (hl : t < 1/4) (hw : t ≤ δ)
    (h₁ : f₁sq t = t^2+t^4*L) (h₂ : f₂sq t = 1+t^4*M)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O) (q : Label) :
    lieKK δ t q = uncancelled t L M N O (minus q) (A minus q) (K (A minus) q)
      (I (A minus) q) (J (A minus) q) (K (I (A minus)) q) (K (J (A minus)) q)
      (c₀ y₁ q) (K (c₀ y₁) q) (y₂ q) (Hm q) (K minus q) (I minus q)
      (J minus q) (K (K (A minus)) q) := by
  have hk : kk t = fun p => t*minus p := funext (fun p => (left_collar minus Fp hl p).1)
  have ha : va t = A minus := a_left _ _ hl
  have hb : vb t = fun p => -t * K (A minus) p := by
    funext p
    rw [vb,b,(left_profiles hl).1,(left_profiles hl).2.1,K_A End8.minus_continuous fm_odd]
    ring
  have hc : vc t = fun p => -G₁ t * I (A minus) p + c₀ y₁ p :=
    funext (c_left minus Fp y₁ y₂ hl)
  have hd : vd t = fun p => -G₂ t * J (A minus) p :=
    funext (d_left minus Fp y₁ y₂ hl)
  have hz : K (c₀ y₁) q = 18/5 * y₁ q := by
    have he := (RealMoments.boundary_speeds q).1
    rw [Radial.Scaled.slope_left] at he
    change -K (c₀ y₁) q = -18/5 * y₁ q at he
    linarith
  have hi : ki δ t q = 0 := by simp [ki,cut_left hδ hw,(left_profiles hl).2.1]
  have hj : kj δ t q = t*Hm q := by simp [kj,cut_left hδ hw,(left_profiles hl).1]
  obtain ⟨hh₁, hh₂⟩ := left_expansion ht hl h₁ h₂ h₃ h₄ q
  have hk' : SmoothLabel (c₀ y₁) := RealMoments.leftFinite_smooth
  simp only [lieKK,V,ha,hb,hc,hd,hk,T_kk_left hl,hi,hj,K_affine _ A_minus_smooth.alongI hk',
    K_scale,I_scale,J_scale, zero_sub,zero_add,hh₁,hh₂,uncancelled,hz,Ru,Rv]
  ring

/-- The left end is measured in the increasing direction of the cylinder. -/
theorem lieKK_left_jet (hδ : 0 < δ) (hd : δ < 1/4) :
    Jet (lieKK δ) (base minus) RealMoments.rawSlopeLeft := by
  obtain ⟨L,hL,eL⟩ := f₁sq_factor
  obtain ⟨M,hM,eM⟩ := f₂sq_factor
  obtain ⟨N,hN,eN⟩ := G₁_factor
  obtain ⟨O,hO,eO⟩ := G₂_factor
  have hA := A_minus_smooth
  have hC : SmoothLabel (c₀ y₁) := RealMoments.leftFinite_smooth
  apply jet_of_remainder left_base_smooth left_slope_smooth
    (residue_smooth hL hM hN hO fm_smooth hA.alongK hA.alongI hA.alongJ
      hA.alongI.alongK hA.alongJ.alongK hC hC.alongK y₂_smooth hm_smooth fm_smooth.alongK
      fm_smooth.alongI fm_smooth.alongJ hA.alongK.alongK)
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [near_regular,hs,eL,eM,eN,eO] with t ht hs h₁ h₂ h₃ h₄
  intro q
  rw [uncancelled_left hδ ht.1 (hs.trans hd) hs.le h₁ h₂ h₃ h₄ q]
  exact cancel_poles ht.1 h₃ h₄ _ _ _ _ _ _ _ _ _ _ _
    (RealMoments.turn minus q) _ _ _ _ (End8.Hm_eq q)

end Twisted.Boundary5
end

import GeoRightJets

/-! Endpoint regularity for the TT and TK entries of the second-order Lie correction.
On either collar the first flat equation eliminates the radial derivative of b.
The transverse equations eliminate the radial derivatives of c and d.
The collapsing denominator then cancels against the quadratic vanishing of S. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Boundary5
open Kernel9 Gauge9 Geo First9
open End8 (minus plus Hm)
open Topology Filter
open scoped ContDiff

variable {t δ : ℝ}

private theorem in_end (ht : regular t) (h : t < 1/4 ∨ Real.pi-1/4 < t) (q : Label) :
    ti t q = 0 ∧ tj t q = 0 := by
  rcases h with hl|hr
  · exact Gauge9.left_collar minus Fp y₁ y₂ ht hl q
  · exact Gauge9.right_collar minus Fp y₁ y₂ ht hr q

private theorem tt_zero (h : t < 1/4 ∨ Real.pi-1/4 < t) (q : Label) : tt t q = 0 := by
  rcases h with hl|hr
  · exact (Kernel9.left_collar minus Fp hl q).2.2
  · exact (Kernel9.right_collar minus Fp hr q).2.2

theorem lieTT_zero (ht : regular t) (h : t < 1/4 ∨ Real.pi-1/4 < t) (q : Label) :
    lieTT t q = 0 := by
  obtain ⟨hi,hj⟩ := in_end ht h q
  have hzero : tt t = fun _ => 0 := funext (tt_zero h)
  have ha : (fun u => tt u q) =ᶠ[𝓝 t] fun _ => 0 := by
    rcases h with hl|hr
    · filter_upwards [Iio_mem_nhds hl] with u hu using tt_zero (.inl hu) q
    · filter_upwards [Ioi_mem_nhds hr] with u hu using tt_zero (.inr hu) q
  have hh : T tt t q = 0 := by rw [T,ha.deriv_eq,deriv_const]
  simp [lieTT,V,hh,hzero,hi,hj,K,I,J,along]

private theorem near_both : ∀ᶠ r in 𝓝[>] (0:ℝ), regular r ∧ r < 1/4 := by
  exact Factor9.near_regular.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))

theorem lieTT_left : SmoothZero lieTT := by
  refine ⟨fun _ => 0,fun _ => contDiffAt_const,?_⟩
  filter_upwards [near_both] with r hr using fun q => (lieTT_zero hr.1 (.inl hr.2) q).symm

theorem lieTT_right : SmoothZero (fun r q => lieTT (Real.pi-r) q) := by
  refine ⟨fun _ => 0,fun _ => contDiffAt_const,?_⟩
  filter_upwards [near_both] with r hr
  intro q
  exact (lieTT_zero (Gauge9.reflected_regular hr.1) (.inr (by linarith [hr.2])) q).symm


private theorem tk_expand (ht : regular t) (h : t < 1/4 ∨ Real.pi-1/4 < t)
    (δ : ℝ) (q : Label) :
    lieTK δ t q = -K (va t) q * kk t q +
      (-I (va t) q / f₁sq t) * (ki δ t q + (ki δ t q - li t q)) +
      (-J (va t) q / f₂sq t) * (kj δ t q + (kj δ t q - lj t q)) := by
  obtain ⟨hi,hj⟩ := in_end ht h q
  have hb : T vb t q = -K (va t) q := by
    have he : T vb t q + K (va t) q = 0 :=
      Gauge9.TK minus Fp End8.minus_continuous fm_odd fp_continuous fp_odd t q
    linarith
  have hc : T vc t q = -I (va t) q / f₁sq t := by
    change f₁sq t * T vc t q + I (va t) q = 0 at hi
    apply (eq_div_iff (f₁sq_pos ht).ne').mpr
    linarith
  have hd : T vd t q = -J (va t) q / f₂sq t := by
    change f₂sq t * T vd t q + J (va t) q = 0 at hj
    apply (eq_div_iff (f₂sq_pos ht).ne').mpr
    linarith
  simp only [lieTK,hb,hc,hd,hi,hj,tt_zero h q,mul_zero,add_zero]

private def normalizedTK (t L M F B U V Z Q H Y R : ℝ) :=
  -B*(t*F) + -U*(1+t^2*L)⁻¹*(Z+t*Q) +
    -V*(1+t^4*M)⁻¹*(t*H+(t*(2*Y)+t^3*R))

private theorem normalizeTK {L M : ℝ} (ht : 0 < t)
    (h₁ : f₁sq t = t^2+t^4*L) (h₂ : f₂sq t = 1+t^4*M) (F B U V Z Q H Y R : ℝ) :
    -B*(t*F) + (-U / f₁sq t)*(t^2*Z+t^3*Q) +
      (-V / f₂sq t)*(t*H+(t*(2*Y)+t^3*R)) =
        normalizedTK t L M F B U V Z Q H Y R := by
  have he : f₁sq t = t^2*(1+t^2*L) := by rw [h₁]; ring
  rw [he,h₂,normalizedTK,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  field_simp

private theorem smooth_of_eq {f g : FieldOnCylinder} (hg : SmoothZero g)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ q, f r q = g r q) : SmoothZero f := by
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨G,hG,?_⟩
  filter_upwards [eG,h] with t ht he using fun q => (ht q).trans (he q).symm

variable {L M N O : ℝ → ℝ} {F B U V Z D E C Y H : Label → ℝ}

private theorem smooth_normalized {Q R : FieldOnCylinder}
    (hL : ContDiffAt ℝ ∞ L 0) (hM : ContDiffAt ℝ ∞ M 0)
    (hF : SmoothLabel F) (hB : SmoothLabel B) (hU : SmoothLabel U) (hV : SmoothLabel V)
    (hZ : SmoothLabel Z) (hQ : SmoothZero Q) (hH : SmoothLabel H) (hY : SmoothLabel Y)
    (hR : SmoothZero R) :
    SmoothZero (fun r q => normalizedTK r (L r) (M r) (F q) (B q) (U q) (V q)
      (Z q) (Q r q) (H q) (Y q) (R r q)) := by
  have h1 : ContDiffAt ℝ ∞ (fun r => (1+r^2*L r)⁻¹) 0 :=
    (contDiffAt_const.add ((contDiffAt_id.pow 2).mul hL)).inv (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun r => (1+r^4*M r)⁻¹) 0 :=
    (contDiffAt_const.add ((contDiffAt_id.pow 4).mul hM)).inv (by simp)
  have T := SmoothZero.radial (f:=fun t => t) contDiffAt_id
  have hA := (SmoothZero.label hB).neg.mul (T.mul (SmoothZero.label hF))
  have hC := ((SmoothZero.label hU).neg.mul (SmoothZero.radial h1)).mul
    ((SmoothZero.label hZ).add (T.mul hQ))
  have hD := ((SmoothZero.label hV).neg.mul (SmoothZero.radial h2)).mul
    ((T.mul (SmoothZero.label hH)).add ((T.mul ((SmoothZero.const 2).mul
      (SmoothZero.label hY))).add ((T.pow 3).mul hR)))
  exact (hA.add hC).add hD


private theorem smooth_quad
    (hL : ContDiffAt ℝ ∞ L 0) (hN : ContDiffAt ℝ ∞ N 0)
    (hO : ContDiffAt ℝ ∞ O 0) (hD : SmoothLabel D) (hV : SmoothLabel V)
    (hZ : SmoothLabel Z) :
    SmoothZero (fun r q => quadCoeff r (L r) (N r) (O r) (D q) (V q) (Z q)) := by
  have T := SmoothZero.radial (f:=fun t => t) contDiffAt_id
  have T₂ := T.pow 2
  have T₄ := T.pow 4
  have one := SmoothZero.const 1
  have two := SmoothZero.const 2
  have sL := SmoothZero.radial hL
  have sN := SmoothZero.radial hN
  have sO := SmoothZero.radial hO
  have sD := SmoothZero.label hD
  have sV := SmoothZero.label hV
  have sZ := SmoothZero.label hZ
  exact ((((sN.sub sL).add ((T₂.mul sL).mul sN)).mul sD).add
    ((two.mul (((sO.sub one).sub (T₂.mul (sL.add sO))).sub ((T₄.mul sL).mul sO))).mul sV)).sub
      ((T.mul sL).mul sZ)

private theorem smooth_lin
    (hM : ContDiffAt ℝ ∞ M 0) (hN : ContDiffAt ℝ ∞ N 0)
    (hO : ContDiffAt ℝ ∞ O 0) (hE : SmoothLabel E) (hU : SmoothLabel U)
    (hC : SmoothLabel C) :
    SmoothZero (fun r q => linCoeff r (M r) (N r) (O r) (E q) (U q) (C q)) := by
  have T := SmoothZero.radial (f:=fun t => t) contDiffAt_id
  have T₂ := T.pow 2
  have T₄ := T.pow 4
  have one := SmoothZero.const 1
  have two := SmoothZero.const 2
  have sM := SmoothZero.radial hM
  have sN := SmoothZero.radial hN
  have sO := SmoothZero.radial hO
  have sE := SmoothZero.label hE
  have sU := SmoothZero.label hU
  have sC := SmoothZero.label hC
  exact ((((sO.add (T₂.mul sM)).add ((T₄.mul sM).mul sO)).mul sE).add
    (((two.mul sM).mul (one.neg.add (T₂.mul sN))).mul sU)).sub (((two.mul T).mul sM).mul sC)

theorem lieTK_left (hδ : 0 < δ) (hd : δ < 1/4) : SmoothZero (lieTK δ) := by
  obtain ⟨L,hL,eL⟩ := Factor9.f₁sq_factor
  obtain ⟨M,hM,eM⟩ := Factor9.f₂sq_factor
  obtain ⟨N,hN,eN⟩ := Factor9.G₁_factor
  obtain ⟨O,hO,eO⟩ := Factor9.G₂_factor
  have hA := A_minus_smooth
  have hQ : SmoothZero (fun t q => Ru t (L t) (M t) (N t) (O t) q) :=
    smooth_quad hL hN hO hA.alongI.alongK hA.alongJ (y₁_smooth.const_mul (18/5))
  have hR : SmoothZero (fun t q => Rv t (L t) (M t) (N t) (O t) q) :=
    smooth_lin hM hN hO hA.alongJ.alongK hA.alongI (c₀_smooth y₁_smooth)
  apply smooth_of_eq (smooth_normalized hL hM fm_smooth hA.alongK hA.alongI hA.alongJ
    (y₁_smooth.const_mul (-18/5)) hQ hm_smooth y₂_smooth hR)
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [Factor9.near_regular,hs,eL,eM,eN,eO] with t ht hs h₁ h₂ h₃ h₄
  intro q
  have hl := hs.trans hd
  have hi : ki δ t q = 0 := by simp [ki,cut_left hδ hs.le,(left_profiles hl).2.1]
  have hj : kj δ t q = t * Hm q := by simp [kj,cut_left hδ hs.le,(left_profiles hl).1]
  have hk : kk t q = t * minus q := (Kernel9.left_collar minus Fp hl q).1
  have ha : va t = A minus := Gauge9.a_left minus Fp hl
  obtain ⟨hu,hv⟩ := left_expansion ht.1 hl h₁ h₂ h₃ h₄ q
  rw [tk_expand ht (.inl hl),ha,hk,hi,hj,zero_sub,zero_add,hu,hv]
  exact normalizeTK ht.1 h₁ h₂ _ _ _ _ _ _ _ _ _


/-- At the right pole the J direction collapses, so the two summands
containing the transverse derivatives exchange roles. -/
theorem lieTK_right (hδ : 0 < δ) (hd : δ < 1/4) :
    SmoothZero (fun r q => lieTK δ (Real.pi-r) q) := by
  obtain ⟨L,hL,eL⟩ := Factor9.f₁sq_factor
  obtain ⟨M,hM,eM⟩ := Factor9.f₂sq_factor
  obtain ⟨N,hN,eN⟩ := Factor9.G₁_factor
  obtain ⟨O,hO,eO⟩ := Factor9.G₂_factor
  have hA := A_plus_smooth
  have ha := R_smooth fp_smooth
  have hQ : SmoothZero (fun t q => -RuRight t (L t) (M t) (N t) (O t) q) :=
    (smooth_quad hL hN hO (hA.alongI.alongK.spin (Real.pi/4))
      (hA.alongJ.spin (Real.pi/4)) (y₂_smooth.const_mul (-18/5))).neg.neg
  have hR : SmoothZero (fun t q => -RvRight t (L t) (M t) (N t) (O t) q) :=
    (smooth_lin hM hN hO (hA.alongJ.alongK.spin (Real.pi/4))
      (hA.alongI.spin (Real.pi/4)) (dπ_smooth y₂_smooth)).neg
  apply smooth_of_eq (smooth_normalized hL hM fp_smooth ha.alongK ha.alongJ ha.alongI
    (y₂_smooth.const_mul (-18/5)).neg hQ hp_smooth.neg y₁_smooth.neg hR)
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [Factor9.near_regular,hs,eL,eM,eN,eO] with r hr hs h₁ h₂ h₃ h₄
  intro q
  have hl := hs.trans hd
  have ht : Real.pi-1/4 < Real.pi-r := by linarith
  have hv : va (Real.pi-r) = R Fp := Gauge9.a_right minus Fp ht
  obtain ⟨hi,hj⟩ := Reflected.k_right hδ hs.le hl q
  obtain ⟨hu,hw⟩ := right_expansion hr.1 hl h₁ h₂ h₃ h₄ q
  have hI : -(r * Hp' q) + (-(r * Hp' q) - li (Real.pi-r) q) =
      r*(-Hp' q)+(r*(2*(-y₁ q))+r^3*(-RvRight r (L r) (M r) (N r) (O r) q)) :=
    by linarith only [hw]
  have hJ : -lj (Real.pi-r) q = r^2*(-(-18/5*y₂ q)) +
      r^3*(-RuRight r (L r) (M r) (N r) (O r) q) := by rw [hu]; ring
  rw [tk_expand (reflected_regular hr) (.inr ht),hv,Reflected.kk_right hl,hi,hj,
    zero_sub,zero_add,hI,hJ,f₂sq_reflect,show f₁sq (Real.pi-r) = f₂sq r by rfl,
    add_right_comm]
  exact normalizeTK hr.1 h₁ h₂ _ _ _ _ _ _ _ _ _

end Twisted.Boundary5
end


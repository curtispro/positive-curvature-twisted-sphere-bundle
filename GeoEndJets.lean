import GeoTensor

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! The genuine KK Lie derivative on the left collar, including its first jet. -/
namespace Twisted.Boundary5
open Kernel9 Gauge9 First9 Geo Factor9
open End8 (minus Hm)
open Filter Topology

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
    poly_close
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
  poly_close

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

/-! The right collar in the inward frame.  The transported spin coordinate is
P q.  The transverse directions of the inward frame are I and −J there, and
the angular velocity is −K. -/
namespace Twisted.Boundary5

open First9 Gauge9 Geo Kernel9
open End8 (minus plus)
open Filter Topology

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
  poly_close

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
  poly_close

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
  poly_close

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

/-!
# Endpoint extension of the axial Lie derivative mean
The open part of the mean uses the original integrand, so the final
function differentiates under the circle integral twice on every
regular orbit. At each pole only the inward first jet contributes.
-/
namespace Twisted.Boundary5
open Kernel9 RealMoments MeasureTheory Filter Topology Metric Set

abbrev Period := Set.uIcc (0:ℝ) (2*Real.pi)

def JointAt (n : ℕ) (F : ℝ × ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s ∈ Period, ContDiffAt ℝ n F (t,s)

def average (F : ℝ × ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, F (t,s)) / (2*Real.pi)

def dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := deriv (fun t => F (t,p.2)) p.1

variable {F : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ}

theorem JointAt.nearby (h : JointAt n F t) :
    ∀ᶠ y in 𝓝 t, JointAt n F y := by
  let Z := {p | ContDiffAt ℝ n F p}
  have hsub : ({t} : Set ℝ) ×ˢ Period ⊆ interior Z := by
    rintro ⟨x,s⟩ ⟨(hx : x = t),hs⟩
    subst x
    exact mem_interior_iff_mem_nhds.mpr ((h s hs).eventually (by simp))
  obtain ⟨U,V,hU,_,hx,hv,hz⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hx (mem_singleton t))] with y hy
  exact fun s hs => interior_subset (hz ⟨hy,hv hs⟩)

theorem JointAt.slice (h : JointAt n F t) :
    IntervalIntegrable (fun s => F (t,s)) volume 0 (2*Real.pi) :=
  ContinuousOn.intervalIntegrable fun s hs => ((h s hs).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem JointAt.bound (h : JointAt n F t) :
    ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ ball t ε, ∀ s ∈ Period, ‖F (y,s)‖ ≤ C := by
  obtain ⟨ε,he,hb⟩ := nhds_basis_closedBall.mem_iff.mp h.nearby
  have hc : ContinuousOn F (closedBall t ε ×ˢ Period) :=
    fun _ h' => (hb h'.1 _ h'.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t ε).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  exact ⟨ε,C,he,fun y hy s hs => hC _ ⟨ball_subset_closedBall hy,hs⟩⟩

theorem JointAt.continuous (h : JointAt n F t) : ContinuousAt (average F) t := by
  obtain ⟨ε,C,he,hb⟩ := h.bound
  apply ContinuousAt.div_const (f:=fun y => ∫ s in (0:ℝ)..2*Real.pi, F (y,s))
  apply intervalIntegral.continuousAt_of_dominated_interval
    (F:=fun y s => F (y,s)) (bound:=fun _ => C)
  · filter_upwards [h.nearby] with y hy using
      (intervalIntegrable_iff.mp hy.slice).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds t he] with y hy using
      Eventually.of_forall fun s hs => hb y hy s (uIoc_subset_uIcc hs)
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun s hs =>
      (h s (uIoc_subset_uIcc hs)).continuousAt.comp (f:=fun x => (x,s)) (continuousAt_id.prodMk continuousAt_const)

theorem has_dt {p : ℝ × ℝ} (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun x => F (x,p.2)) (fderiv ℝ F p (1,0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem JointAt.succ (h : JointAt (n+1) F t) : JointAt n (dt F) t := by
  intro s hs
  have hh := h s hs
  apply ((hh.fderiv_right (m:=n) (by simp)).clm_apply
    (contDiffAt_const (c:=((1,0):ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [hh.eventually (by simp)] with p hp using
    (has_dt (hp.differentiableAt (by simp))).deriv

theorem JointAt.derivative (h : JointAt (n+1) F t) :
    HasDerivAt (average F) (average (dt F) t) t := by
  obtain ⟨ε,C,he,hb⟩ := h.succ.bound
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp h.nearby
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=2*Real.pi)
    (F:=fun y s => F (y,s)) (F':=fun y s => dt F (y,s))
    (bound:=fun _ => C) (lt_min he hd) ?_ h.slice
    (intervalIntegrable_iff.mp h.succ.slice).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const _
  · filter_upwards [h.nearby] with y hy using
      (intervalIntegrable_iff.mp hy.slice).aestronglyMeasurable
  · exact Eventually.of_forall fun s hs y hy =>
      hb y (ball_subset_ball (min_le_left _ _) hy) s (uIoc_subset_uIcc hs)
  · refine Eventually.of_forall fun s hs y hy => ?_
    have hh := hδ (ball_subset_ball (min_le_right _ _) hy) s (uIoc_subset_uIcc hs)
    exact (has_dt (hh.differentiableAt (by simp))).differentiableAt.hasDerivAt

theorem JointAt.smooth (h : JointAt n F t) : ContDiffAt ℝ n (average F) t := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{y | JointAt 0 F y},h.nearby,
      fun _ (hy : JointAt 0 F _) => hy.continuous.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (average (dt F) y),
      ⟨{y | JointAt (n+1) F y},h.nearby,
        fun _ (hy : JointAt (n+1) F _) => hy.derivative.hasFDerivAt⟩,
        contDiffAt_const.smulRight (ih h.succ)⟩

theorem JointAt.second (h : JointAt 2 F t) :
    deriv (deriv (average F)) t = average (dt (dt F)) t := by
  have he : deriv (average F) =ᶠ[𝓝 t] average (dt F) := by
    filter_upwards [h.nearby] with u hu using hu.derivative.deriv
  rw [he.deriv_eq,h.succ.derivative.deriv]

def restrict (F : FieldOnCylinder) (q : Label) (p : ℝ × ℝ) := F p.1 (Hopf.spin p.2 q)
def spinMean (F : FieldOnCylinder) (q : Label) := average (restrict F q)

theorem spin_smooth (q : Label) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val)) :=
  contDiff_fst.prodMk ((Hopf.rotate_smooth 2).comp (f:=fun p : ℝ × ℝ => (p.2,q.val))
    (contDiff_snd.prodMk contDiff_const))

variable {H : FieldOnCylinder}

theorem regular_joint (h : RegularField H) (q : Label) (ht : regular t) :
    JointAt 2 (restrict H q) t := by
  obtain ⟨G,hG,he⟩ := h
  intro s _
  apply ((contDiffAt_infty.mp (hG (t,Hopf.rotate s q.val) ht) 2).comp
    (f:=fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val))
    (t,s) (spin_smooth q).contDiffAt).congr_of_eventuallyEq
  have h' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,s), regular p.1 :=
    continuousAt_fst.eventually (show ∀ᶠ r in 𝓝 t, regular r from Ioo_mem_nhds ht.1 ht.2)
  filter_upwards [h'] with p hp using (he p.1 (Hopf.spin p.2 q) hp).symm

def spinValue (a : Label → ℝ) (q : Label) :=
  (∫ s in (0:ℝ)..2*Real.pi, a (Hopf.spin s q))/(2*Real.pi)

theorem Jet.extension {a b : Label → ℝ} (h : Jet H a b) (q : Label) :
    ∃ D : ℝ → ℝ, ContDiffAt ℝ 2 D 0 ∧
      (D =ᶠ[𝓝[>] 0] spinMean H q) ∧ D 0 = spinValue a q ∧
      HasDerivAt D (spinValue b q) 0 := by
  obtain ⟨G,hG,he,hj⟩ := h
  let S : ℝ × ℝ → ℝ := fun p => G (p.1,Hopf.rotate p.2 q.val)
  have hs : JointAt 2 S 0 := by
    intro s _
    exact (hG (Hopf.rotate s q.val)).comp (f:=fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val))
      (0,s) (spin_smooth q).contDiffAt
  refine ⟨average S,hs.smooth,?_,?_,?_⟩
  · filter_upwards [he] with t ht
    have eq (s : ℝ) : S (t,s) = restrict H q (t,s) := ht (Hopf.spin s q)
    simp only [spinMean,average,eq]
  · have eq (s : ℝ) : S (0,s) = a (Hopf.spin s q) := (hj (Hopf.spin s q)).1
    simp only [spinValue,average,eq]
  · have eq (s : ℝ) : dt S (0,s) = b (Hopf.spin s q) := (hj (Hopf.spin s q)).2
    have ha : average (dt S) 0 = spinValue b q := by simp only [spinValue,average,eq]
    rw [← ha]
    exact hs.derivative

theorem right_base (q : Label) :
    spinValue (fun p => base End8.plus (P0 p)) q = rawEndpoint End8.plus (P0 q) := by
  have he (s : ℝ) : P0 (Hopf.spin s q) = Hopf.spin s (P0 q) := by
    rw [P0,P0,← Hopf.spin_add,add_comm,Hopf.spin_add]
  simp only [spinValue,he]
  rfl

/-- Both endpoint jets are evaluated in inward coordinates. The extension
past the right endpoint uses the reflected variable, giving the minus sign
in the last derivative. -/
theorem boundary_with_mean (hi : RegularField H)
    (hl : Jet H (base End8.minus) rawSlopeLeft)
    (hr : Jet (fun t q => H (Real.pi-t) q)
      (fun q => base End8.plus (P0 q)) rawSlopeRight) (q : Label) :
    ∃ D : ℝ → ℝ, (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
      (∀ t, regular t → D t = spinMean H q t) ∧
      (∀ t, regular t → deriv (deriv D) t =
        (∫ s in (0:ℝ)..2*Real.pi, Geo.T (Geo.T H) t (Hopf.spin s q)) / (2*Real.pi)) ∧
      D 0 = rawEndpoint End8.minus q ∧ D Real.pi = rawEndpoint End8.plus (P0 q) ∧
      deriv D 0 = rawMeanSlope q .minus ∧ deriv D Real.pi = rawMeanSlope q .plus := by
  obtain ⟨L,hL,eL,zL,dL⟩ := hl.extension q
  obtain ⟨R,hR,eR,zR,dR⟩ := hr.extension q
  let D := fun t => if t ≤ 0 then L t else if t < Real.pi then spinMean H q t else R (Real.pi-t)
  let r := fun t => Real.pi-t
  have hr0 : r Real.pi = 0 := sub_self _
  have dr : HasDerivAt r (-1) Real.pi := (hasDerivAt_id' _).const_sub _
  have leq : D =ᶠ[𝓝 0] L := by
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eL
    filter_upwards [Iio_mem_nhds Real.pi_pos,Iio_mem_nhds (show 0 < u from hu)] with t hπ ht
    by_cases h : t ≤ 0
    · exact if_pos h
    · simp only [D,if_neg h,if_pos (show t < Real.pi from hπ)]
      exact (show L t = spinMean H q t from he ⟨not_le.mp h,ht⟩).symm
  have req : D =ᶠ[𝓝 Real.pi] R ∘ r := by
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eR
    have hu' : 0 < u := hu
    filter_upwards [Ioi_mem_nhds Real.pi_pos,Ioi_mem_nhds
      (show Real.pi-u < Real.pi by linarith)] with t ht ht'
    simp only [D,if_neg (not_le.mpr (show 0 < t from ht))]
    by_cases h : t < Real.pi
    · rw [if_pos h]
      have eq : R (Real.pi-t) = spinMean (fun t q => H (Real.pi-t) q) q (Real.pi-t) :=
        he ⟨sub_pos.mpr h,by linarith [show Real.pi-u < t from ht']⟩
      simpa only [Function.comp_apply,r,spinMean,average,restrict,sub_sub_cancel] using eq.symm
    · exact if_neg h
  have mid (t : ℝ) (ht : regular t) : D =ᶠ[𝓝 t] spinMean H q := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    simp only [D,if_neg (not_le.mpr hu.1),if_pos hu.2]

  refine ⟨D,?_,fun t ht => (mid t ht).self_of_nhds,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with hz | hz
    · subst t; exact hL.congr_of_eventuallyEq leq
    rcases ht.2.eq_or_lt with hp | hp
    · subst t
      have hR' : ContDiffAt ℝ 2 R (r Real.pi) := by rw [hr0]; exact hR
      exact (hR'.comp (f:=r) Real.pi (by unfold r; fun_prop)).congr_of_eventuallyEq req
    exact (regular_joint hi q ⟨hz,hp⟩).smooth.congr_of_eventuallyEq (mid t ⟨hz,hp⟩)
  · intro t ht
    rw [(mid t ht).deriv.deriv_eq]
    exact (regular_joint hi q ht).second
  · exact leq.self_of_nhds.trans zL
  · rw [req.self_of_nhds,Function.comp_apply,hr0,zR,right_base]
  · exact leq.deriv_eq.trans dL.deriv
  · rw [req.deriv_eq,(dR.comp_of_eq Real.pi dr hr0.symm).deriv,mul_neg_one]
    change -((∫ s in (0:ℝ)..2*Real.pi, rawSlopeRight (Hopf.spin s q))/(2*Real.pi)) = _
    rw [rawMeanSlope,neg_div]

theorem lieKK_boundary {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (q : Label) :
    ∃ D : ℝ → ℝ, (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
      (∀ t, regular t → deriv (deriv D) t =
        (∫ s in (0:ℝ)..2*Real.pi, Geo.T (Geo.T (Geo.lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) ∧
      D 0 = rawEndpoint End8.minus q ∧ D Real.pi = rawEndpoint End8.plus (P0 q) ∧
      deriv D 0 = rawMeanSlope q .minus ∧ deriv D Real.pi = rawMeanSlope q .plus :=
  by
    obtain ⟨D,hD,_,hT,he⟩ :=
      boundary_with_mean (Geo.lieKK_regular δ) (lieKK_left_jet hδ hd) (lieKK_right_jet hδ hd) q
    exact ⟨D,hD,hT,he⟩

end Twisted.Boundary5

/-! The matched density is bounded on the open cylinder for every label.
The small-width estimates apply to the fixed width because the collar
values coincide on an open neighborhood of each endpoint. -/
namespace Twisted.Geo
open First9 PolarCalculation Kernel9 Filter Topology

variable {f : FieldOnCylinder} {δ t : ℝ}

theorem regular_continuous (hf : RegularField f) {z : ℝ × Label} (hz : regular z.1) :
    ContinuousAt (Function.uncurry f) z := by
  obtain ⟨F,hF,ef⟩ := hf
  have h : Continuous (fun p : ℝ × Label => (p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply ((hF (z.1,z.2.val) hz).continuousAt.comp (f:=fun p : ℝ × Label => (p.1,p.2.val))
    h.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hz.1 hz.2)] with x hx
  exact (ef x.1 x.2 hx).symm

theorem radial_collars {ε L R : ℝ} (hf : RegularField f) (hε : 0 < ε)
    (hl : ∀ t, regular t → t < ε → ∀ q, |f t q| ≤ L)
    (hr : ∀ t, regular t → Real.pi - t < ε → ∀ q, |f t q| ≤ R) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |f t q| ≤ C := by
  letI : CompactSpace Label := compact_labels
  have hc : ContinuousOn (Function.uncurry f)
      ((Set.Icc ε (Real.pi - ε)) ×ˢ (Set.univ : Set Label)) := by
    intro p hp
    exact (regular_continuous hf ⟨lt_of_lt_of_le hε hp.1.1,
      lt_of_le_of_lt hp.1.2 (sub_lt_self _ hε)⟩).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max D (max L R),?_⟩
  intro t ht q
  by_cases h : t < ε
  · exact (hl t ht h q).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases k : Real.pi-t < ε
  · exact (hr t ht k q).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq := hD (t,q) ⟨⟨le_of_not_gt h,by change t ≤ Real.pi-ε; linarith⟩,Set.mem_univ _⟩
  rw [Real.norm_eq_abs] at hq
  exact hq.trans (le_max_left _ _)

private theorem germ {η : ℝ} (h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff η u) (q : Label) :
    matchedDensity δ q 0 t = matchedDensity η q 0 t := by
  apply spinQ_congr
  · filter_upwards [h] with x hx
    intro s
    simp only [u,coeffs,Coeffs.ofMixed,ki,hx]
  · filter_upwards [h] with x hx
    intro s
    simp only [v,coeffs,Coeffs.ofMixed,kj,hx]

theorem matched_bound (hδ : 0 < δ) (_hd : δ < 1/4) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |matchedDensity δ q 0 t| ≤ C := by
  obtain ⟨L,ε,_,hε,hleft⟩ := fits_left.small
  obtain ⟨R,η,_,hη,hright⟩ := fits_right.small
  obtain ⟨d,hd,hle⟩ := exists_between (lt_min hδ (lt_min hε hη))
  obtain ⟨ha,hb,hc⟩ : d < δ ∧ d < ε ∧ d < η := by simpa only [lt_min_iff] using hle
  have hz : (0:ℝ) ∈ Rescale9.angles := ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  refine radial_collars (L:=L) (R:=R) (matched_regular δ) hd ?_ ?_
  · intro t ht hl q
    have h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff d u := by
      filter_upwards [Iio_mem_nhds hl] with u hu
      exact (cut_left hδ (le_trans (le_of_lt hu) ha.le)).trans (cut_left hd (le_of_lt hu)).symm
    rw [germ h q]
    exact hleft d hd hb q 0 hz t ht.1 (by linarith)
  · intro t ht hr q
    have h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff d u := by
      filter_upwards [Ioi_mem_nhds (show Real.pi-d < t by linarith)] with u hu
      have hh : Real.pi-u ≤ d := by linarith [show Real.pi-d < u from hu]
      exact (cut_right hδ (le_trans hh ha.le)).trans (cut_right hd hh).symm
    rw [germ h q]
    have hh := reflected_regular ht
    have h' := hright d hd hc q 0 hz (Real.pi-t) hh.1 (by linarith)
    have hh2 : regular (Real.pi-t) := hh
    rw [spinQ_mirror (u d q) (v d q) 0 hh2,neg_zero,sub_sub_cancel] at h'
    exact h'

end Twisted.Geo

/-! Endpoint regularity for the TT and TK entries of the second-order Lie correction.
On either collar the first flat equation eliminates the radial derivative of b.
The transverse equations eliminate the radial derivatives of c and d.
The collapsing denominator then cancels against the quadratic vanishing of S. -/
namespace Twisted.Boundary5
open Kernel9 Gauge9 Geo First9
open End8 (minus plus Hm)
open Topology Filter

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

private theorem near_both : ∀ᶠ r in 𝓝[>] (0:ℝ), regular r ∧ r < 1/4 :=
  Factor9.near_regular.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))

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
  have he : f₁sq t = t^2*(1+t^2*L) := by rw [h₁]; poly_close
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
      r^3*(-RuRight r (L r) (M r) (N r) (O r) q) := by rw [hu]; poly_close
  rw [tk_expand (reflected_regular hr) (.inr ht),hv,Reflected.kk_right hl,hi,hj,
    zero_sub,zero_add,hI,hJ,f₂sq_reflect,show f₁sq (Real.pi-r) = f₂sq r by rfl,
    add_right_comm]
  exact normalizeTK hr.1 h₁ h₂ _ _ _ _ _ _ _ _ _

end Twisted.Boundary5

/-!
The differentiated gauge correction stays bounded at both ends of the
open cylinder. A finite amount of ambient regularity suffices. Compactness
of the label space makes the neighborhoods uniform before differentiation.
-/
namespace Twisted.Geo
open Kernel9 Boundary5 Filter Topology

variable {f : FieldOnCylinder} {δ : ℝ}

private def extension (n : ℕ) (F : FieldOnCylinder) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ n G (0,x)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = F t q

private def rev (F : FieldOnCylinder) : FieldOnCylinder := fun r => F (Real.pi-r)

namespace extension
variable {n : ℕ}

private theorem uniform (P : ℝ → Label → Prop)
    (h : ∀ q : Label, ∀ᶠ z : ℝ × Label in 𝓝 ((0:ℝ),q), P z.1 z.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, P t q := by
  letI : CompactSpace Label := compact_labels
  have hs : ({(0:ℝ)} : Set ℝ) ×ˢ (Set.univ : Set Label) ⊆
      interior {z : ℝ × Label | P z.1 z.2} := by
    rintro ⟨t,q⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h q)
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hu (Set.mem_singleton 0)))] with t ht
  intro q
  have hx := interior_subset (hsub (show (t,q) ∈ U ×ˢ V from ⟨ht,hv (Set.mem_univ q)⟩))
  exact hx

private theorem lift_cont : Continuous (fun z : ℝ × Label => (z.1,z.2.val)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

private theorem eventually_diff {G : ℝ × Atlas.X → ℝ}
    (h : ∀ x, ContDiffAt ℝ n G (0,x)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, ContDiffAt ℝ n G (t,q.val) := by
  apply uniform
  intro q
  exact (lift_cont.continuousAt (x:=(0,q))).eventually ((h q.val).eventually (by simp))

private theorem radial (hf : extension (n+1) f) : extension n (T f) := by
  obtain ⟨G,hG,eg⟩ := hf
  refine ⟨fun z => fderiv ℝ G z (1,0),
    fun x => ((hG x).fderiv_right (m:=n) (by simp)).clm_apply contDiffAt_const,?_⟩
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eg
  filter_upwards [eventually_diff hG, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < ε from hε))] with t ht ht0 htε
  intro q
  have hc := (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)
  have hd := ((ht q).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  have he : (fun u => G (u,q.val)) =ᶠ[𝓝 t] (fun u => f u q) := by
    filter_upwards [Ioo_mem_nhds (show 0 < t from ht0) (show t < ε from htε)] with u hu using
      hs hu q
  exact hd.deriv.symm.trans he.deriv_eq

private theorem angular (hf : extension (n+1) f) : extension n (X f) := by
  obtain ⟨G,hG,eg⟩ := hf
  refine ⟨fun p => fderiv ℝ G p (0,Hopf.generator p.2),
    fun x => ((hG x).fderiv_right (m:=n) (by simp)).clm_apply
      (contDiffAt_const.prodMk ((Hopf.generator_smooth n).comp contDiff_snd).contDiffAt),?_⟩
  filter_upwards [eventually_diff hG,eg] with t ht he
  intro q
  have hc := (hasDerivAt_const (0:ℝ) t).prodMk (Hopf.spin_hasDerivAt q 0)
  have hd := ((ht (Hopf.spin 0 q)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  simpa only [X,Gauge9.K,along,Function.comp_def,he,Hopf.spin_zero] using hd.deriv.symm

private theorem radial_rev (hf : extension (n+1) (rev f)) : extension n (rev (T f)) := by
  obtain ⟨G,hG,eg⟩ := hf.radial
  refine ⟨-G,fun x => (hG x).neg,?_⟩
  filter_upwards [eg] with t ht
  intro q
  change -G (t,q.val) = T f (Real.pi-t) q
  rw [ht]
  exact (congrArg Neg.neg (deriv_comp_const_sub (fun r => f r q) Real.pi t)).trans (neg_neg _)

private theorem angular_rev (hf : extension (n+1) (rev f)) : extension n (rev (X f)) :=
  hf.angular

private theorem bounded (hf : extension 0 f) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → ∀ q, |f t q| ≤ C := by
  letI : CompactSpace Label := compact_labels
  obtain ⟨G,hG,eg⟩ := hf
  have hc : Continuous (fun q : Label => G (0,q.val)) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (hG q.val).continuousAt.comp (f:=fun p : Label => (0,p.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, |G (t,q.val)| < B+1 := by
    apply uniform
    intro q
    have hb : |G (0,q.val)| ≤ B := by simpa using hB q (Set.mem_univ q)
    have he := (hG q.val).continuousAt.comp (f:=fun z : ℝ × Label => (z.1,z.2.val))
      (lift_cont.continuousAt (x:=(0,q)))
    exact he.abs.eventually (Iio_mem_nhds (show |G (0,q.val)| < B+1 by linarith))
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eg.and hv)
  refine ⟨B+1,ε,hε,?_⟩
  intro t ht hu q
  obtain ⟨e,hb⟩ := h (show t ∈ Set.Ioo 0 ε from ⟨ht,hu⟩)
  rw [← e q]
  exact (hb q).le

private theorem bound (hf : RegularField f) (hl : extension 0 f) (hr : extension 0 (rev f)) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |f t q| ≤ C := by
  obtain ⟨L,ε,hε,hL⟩ := hl.bounded
  obtain ⟨R,η,hη,hR⟩ := hr.bounded
  refine radial_collars (L:=L) (R:=R) hf (lt_min hε hη) ?_ ?_
  · intro t ht hu
    exact hL t ht.1 (lt_min_iff.mp hu).1
  · intro t ht hu
    simpa only [rev,sub_sub_cancel] using
      hR (Real.pi-t) (sub_pos.mpr ht.2) (lt_min_iff.mp hu).2

end extension

theorem gaugeQ_regular (δ : ℝ) : RegularField (gaugeQ δ) :=
  (matched_regular δ).sub ((((lieTK_regular δ).radial_deriv.alongK.sub
    ((lieKK_regular δ).radial_deriv.radial_deriv.div_const 2)).sub
      (lieTT_regular.alongK.alongK.div_const 2)).div_const 2)

private theorem correction_bound (a b c d A B C D : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a - (b - c/2 - d/2)/2| ≤ A + (B + C/2 + D/2)/2 := by
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hb ?_)) ?_)) (by norm_num)
  · simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
      (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2))
  · simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
      (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2))

theorem gaugeQ_open (hδ : 0 < δ) (hd : δ < 1/4) : ∃ C, OpenRadial (gaugeQ δ) C := by
  have hTKL : extension 2 (lieTK δ) := lieTK_left hδ hd
  have hTKR : extension 2 (rev (lieTK δ)) := lieTK_right hδ hd
  have hKKL : extension 2 (lieKK δ) := by
    obtain ⟨G,hG,eG,_⟩ := lieKK_left_jet hδ hd
    exact ⟨G,hG,eG⟩
  have hKKR : extension 2 (rev (lieKK δ)) := by
    obtain ⟨G,hG,eG,_⟩ := lieKK_right_jet hδ hd
    exact ⟨G,hG,eG⟩
  have hTTL : extension 2 lieTT := lieTT_left
  have hTTR : extension 2 (rev lieTT) := lieTT_right
  obtain ⟨A,hA⟩ := matched_bound hδ hd
  obtain ⟨B,hB⟩ := extension.bound (f:=X (T (lieTK δ)))
    (lieTK_regular δ).radial_deriv.alongK hTKL.radial.angular hTKR.radial_rev.angular_rev
  obtain ⟨C,hC⟩ := extension.bound (f:=T (T (lieKK δ)))
    (lieKK_regular δ).radial_deriv.radial_deriv hKKL.radial.radial hKKR.radial_rev.radial_rev
  obtain ⟨D,hD⟩ := extension.bound (f:=X (X lieTT))
    lieTT_regular.alongK.alongK hTTL.angular.angular hTTR.angular_rev.angular_rev
  refine ⟨A + (B + C/2 + D/2)/2,?_,?_,?_⟩
  · intro t ht q
    exact correction_bound _ _ _ _ _ _ _ _ (hA t ht q) (hB t ht q) (hC t ht q) (hD t ht q)
  · intro q t ht
    exact ((regular_continuous (z:=(t,q)) (gaugeQ_regular δ) ht).comp
      (f:=fun s => (s,q)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · intro t ht
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (regular_continuous (z:=(t,q)) (gaugeQ_regular δ) ht).comp
      (f:=fun x => (t,x)) (continuousAt_const.prodMk continuousAt_id)

end Twisted.Geo

/-! The ungauged period means on all three special levels. -/
namespace Twisted.Geo
open First9 PolarCalculation

variable {δ : ℝ}

theorem geomQ_open (hδ : 0 < δ) (hd : δ < 1/4) :
    ∃ C, OpenRadial (geomQ δ) C := by
  obtain ⟨C,hC⟩ := gaugeQ_open hδ hd
  refine ⟨C,?_,?_,?_⟩
  · intro t ht q
    rw [geomQ_gauge δ ht]
    exact hC.bound t ht q
  · intro q
    exact (hC.radial q).congr (fun _ ht => geomQ_gauge δ ht q)
  · intro t ht
    rw [show geomQ δ t = gaugeQ δ t from funext (geomQ_gauge δ ht)]
    exact hC.transverse t ht

theorem geomQ_average (δ : ℝ) (q : Label) (t : ℝ) (ht : regular t) :
    (∫ s in (0:ℝ)..2*Real.pi, geomQ δ t (Hopf.spin s q)) / (2*Real.pi) =
      (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
      ((∫ s in (0:ℝ)..2*Real.pi, T (T (lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) / 4 :=
  average (δ:=δ) (Q:=geomQ δ) (fun _ p h => geomQ_gauge δ h p) q t ht

def geomMean (δ : ℝ) (q : Label) (i : Side) :=
  (∫ s in (0:ℝ)..(2 * Real.pi), moment i (geomQ δ) (Hopf.spin s q)) / (2 * Real.pi)

/-- The fields b, h₁ and Q participate in the reference comparison.
We also set the background to the regular round cylinder. -/
def reference (d : Data) (δ : ℝ) : Data :=
  { d with g := roundCylinder, b := Relabel.cylinder, h₁ := h₁ δ, Q := geomQ δ }

/-- Only used to apply the existing Fubini theorem. Its only projections
used in periodMean are the flow and Q. -/
private def integrationData (δ : ℝ) : Data where
  b := Relabel.cylinder
  g := roundCylinder
  h₁ := h₁ δ
  kBand := 0
  Q := geomQ δ
  scale := 0
  F := 0
  cut := 0
  β := 0
  δ := 1/8
  δpos := by norm_num
  δsmall := by norm_num

theorem mean_eq (hδ : 0 < δ) (hd : δ < 1/4) (q : Label) (i : Side) :
    geomMean δ q i = gaugeMoment (h₁ δ) q i := by
  obtain ⟨C,hQ⟩ := geomQ_open hδ hd
  obtain ⟨D',hD,he,h₀,hπ,hl,hr⟩ := Boundary5.lieKK_boundary hδ hd q
  rw [gaugeMoment_eq]
  apply periodMean_eq_total_raw (d:=integrationData δ) (δ:=δ) (q:=q) (C:=C)
    hQ rfl hD _ h₀ hπ hl hr
  intro t ht
  rw [he t ht]
  exact geomQ_average δ q t ht

theorem mean_both (q : Label) (hq : special q) :
    1/2 < geomMean width q .minus ∧ 1/2 < geomMean width q .plus := by
  rw [mean_eq width_spec.1 width_spec.2.1,mean_eq width_spec.1 width_spec.2.1]
  exact both q hq

end Twisted.Geo

/-! The Gram determinant for a graph over the flat plane.  The tilt
coordinates are measured in the orthonormal background frame. -/
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

def planeX (t s ξ₁ ξ₂ : ℝ) : Idx → ℝ := ![1,0,s*(ξ₁/f₁ t),s*(ξ₂/f₂ t)]
def planeY (t s η₁ η₂ : ℝ) : Idx → ℝ := ![0,1,s*(η₁/f₁ t),s*(η₂/f₂ t)]

variable {t : ℝ} (ht : regular t) (q : Label)

def graphPair (g : Form) (x y : Idx → ℝ) : ℝ :=
  ∑ i, ∑ j, atMat ht q g i j * x i * y j

def graphGram (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  let x := planeX t s ξ₁ ξ₂
  let y := planeY t s η₁ η₂
  graphPair ht q g x x * graphPair ht q g y y -
    graphPair ht q g x y * graphPair ht q g y x

theorem graphPair_cont (v : Form) (x y : ℝ → Idx → ℝ)
    (hx : ∀ i, ContinuousAt (fun s => x s i) 0)
    (hy : ∀ i, ContinuousAt (fun s => y s i) 0) :
    ContinuousAt (fun s => graphPair ht q (family v s) (x s) (y s)) 0 := by
  have h (i j : Idx) : ContinuousAt (fun s => atMat ht q (family v s) i j) 0 := by
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop
  simp only [graphPair,Fin.sum_univ_four]
  repeat' first | apply ContinuousAt.add | exact ((h _ _).mul (hx _)).mul (hy _)

theorem gram_zero (ξ₁ ξ₂ η₁ η₂ : ℝ) : graphGram ht q back 0 ξ₁ ξ₂ η₁ η₂ = 1 := by
  simp [graphGram,graphPair,planeX,planeY,Fin.sum_univ_four,atMat,back]

theorem gram_limit (v : Form) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ => graphGram ht q (family v s) s ξ₁ ξ₂ η₁ η₂)
      (𝓝[≠] 0) (𝓝 1) := by
  let x := fun s => planeX t s ξ₁ ξ₂
  let y := fun s => planeY t s η₁ η₂
  have hx : ∀ i, ContinuousAt (fun s => x s i) 0 := by
    intro i
    fin_cases i <;> simp [x,planeX] <;> fun_prop
  have hy : ∀ i, ContinuousAt (fun s => y s i) 0 := by
    intro i
    fin_cases i <;> simp [y,planeY] <;> fun_prop
  have h : ContinuousAt (fun s => graphGram ht q (family v s) s ξ₁ ξ₂ η₁ η₂) 0 :=
    ((graphPair_cont ht q v x x hx hx).mul (graphPair_cont ht q v y y hy hy)).sub
      ((graphPair_cont ht q v x y hx hy).mul (graphPair_cont ht q v y x hy hx))
  simpa only [family_zero,gram_zero] using h.tendsto.mono_left (nhdsWithin_le_nhds
    (s := {0}ᶜ))

end Twisted.Geo.Koszul

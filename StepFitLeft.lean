import StepLeft
import StepFactor
import StepFieldSmooth
import StepRescale

/-! The transition annulus has two independent smooth variables, the
inward distance t and the width ratio z. Only on evaluation is z set to t/δ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Rescale9
open Filter Topology First9
open scoped ContDiff

/-- A joint ambient representative, valid for every width. -/
def Extends (u : Family) : Prop :=
  ∃ F : E → ℝ, Good F ∧ ∀ δ q s t, atWidth F δ q s t = u δ q s t

namespace Extends

theorem angle {a : Label → ℝ} (h : Kernel9.SmoothLabel a) (k : ℝ) :
    Extends (fun _ q s _ => orbit a k q s) := by
  obtain ⟨f,hf,he⟩ := h
  let F : E → ℝ := fun p => f (Hopf.rotate (k*p.1) p.2.2.2)
  have hs : ContDiff ℝ 2 F :=
    (hf 2).comp ((Hopf.rotate_smooth 2).comp
      (f:=fun p : E => (k*p.1,p.2.2.2)) (by fun_prop))
  exact ⟨F,Eventually.of_forall (fun _ _ _ _ => hs.contDiffAt),
    fun _ q s _ => he (Hopf.spin (k*s) q)⟩

theorem radial {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    Extends (fun _ _ _ t => f t) := by
  refine ⟨fun p => f p.2.1,?_,fun _ _ _ _ => rfl⟩
  have h₂ : ContDiffAt ℝ 2 f 0 := contDiffAt_infty.mp h 2
  filter_upwards [h₂.eventually (by norm_num)] with t ht
  intro s z x
  exact ht.comp (s,t,z,x) (f := fun p : E => p.2.1) (by fun_prop)

theorem negative {f : Family} (h : Extends f) :
    Extends (fun δ q s t => -f δ q s t) := by
  obtain ⟨F,hF,eF⟩ := h
  refine ⟨fun p => -F p,?_,fun δ q s t => congrArg Neg.neg (eF δ q s t)⟩
  filter_upwards [hF] with t ht
  exact fun s z x => (ht s z x).neg

theorem quad {l n o d e w : Family} (hl : Extends l) (hn : Extends n) (ho : Extends o)
    (hd : Extends d) (he : Extends e) (hw : Extends w) :
    Extends (fun δ q s t => quadCoeff t (l δ q s t) (n δ q s t) (o δ q s t)
      (d δ q s t) (e δ q s t) (w δ q s t)) := by
  obtain ⟨L,hL,eL⟩ := hl
  obtain ⟨N,hN,eN⟩ := hn
  obtain ⟨O,hO,eO⟩ := ho
  obtain ⟨D,hD,eD⟩ := hd
  obtain ⟨E',hE,eE⟩ := he
  obtain ⟨W,hW,eW⟩ := hw
  refine ⟨fun p => quadCoeff p.2.1 (L p) (N p) (O p) (D p) (E' p) (W p),?_,?_⟩
  · filter_upwards [hL,hN,hO,hD,hE,hW] with t h₁ h₂ h₃ h₄ h₅ h₆
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    specialize h₄ s z x
    specialize h₅ s z x
    specialize h₆ s z x
    unfold quadCoeff
    fun_prop
  · intro δ q s t
    simp only [← eL,← eN,← eO,← eD,← eE,← eW]
    rfl

theorem lin {m n o b h c : Family} (hm : Extends m) (hn : Extends n) (ho : Extends o)
    (hb : Extends b) (hh : Extends h) (hc : Extends c) :
    Extends (fun δ q s t => linCoeff t (m δ q s t) (n δ q s t) (o δ q s t)
      (b δ q s t) (h δ q s t) (c δ q s t)) := by
  obtain ⟨M,hM,eM⟩ := hm
  obtain ⟨N,hN,eN⟩ := hn
  obtain ⟨O,hO,eO⟩ := ho
  obtain ⟨B,hB,eB⟩ := hb
  obtain ⟨H,hH,eH⟩ := hh
  obtain ⟨C,hC,eC⟩ := hc
  refine ⟨fun p => linCoeff p.2.1 (M p) (N p) (O p) (B p) (H p) (C p),?_,?_⟩
  · filter_upwards [hM,hN,hO,hB,hH,hC] with t h₁ h₂ h₃ h₄ h₅ h₆
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    specialize h₄ s z x
    specialize h₅ s z x
    specialize h₆ s z x
    unfold linCoeff
    fun_prop
  · intro δ q s t
    simp only [← eM,← eN,← eO,← eB,← eH,← eC]
    rfl

theorem blend {f g h : Family} (hf : Extends f) (hg : Extends g) (hh : Extends h) :
    Extends (fun δ q s t => (1-Real.smoothTransition (t/δ-1))*f δ q s t +
      Real.smoothTransition (t/δ-1) * (2*g δ q s t*h δ q s t)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  obtain ⟨H,hH,eH⟩ := hh
  let c : E → ℝ := fun p => Real.smoothTransition (p.2.2.1-1)
  have hc : ContDiff ℝ 2 c :=
    Real.smoothTransition.contDiff.comp (f:=fun p : E => p.2.2.1-1) (by fun_prop)
  refine ⟨fun p => (1-c p)*F p + c p*(2*G p*H p),?_,?_⟩
  · filter_upwards [hF,hG,hH] with t h₁ h₂ h₃
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    fun_prop
  · intro δ q s t
    simp only [← eF,← eG,← eH]
    rfl

end Extends
end Twisted.Rescale9

namespace Twisted.First9
open Filter Topology Factor9 Rescale9 PolarCalculation Kernel9 Gauge9
open scoped ContDiff

theorem cutoff_left_ratio {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (hl : t < 1/4) :
    cutoff δ t = Real.smoothTransition (t/δ-1) := by
  have hr : 2 ≤ (Real.pi-t)/δ := (le_div_iff₀ hδ).mpr (by linarith [Real.pi_gt_three])
  rw [cutoff,Real.smoothTransition.one_of_one_le
    (show 1 ≤ (Real.pi-t)/δ-1 by linarith),mul_one]

theorem fits_left : Rescale9.Fits u v := by
  obtain ⟨L,hL,eL⟩ := f₁sq_factor
  obtain ⟨M,hM,eM⟩ := f₂sq_factor
  obtain ⟨N,hN,eN⟩ := G₁_factor
  obtain ⟨O,hO,eO⟩ := G₂_factor
  obtain ⟨U,hU,eU⟩ := targetW_factor
  obtain ⟨V,hV,eV⟩ := targetW_reflected_factor
  have hu := Extends.quad (Extends.radial hL) (Extends.radial hN) (Extends.radial hO)
    (Extends.angle A_minus_smooth.alongI.alongK 1)
    (Extends.angle A_minus_smooth.alongJ 1)
    (Extends.angle (y₁_smooth.const_mul (18/5)) 1)
  have hv := Extends.lin (Extends.radial hM) (Extends.radial hN) (Extends.radial hO)
    (Extends.angle A_minus_smooth.alongJ.alongK 1)
    (Extends.angle A_minus_smooth.alongI 1)
    (Extends.angle (c₀_smooth y₁_smooth) 1)
  obtain ⟨F,hF,eF⟩ := hu.blend (Extends.radial hU) (Extends.angle y₁_smooth 1)
  obtain ⟨G,hG,eG⟩ := hv.blend (Extends.radial hV) (Extends.angle y₂_smooth 1)
  refine ⟨_,_,1,F,G,y₁_smooth.const_mul (-18/5),y₂_smooth.const_mul 2,hF,hG,?_⟩
  filter_upwards [eL,eM,eN,eO,eU,eV,near_regular,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with t hl hm hn ho hU' hV' ht hsmall
  have hs : t < 1/4 := hsmall
  intro δ hδ hd q s
  obtain ⟨ha,hb⟩ := left_expansion ht.1 hs hl hm hn ho (Hopf.spin s q)
  obtain ⟨hm',hp',_⟩ := left_profiles hs
  have hr : targetW (Real.pi-t) = -(t + t^3*V t) := by linarith only [hV']
  constructor
  · simp only [u,coeffs,Coeffs.ofMixed,ki,cutoff_left_ratio hδ hd hs,hp',
      w₁,hU',leftW₁,eF,orbit,one_mul]
    unfold Ru at ha
    linear_combination (1-Real.smoothTransition (t/δ-1))*ha
  · simp only [v,coeffs,Coeffs.ofMixed,kj,cutoff_left_ratio hδ hd hs,hm',
      w₂,reflected,hr,leftW₂,eG,orbit,one_mul]
    unfold Rv at hb
    linear_combination (1-Real.smoothTransition (t/δ-1))*hb

end Twisted.First9
end

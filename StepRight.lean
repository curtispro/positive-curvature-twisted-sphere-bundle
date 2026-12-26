import Section4
import StepMetricJet

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 850000

/-!
# Right collar in reflected coordinates

For inward distance r the angular speed is −K. The other two directions
of the inward frame are J and I. Right translation by exp(kπ/4) sends J
to I and I to −J. These two sign changes are essential in the linear term.
-/
namespace Twisted.First9
open Kernel9 Gauge9
open End8 (minus plus Hm Hp)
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
    Hopf.spin,Hopf.rotate,Real.cos_pi_div_four,Real.sin_pi_div_four] <;> poly_close

theorem P_spinJ (t : ℝ) (q : Label) :
    P (spinJ t q) = End8.spinI t (P q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [P,End8.spinI,End8.rotateI,spinJ,rotateJ,
    Hopf.spin,Hopf.rotate,Real.cos_pi_div_four,Real.sin_pi_div_four] <;> poly_close

theorem P_spinK (t : ℝ) (q : Label) :
    P (Hopf.spin t q) = Hopf.spin t (P q) := by rw [P,P,← Hopf.spin_add,add_comm,Hopf.spin_add]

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
    poly_close
  have hc : c minus Fp y₁ y₂ (Real.pi-r) = fun p => G₂ r * J (A plus) (P p) := by
    funext p
    rw [c_right _ _ _ _ ht,sub_sub_cancel,I_R]
  have hd : d minus Fp y₁ y₂ (Real.pi-r) =
      fun p => -G₁ r * I (A plus) (P p) + dπ y₂ p := by
    funext p
    rw [d_right _ _ _ _ ht,sub_sub_cancel,J_R]
    poly_close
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
  constructor <;> poly_close

end Twisted.First9

/-!
# Smooth rescaled remainders in the reflected collar

The rescaled coordinate z = r/δ is independent of r in the ambient
extensions. The matching takes place between fields whose leading terms
already agree. Thus the cutoff acts only on the two cubic remainders.
-/
namespace Twisted.First9

open Filter Topology Kernel9 PolarCalculation
open Gauge9 (A K I J dπ)
open End8 (plus)
open Rescale9 (Fits E Good orbit atWidth)

namespace Right

def lift (f : Atlas.X → ℝ) (p : E) := f (Hopf.rotate (-p.1) p.2.2.2)
def blend (p : E) := Real.smoothTransition (p.2.2.1-1)

theorem lift_smooth {f : Atlas.X → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (lift f) :=
  hf.comp ((Hopf.rotate_smooth 2).comp (f := fun p : E => (-p.1,p.2.2.2)) (by fun_prop))

theorem blend_smooth : ContDiff ℝ 2 blend :=
  (contDiff_infty.mp Real.smoothTransition.contDiff 2).comp
    (f := fun p : E => p.2.2.1-1) (by fun_prop)

def F (L N O U : ℝ → ℝ) (D H Y : Atlas.X → ℝ) (p : E) :=
  let t := p.2.1
  (1-blend p) * (-quadCoeff t (L t) (N t) (O t) (lift D p) (lift H p) (-18/5 * lift Y p)) +
    blend p * (2*U t * lift Y p)

def G (M N O V : ℝ → ℝ) (B H C Y : Atlas.X → ℝ) (p : E) :=
  let t := p.2.1
  (1-blend p) * linCoeff t (M t) (N t) (O t) (lift B p) (lift H p) (lift C p) +
    blend p * (2*V t * lift Y p)

private theorem near {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s z x, ContDiffAt ℝ 2 (fun p : E => f p.2.1) (s,t,z,x) := by
  filter_upwards [(contDiffAt_infty.mp hf 2).eventually (by norm_num)] with t ht
  intro s z x
  exact ht.comp (f := fun p : E => p.2.1) (s,t,z,x) (by fun_prop)

theorem good_F {L N O U : ℝ → ℝ} {D H Y : Atlas.X → ℝ}
    (hL : ContDiffAt ℝ ∞ L 0) (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hU : ContDiffAt ℝ ∞ U 0) (hD : ContDiff ℝ 2 D) (hH : ContDiff ℝ 2 H)
    (hY : ContDiff ℝ 2 Y) : Good (F L N O U D H Y) := by
  filter_upwards [near hL,near hN,near hO,near hU] with t h₁ h₂ h₃ h₄
  intro s z x
  have a := h₁ s z x
  have b := h₂ s z x
  have c := h₃ s z x
  have d := h₄ s z x
  have e := (lift_smooth hD).contDiffAt (x := (s,t,z,x))
  have f := (lift_smooth hH).contDiffAt (x := (s,t,z,x))
  have g := (lift_smooth hY).contDiffAt (x := (s,t,z,x))
  have h := blend_smooth.contDiffAt (x := (s,t,z,x))
  have ht : ContDiffAt ℝ 2 (fun p : E => p.2.1) (s,t,z,x) := by fun_prop
  have D₁ := ((b.sub a).add (((ht.pow 2).mul a).mul b)).mul e
  have D₂ := ((((c.sub (contDiffAt_const (c := (1:ℝ)))).sub
    ((ht.pow 2).mul (a.add c))).sub (((ht.pow 4).mul a).mul c)))
  have D₃ := (ht.mul a).mul ((contDiffAt_const (c := (-18/5:ℝ))).mul g)
  have raw := (D₁.add (((contDiffAt_const (c := (2:ℝ))).mul D₂).mul f)).sub D₃
  exact (((contDiffAt_const (c := (1:ℝ))).sub h).mul raw.neg).add
    (h.mul (((contDiffAt_const (c := (2:ℝ))).mul d).mul g))

theorem good_G {M N O V : ℝ → ℝ} {B H C Y : Atlas.X → ℝ}
    (hM : ContDiffAt ℝ ∞ M 0) (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hV : ContDiffAt ℝ ∞ V 0) (hB : ContDiff ℝ 2 B) (hH : ContDiff ℝ 2 H)
    (hC : ContDiff ℝ 2 C) (hY : ContDiff ℝ 2 Y) : Good (G M N O V B H C Y) := by
  filter_upwards [near hM,near hN,near hO,near hV] with t h₁ h₂ h₃ h₄
  intro s z x
  have a := h₁ s z x
  have b := h₂ s z x
  have c := h₃ s z x
  have d := h₄ s z x
  have e := (lift_smooth hB).contDiffAt (x := (s,t,z,x))
  have f := (lift_smooth hH).contDiffAt (x := (s,t,z,x))
  have g := (lift_smooth hC).contDiffAt (x := (s,t,z,x))
  have j := (lift_smooth hY).contDiffAt (x := (s,t,z,x))
  have h := blend_smooth.contDiffAt (x := (s,t,z,x))
  have ht : ContDiffAt ℝ 2 (fun p : E => p.2.1) (s,t,z,x) := by fun_prop
  have D₁ := ((c.add ((ht.pow 2).mul a)).add (((ht.pow 4).mul a).mul c)).mul e
  have D₂ := (((contDiffAt_const (c := (2:ℝ))).mul a).mul
    ((contDiffAt_const (c := (-1:ℝ))).add ((ht.pow 2).mul b))).mul f
  have D₃ := (((contDiffAt_const (c := (2:ℝ))).mul ht).mul a).mul g
  have raw := (D₁.add D₂).sub D₃
  exact (((contDiffAt_const (c := (1:ℝ))).sub h).mul raw).add
    (h.mul (((contDiffAt_const (c := (2:ℝ))).mul d).mul j))

end Right

theorem Right.lift_at {f : Atlas.X → ℝ} {g : Label → ℝ}
    (h : ∀ q : Label, f q.val = g q) (δ : ℝ) (q : Label) (s t : ℝ) :
    Right.lift f (Rescale9.point δ q s t) = g (Hopf.spin (-s) q) :=
  h (Hopf.spin (-s) q)

theorem Right.blend_at (δ : ℝ) (q : Label) (s t : ℝ) :
    Right.blend (Rescale9.point δ q s t) = Real.smoothTransition (t/δ-1) := rfl

theorem fits_right :
    Fits (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q)) := by
  obtain ⟨L,hL,eL⟩ := Factor9.f₁sq_factor
  obtain ⟨M,hM,eM⟩ := Factor9.f₂sq_factor
  obtain ⟨N,hN,eN⟩ := Factor9.G₁_factor
  obtain ⟨O,hO,eO⟩ := Factor9.G₂_factor
  obtain ⟨U,hU,eU⟩ := Factor9.targetW_factor
  obtain ⟨V,hV,eV⟩ := Factor9.targetW_reflected_factor
  obtain ⟨D,hD,eD⟩ := A_plus_smooth.alongI.alongK.spin (Real.pi/4)
  obtain ⟨H,hH,eH⟩ := A_plus_smooth.alongJ.spin (Real.pi/4)
  obtain ⟨B,hB,eB⟩ := A_plus_smooth.alongJ.alongK.spin (Real.pi/4)
  obtain ⟨J₀,hJ,eJ⟩ := A_plus_smooth.alongI.spin (Real.pi/4)
  obtain ⟨C,hC,eC⟩ := Gauge9.dπ_smooth y₂_smooth
  obtain ⟨Y,hY,eY⟩ := y₂_smooth
  obtain ⟨Z,hZ,eZ⟩ := y₁_smooth
  refine ⟨fun p => -18/5*y₂ p, fun p => 2*y₁ p, -1,
    Right.F L N O U D H Y, Right.G M N O V B J₀ C Z, y₂_smooth.const_mul _,
    y₁_smooth.const_mul _,Right.good_F hL hN hO hU (hD 2) (hH 2) (hY 2),
    Right.good_G hM hN hO hV (hB 2) (hJ 2) (hC 2) (hZ 2),?_⟩
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [Factor9.near_regular,hr,eL,eM,eN,eO,eU,eV] with t ht hr e₁ e₂ e₃ e₄ e₅ e₆
  intro δ hδ hδ' q s
  obtain ⟨hu,hv⟩ := right_interpolation hδ hδ' hr q s
  obtain ⟨hx,hy⟩ := right_expansion ht.1 hr e₁ e₂ e₃ e₄ (Hopf.spin (-s) q)
  have he : targetW (Real.pi-t) = -(t + t^3*V t) := by linarith only [e₆]
  rw [hx] at hu
  rw [hy] at hv
  constructor
  · rw [mirror,hu]
    simp only [leftW₁,orbit,neg_one_mul,atWidth,Right.F,Right.lift_at eD,Right.lift_at eH,
      Right.lift_at eY,Right.blend_at,RuRight,w₁,e₅,P]
    simp only [Rescale9.point]
    poly_close
  · rw [mirror,hv]
    simp only [leftW₂,orbit,neg_one_mul,atWidth,Right.G,Right.lift_at eB,Right.lift_at eJ,
      Right.lift_at eC,Right.lift_at eZ,Right.blend_at,RvRight,w₂,reflected,he,P]
    simp only [Rescale9.point]
    poly_close

end Twisted.First9

/-!
# The boundary slopes before and after circle integration

The coefficient on the right is measured in the inward radial variable.
The quarter-turn and the derivative in I are taken before transport by P₀.
The reduction uses the product rule on a full circle and holds for every
label, independently of the special-circle restriction.
-/

namespace Twisted.RealMoments
open Hopf Phase Gauge9
open Kernel9 (SmoothLabel)
open End8 (minus plus)

variable {F : Label → ℝ}

theorem KK_A (hs : SmoothLabel F) (ho : Kernel9.Odd F) :
    K (K (A F)) = scaleDown F := by
  change along spin (along spin (scaleDown (Kernel9.U F))) = _
  rw [along_down,along_down,Kernel9.along_twice_U hs.continuous ho]

theorem Y_turn (hs : SmoothLabel F) (ho : Kernel9.Odd F) (q : Label) :
    8 * Spectral8.realY F q = turn F q + 2 * K (KIa F) q := by
  have hy := Y_commutator (H:=fun p => (turn F p - I F p)/4) hs ho (fun _ => rfl) q
  have hk := KKI_commutator (A_smooth hs) q
  have hi : I (K (K (A F))) = scaleDown (I F) := by
    rw [KK_A hs ho]
    exact along_down _ _
  rw [hi,scaleDown] at hk
  change 8 * Spectral8.realY F q = turn F q + 2 * K (K (I (A F))) q
  linarith only [hy,hk]

theorem onCircle_hasDerivAt (hF : SmoothLabel F) (q : Label) (s : ℝ) :
    HasDerivAt (onCircle F q) (onCircle (K F) q s) s := by
  obtain ⟨f,hf,he⟩ := hF
  have hd := ((contDiff_infty.mpr hf).differentiable (by simp)
    (spin s q).val).hasFDerivAt.comp_hasDerivAt s (spin_hasDerivAt q s)
  have heq : f ∘ (fun x : ℝ => (spin x q).val) = onCircle F q :=
    funext fun x => he (spin x q)
  rw [heq] at hd
  have hh : onCircle (K F) q s = deriv (onCircle F q) s := by
    change deriv (fun x => F (spin x (spin s q))) 0 = _
    simp_rw [← spin_add]
    simpa only [zero_add,onCircle] using deriv_comp_add_const (onCircle F q) s 0
  rw [hh]
  exact hd.differentiableAt.hasDerivAt

theorem onCircle_continuous (hF : SmoothLabel F) (q : Label) : Continuous (onCircle F q) :=
  continuous_iff_continuousAt.mpr fun s => (onCircle_hasDerivAt hF q s).continuousAt

theorem circle_product_integral {c v : Label → ℝ}
    (hc : SmoothLabel c) (hv : SmoothLabel v) (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, onCircle (K c) q s * onCircle v q s +
      onCircle c q s * onCircle (K v) q s) = 0 := by
  rw [intervalIntegral.integral_deriv_mul_eq_sub
    (fun s _ => onCircle_hasDerivAt hc q s)
    (fun s _ => onCircle_hasDerivAt hv q s)
    ((onCircle_continuous hc.alongK q).intervalIntegrable _ _)
    ((onCircle_continuous hv.alongK q).intervalIntegrable _ _)]
  have hp : spin (2*Real.pi) q = spin 0 q := by
    simpa only [zero_add] using spin_period q 0
  simp only [onCircle,hp,sub_self]

/-- V is K I A and Q is the turned input, each in common labels. -/
def rawSlope (c Q Y V : Label → ℝ) (p : Label) : ℝ :=
  c p * (Q p + 8 * Y p) - 2 * K c p * V p

theorem rawSlope_integral {c Q Y V : Label → ℝ}
    (hc : SmoothLabel c) (hy : SmoothLabel Y) (hv : SmoothLabel V)
    (h : ∀ p, 8 * Y p = Q p + 2 * K V p) (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, rawSlope c Q Y V (spin s q)) =
      16 * pairing (onCircle c q) (onCircle Y q) := by
  have hf := (onCircle_continuous hc q).mul (onCircle_continuous hy q)
  have hg := ((onCircle_continuous hc.alongK q).mul (onCircle_continuous hv q)).add
    ((onCircle_continuous hc q).mul (onCircle_continuous hv.alongK q))
  calc
    _ = ∫ s in (0:ℝ)..2*Real.pi, 16*(onCircle c q s * onCircle Y q s) -
        2*(onCircle (K c) q s * onCircle V q s + onCircle c q s * onCircle (K V) q s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [rawSlope,onCircle]
      linear_combination -c (spin s q) * h (spin s q)
    _ = _ := by
      rw [intervalIntegral.integral_sub
        ((continuous_const.mul hf).intervalIntegrable _ _)
        ((continuous_const.mul hg).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        circle_product_integral hc hv q,mul_zero,sub_zero]
      rfl

def rawSlopeLeft := rawSlope leftFinite (turn minus) y₂ (KIa minus)

def rawSlopeRight := rawSlope rightFinite (fun p => turn plus (P0 p)) y₁
  (fun p => KIa plus (P0 p))

theorem rawSlopeLeft_integral (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, rawSlopeLeft (spin s q)) =
      16 * pairing (onCircle leftFinite q) (onCircle y₂ q) :=
  rawSlope_integral (Q:=turn minus) (V:=KIa minus) leftFinite_smooth y₂_smooth
    (A_smooth First9.fm_smooth).alongI.alongK
    (Y_turn First9.fm_smooth First9.fm_odd) q

private theorem K_P0 (G : Label → ℝ) :
    K (fun p => G (P0 p)) = fun p => K G (P0 p) := by
  have he (s : ℝ) (p : Label) : P0 (spin s p) = spin s (P0 p) := by
    rw [P0,P0,← spin_add,add_comm,spin_add]
  funext p
  unfold K along
  simp_rw [he]

theorem rawSlopeRight_integral (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, rawSlopeRight (spin s q)) =
      16 * pairing (onCircle rightFinite q) (onCircle y₁ q) := by
  have hs : SmoothLabel plus := Kernel9.SmoothLabel.of_extension End8.plus_smooth
  have ho : Kernel9.Odd plus := Kernel9.odd_iff_antipodal.mpr End8.plus_odd
  apply rawSlope_integral (Q:=fun p => turn plus (P0 p))
    (V:=fun p => KIa plus (P0 p)) rightFinite_smooth y₁_smooth
    ((A_smooth hs).alongI.alongK.spin (Real.pi/4))
  intro p
  rw [K_P0]
  exact Y_turn hs ho (P0 p)

/-- The two physical slopes, oriented by increasing t. -/
def rawMeanSlope (q : Label) : Side → ℝ
  | .minus => (∫ s in (0:ℝ)..2*Real.pi, rawSlopeLeft (spin s q)) / (2*Real.pi)
  | .plus => -(∫ s in (0:ℝ)..2*Real.pi, rawSlopeRight (spin s q)) / (2*Real.pi)

/-- Substitution in the two boundary terms obtained from the unmodified
constant and linear coefficients of the gauge expansion. -/
theorem raw_edge (q : Label) :
    -rawMeanSlope q .minus / 4 +
        (rawEndpoint plus (P0 q) - rawEndpoint minus q) / (4*Real.pi) = edge q .minus ∧
    rawMeanSlope q .plus / 4 +
        (rawEndpoint minus q - rawEndpoint plus (P0 q)) / (4*Real.pi) = edge q .plus := by
  simp only [rawMeanSlope,rawSlopeLeft_integral,rawSlopeRight_integral,edge,
    equal_boundary,equal_raw_boundary,sub_self,zero_div,add_zero]
  constructor <;> poly_close

end Twisted.RealMoments

/-!
# From the spin-averaged gauge identity to the two period means

Separate continuity and a uniform bound on the open cylinder suffice for
Fubini. The weighted spin mean is integrable as a consequence, so no
integrability premise on the matched density or its derivatives is needed.
The remaining geometric inputs are the averaged identity and the three
endpoint conditions for a single scalar primitive.
-/

namespace Twisted
open MeasureTheory Filter
variable {d : Data} {C : ℝ} {D : ℝ → ℝ}

/-- The mean of the actual source along the specified flow. -/
def sourceMean (d : Data) (q : Label) (t : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, d.Q t (d.b.φ s q)) / (2*Real.pi)

private theorem orbit_integrable (hQ : OpenRadial d.Q C) (q : Label) (i : Side) :
    Integrable (fun z : ℝ × ℝ => weight i z.2 * d.Q z.2 (d.b.φ z.1 q))
      ((volume.restrict (Set.Ioo 0 (2*Real.pi))).prod
        (volume.restrict (Set.Ioo 0 Real.pi))) := by
  classical
  let S := Set.Ioo (0:ℝ) (2*Real.pi)
  let T := Set.Ioo (0:ℝ) Real.pi
  let F := fun s t => weight i t * d.Q t (d.b.φ s q)
  let G := fun s => T.piecewise (F s) (fun _ => 0)
  have hg : Measurable (Function.uncurry G) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro t
      by_cases ht : t ∈ T
      · simp only [G,Set.piecewise_eq_of_mem _ _ _ ht]
        exact continuous_const.mul (d.b.continuous_orbit_value (hQ.transverse t ht) q)
      · simp only [G,Set.piecewise_eq_of_notMem _ _ _ ht]
        exact continuous_const
    · intro s
      exact ((radial_weight_continuous i).continuousOn.mul (hQ.radial (d.b.φ s q))).measurable_piecewise
        continuous_const.continuousOn measurableSet_Ioo
  have hm : MeasurableSet (S ×ˢ T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hb : IntegrableOn (fun _ : ℝ × ℝ => C) (S ×ˢ T) (volume.prod volume) := by
    exact integrableOn_const (by
      unfold S T
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [Measure.prod_restrict]
  apply Integrable.mono' hb
  · apply hg.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hm] with z hz
    exact Set.piecewise_eq_of_mem T (F z.1) (fun _ => 0) hz.2
  · filter_upwards [ae_restrict_mem hm] with z hz
    exact hQ.weighted i (d.b.φ z.1 q) z.2 hz.2

/-- Fubini under separate continuity. Neither endpoint of the cylinder
requires prescribing any values. -/
theorem OpenRadial.periodMean_swap (hQ : OpenRadial d.Q C) (q : Label) (i : Side) :
    periodMean d i q = radialMass i (sourceMean d q) ∧
      IntervalIntegrable (fun t => weight i t * sourceMean d q t) volume 0 Real.pi := by
  let S := Set.Ioo (0:ℝ) (2*Real.pi)
  let T := Set.Ioo (0:ℝ) Real.pi
  let F := fun s t => weight i t * d.Q t (d.b.φ s q)
  have hi : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict T)) :=
    orbit_integrable hQ q i
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  have he : (fun t => weight i t * sourceMean d q t) =
      (fun t => (∫ s in S, F s t) / (2*Real.pi)) := by
    funext t
    rw [sourceMean, intervalIntegral.integral_of_le hpos, integral_Ioc_eq_integral_Ioo]
    dsimp only [F]
    rw [integral_const_mul, mul_div_assoc]
  constructor
  · rw [radialMass,he]
    simp only [periodMean, moment, intervalIntegral.integral_of_le hpos,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    change (∫ s in S, ∫ t in T, F s t) / (2*Real.pi) = _
    rw [integral_integral_swap (f := F) hi, ← integral_div]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le,he]
    exact hi.integral_prod_right.div_const (2*Real.pi)

private theorem correction_integrable (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (i : Side) :
    IntervalIntegrable (fun t => weight i t * deriv (deriv D) t / 4) volume 0 Real.pi := by
  have h₂ : ContinuousOn (deriv (deriv D)) (Set.Icc 0 Real.pi) := by
    intro t ht
    have h₁ : ContDiffAt ℝ 1 (deriv D) t :=
      ((hD t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have h₀ : ContDiffAt ℝ 0 (deriv (deriv D)) t :=
      (h₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
    exact h₀.continuousAt.continuousWithinAt
  exact (((radial_weight_continuous i).continuousOn.mul h₂).div_const 4).intervalIntegrable_of_Icc
    Real.pi_pos.le

/-- Only the averaged identity is required, almost everywhere in the radial
parameter. In particular the density itself need not extend to either pole. -/
theorem periodMean_boundary_ae (hQ : OpenRadial d.Q C) (q : Label) {A : ℝ → ℝ}
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 Real.pi),
      sourceMean d q t = A t + deriv (deriv D) t / 4) (i : Side) :
    periodMean d i q = radialMass i A +
      (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
        weightSlope i * (D Real.pi - D 0)) / 4 := by
  obtain ⟨hp,hi⟩ := hQ.periodMean_swap q i
  rw [hp, ← gauge_boundary hD i, ← sub_eq_iff_eq_add]
  unfold radialMass
  rw [← intervalIntegral.integral_sub hi (correction_integrable hD i)]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [hmean] with t ht
  rw [ht]
  poly_close

namespace First9

/-- The two finite parts of the gauge are the actual quantities occurring
in the endpoint slopes. These are normalized spin averages. -/
def leftProduct (q : Label) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, Gauge9.c₀ y₁ (Hopf.spin s q) * y₂ (Hopf.spin s q)) / (2*Real.pi)

def rightProduct (q : Label) : ℝ :=
  (∫ s in (0:ℝ)..2*Real.pi, Gauge9.dπ y₂ (Hopf.spin s q) * y₁ (Hopf.spin s q)) / (2*Real.pi)

/-- The boundary contribution is identical to the one in the Fourier
calculation for every label, including labels off the special levels. -/
theorem boundary_edge (q : Label) (hend : D Real.pi = D 0)
    (hl : deriv D 0 = 16 * leftProduct q) (hr : deriv D Real.pi = -16 * rightProduct q)
    (i : Side) :
    (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
      weightSlope i * (D Real.pi - D 0)) / 4 = RealMoments.edge q i := by
  have e₁ : leftProduct q =
      Phase.pairing (Phase.onCircle RealMoments.leftFinite q)
        (Phase.onCircle RealMoments.y₂ q) / (2*Real.pi) := rfl
  have e₂ : rightProduct q =
      Phase.pairing (Phase.onCircle RealMoments.rightFinite q)
        (Phase.onCircle RealMoments.y₁ q) / (2*Real.pi) := rfl
  cases i <;> simp [weight, Real.pi_ne_zero, hend, hl, hr, e₁, e₂, RealMoments.edge,
    RealMoments.equal_boundary] <;> poly_close

/-- The conclusion only needs agreement of averages along the given orbits.
The flow need not be identified with the round flow in this version. -/
theorem periodMean_eq_total_ae {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 Real.pi),
      sourceMean d q t = (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
        deriv (deriv D) t / 4)
    (hend : D Real.pi = D 0) (hl : deriv D 0 = 16 * leftProduct q)
    (hr : deriv D Real.pi = -16 * rightProduct q) (i : Side) :
    periodMean d i q = total δ q i := by
  rw [total, ← boundary_edge q hend hl hr]
  exact periodMean_boundary_ae hQ q hD hmean i

/-- Geometric interface on the round cylinder. -/
theorem periodMean_eq_total {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hφ : d.b.φ = Hopf.spin)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..2*Real.pi, d.Q t (Hopf.spin s q)) / (2*Real.pi) =
        (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
          deriv (deriv D) t / 4)
    (hend : D Real.pi = D 0) (hl : deriv D 0 = 16 * leftProduct q)
    (hr : deriv D Real.pi = -16 * rightProduct q) (i : Side) :
    periodMean d i q = total δ q i := by
  apply periodMean_eq_total_ae hQ hD _ hend hl hr i
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [sourceMean, hφ]
  exact hmean t ht

theorem raw_mean_slopes (q : Label) :
    RealMoments.rawMeanSlope q .minus = 16 * leftProduct q ∧
    RealMoments.rawMeanSlope q .plus = -16 * rightProduct q := by
  rw [RealMoments.rawMeanSlope, RealMoments.rawMeanSlope,
    RealMoments.rawSlopeLeft_integral, RealMoments.rawSlopeRight_integral,
    mul_div_assoc, ← neg_mul, mul_div_assoc]
  exact ⟨rfl,rfl⟩

/-- The same bridge starting from the four unmodified end coefficients.
The spin calculations supply the equal boundary values and both slopes. -/
theorem periodMean_eq_total_raw {δ : ℝ} {q : Label} (hQ : OpenRadial d.Q C)
    (hφ : d.b.φ = Hopf.spin)
    (hD : ∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t)
    (hmean : ∀ t, regular t →
      (∫ s in (0:ℝ)..2*Real.pi, d.Q t (Hopf.spin s q)) / (2*Real.pi) =
        (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
          deriv (deriv D) t / 4)
    (h₀ : D 0 = RealMoments.rawEndpoint End8.minus q)
    (hπ : D Real.pi = RealMoments.rawEndpoint End8.plus (RealMoments.P0 q))
    (hl : deriv D 0 = RealMoments.rawMeanSlope q .minus)
    (hr : deriv D Real.pi = RealMoments.rawMeanSlope q .plus) (i : Side) :
    periodMean d i q = total δ q i :=
  periodMean_eq_total hQ hφ hD hmean
    (hπ.trans ((RealMoments.equal_raw_boundary q).trans h₀.symm))
    (hl.trans (raw_mean_slopes q).1) (hr.trans (raw_mean_slopes q).2) i

end First9
end Twisted

/-! Simultaneous positivity of the two matched Section 5 expressions. -/
namespace Twisted.First9
open RealMoments (rawMeanSlope rawEndpoint P0)
open End8 (minus plus)

/-- The width is chosen once, before the label or the weight. -/
theorem matched_moments :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ q : Label, special q → ∀ i, 1/2 < total δ q i :=
  joint fits_left.small fits_right.small

noncomputable def width : ℝ := Classical.choose matched_moments

theorem width_spec :
    0 < width ∧ width < 1/4 ∧ ∀ q : Label, special q → ∀ i, 1/2 < total width q i :=
  Classical.choose_spec matched_moments

/-- The difference of the actual constants before integration by parts,
and the two raw slopes in the physical increasing-t convention. -/
def endpoints (q : Label) : Side → ℝ
  | .minus => -rawMeanSlope q .minus / 4 +
      (rawEndpoint plus (P0 q) - rawEndpoint minus q) / (4*Real.pi)
  | .plus => rawMeanSlope q .plus / 4 +
      (rawEndpoint minus q - rawEndpoint plus (P0 q)) / (4*Real.pi)

theorem endpoints_eq (q : Label) (i : Side) : endpoints q i = RealMoments.edge q i := by
  cases i
  · exact (RealMoments.raw_edge q).1
  · exact (RealMoments.raw_edge q).2

/-- Explicit variation with the same width at every point of the two cores. -/
def first : Atlas.Tensor := h₁ width

/-!
# Reading the two transverse entries of an atlas tensor

On the regular locus we invert the four Hopf coordinate forms and then
undo the rotation and shear of the relabelled cylinder. The resulting
velocities depend only on the coordinates. The tensor is used exclusively
through ordinary bilinear evaluation at the selected point.
-/

open Atlas Kernel9 Relabel

/-- The original round coframe, ordered T,K,I,J. -/
def roundMap (c : Chart) (p : X) : X →ₗ[ℝ] X :=
  LinearMap.pi ![form .radial c p,form .angular c p,form .first c p,form .second c p]

theorem roundMap_bijective (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.Bijective (roundMap c p) := by
  have hinj : Function.Injective (roundMap c p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have hs := (Hopf.chartComponent_separated (c:=c) hw h).1
    have ht : (Hopf.chartComponent c p v).dt = 0 := congrFun hv 0
    have hk : (Hopf.chartComponent c p v).α = 0 := congrFun hv 1
    have hi : -(Hopf.chartComponent c p v).γL = 0 := congrFun hv 2
    have hj : (Hopf.chartComponent c p v).βL = 0 := congrFun hv 3
    simp only [ht,hk,hj,neg_eq_zero.mp hi,ne_eq,not_true_eq_false,or_self] at hs
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

/-- The coordinates before the inverse change of frame. -/
def undoFrame (t : ℝ) (p : Label) (v : Relabel.Frame) : X :=
  ![v.dt,v.k + rate t p * v.dt,C t p * v.i + S t p * v.j,C t p * v.j - S t p * v.i]

def asFrame (u : X) : Relabel.Frame := ⟨u 0,u 1,u 2,u 3⟩

theorem undoFrame_correct (t : ℝ) (p : Label) (v : Relabel.Frame) :
    transform t p (asFrame (undoFrame t p v)) = v := by
  have h : S t p ^ 2 + C t p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  cases v with
  | mk dt k i j =>
    change (⟨dt,k+rate t p*dt-rate t p*dt,
      C t p*(C t p*i+S t p*j)-S t p*(C t p*j-S t p*i),
      S t p*(C t p*i+S t p*j)+C t p*(C t p*j-S t p*i)⟩ : Relabel.Frame) = _
    rw [Relabel.Frame.mk.injEq]
    exact ⟨rfl,by poly_close,by linear_combination i*h,by linear_combination j*h⟩

def readVector (t : ℝ) (q : Label) (v : Relabel.Frame) : X :=
  Function.invFun (roundMap (cylinder.chart t q) (cylinder.point t q))
    (undoFrame t (shift t q) v)

def readFrame (t : ℝ) (q : Label) (u : X) : Relabel.Frame :=
  transform t (shift t q) (asFrame (roundMap (cylinder.chart t q) (cylinder.point t q) u))

theorem readVector_correct (t : ℝ) (q : Label) (ht : regular t) (v : Relabel.Frame) :
    readFrame t q (readVector t q v) = v := by
  have hw : w (cylinder.point t q) ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have he := (roundMap_bijective (cylinder.chart t q) hw).2
  rw [readFrame,readVector,Function.rightInverse_invFun he _,undoFrame_correct]

theorem roundMap_frame (c : Chart) {p : X} (hw : w p ≠ 0) (u : X) :
    asFrame (roundMap c p u) =
      frame (Hopf.label c p hw) (fderiv ℝ (Hopf.ambientCoords c) p u) := by
  change (⟨(Hopf.chartComponent c p u).dt,(Hopf.chartComponent c p u).α,
    -(Hopf.chartComponent c p u).γL,(Hopf.chartComponent c p u).βL⟩ : Relabel.Frame) = _
  simp only [Hopf.chartComponent,Hopf.coframe,neg_neg,frame]
  rfl

theorem readFrame_derivative (t : ℝ) (q : Label) (ht : regular t) (u : X) :
    readFrame t q u = frame q
      (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords (cylinder.chart t q)) (cylinder.point t q) u) := by
  let c := cylinder.chart t q
  let x := cylinder.point t q
  have hw : w x ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have hh : SamePoint (Hopf.chart (shift t q)) (Hopf.point (Hopf.ρ t) (shift t q)) c x :=
    SamePoint.refl _ _
  have hf : DifferentiableAt ℝ Relabel.inverse (Hopf.ambientCoords c x) :=
    unshift_smooth.differentiable (by simp) _
  have hg : DifferentiableAt ℝ (Hopf.ambientCoords c) x :=
    (Hopf.coord_smooth c hw).differentiableAt (by simp)
  change transform t (shift t q) (asFrame (roundMap c x u)) =
    frame q (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords c) x u)
  rw [roundMap_frame c hw,(Hopf.recover ht hw hh).2,fderiv_comp x hf hg,
    ContinuousLinearMap.comp_apply,Hopf.ambient_recover ht hh,← inverse_frame,unshift_shift]

theorem eval_relabel (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) (u v : X) :
    eval (pullback a).tensor (cylinder.chart t q) (cylinder.point t q) u v =
      bilinear a t q (readFrame t q u) (readFrame t q v) := by
  have hw : w (cylinder.point t q) ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have hh : SamePoint (Hopf.chart (shift t q)) (Hopf.point (Hopf.ρ t) (shift t q))
      (cylinder.chart t q) (cylinder.point t q) := SamePoint.refl _ _
  obtain ⟨he,hq⟩ := Hopf.recover ht hw hh
  rw [eval_pullback _ _ hw,readFrame_derivative t q ht u,readFrame_derivative t q ht v]
  simp only [he,hq,unshift_shift]

theorem readFrame_X (t : ℝ) (q : Label) (ht : regular t) :
    readFrame t q (cylinder.X t q) = ⟨0,1,0,0⟩ := by
  have h : asFrame (roundMap (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q)) =
      ⟨0,1,0,0⟩ := by
    rw [asFrame,Relabel.Frame.mk.injEq]
    exact ⟨form_X .radial ht (shift t q),form_X .angular ht (shift t q),
      form_X .first ht (shift t q),form_X .second ht (shift t q)⟩
  rw [readFrame,h]
  simp [transform]

/-- Read the KI coefficient from a tensor in the selected atlas chart. -/
def readKI (k : Atlas.Tensor) (t : ℝ) (q : Label) : ℝ :=
  eval k (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q) (readVector t q ⟨0,0,1,0⟩)

/-- Read the KJ coefficient from a tensor in the selected atlas chart. -/
def readKJ (k : Atlas.Tensor) (t : ℝ) (q : Label) : ℝ :=
  eval k (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q) (readVector t q ⟨0,0,0,1⟩)

theorem readKI_pullback (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    readKI (pullback a).tensor t q = a.ki t q := by
  rw [readKI,eval_relabel a t q ht,readFrame_X t q ht,readVector_correct t q ht]
  simp [bilinear]

theorem readKJ_pullback (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    readKJ (pullback a).tensor t q = a.kj t q := by
  rw [readKJ,eval_relabel a t q ht,readFrame_X t q ht,readVector_correct t q ht]
  simp [bilinear]

theorem readKI_h₁ (δ t : ℝ) (q : Label) (ht : regular t) :
    readKI (h₁ δ) t q = ki δ t q :=
  readKI_pullback (coeffs δ) t q ht

theorem readKJ_h₁ (δ t : ℝ) (q : Label) (ht : regular t) :
    readKJ (h₁ δ) t q = kj δ t q :=
  readKJ_pullback (coeffs δ) t q ht

/-!
# The two moments of the smooth matched variation

The Section 5 expression uses the actual KI and KJ entries of the chart
tensor, the prescribed gauge and the two raw boundary jets. The comparison
to the sectional curvature coefficient is kept in a separate theorem.
-/

open PolarCalculation Filter Topology MeasureTheory

def chartU (k : Atlas.Tensor) (q : Label) (s t : ℝ) :=
  readKI k t (Hopf.spin s q) - li t (Hopf.spin s q)
def chartV (k : Atlas.Tensor) (q : Label) (s t : ℝ) :=
  readKJ k t (Hopf.spin s q) - lj t (Hopf.spin s q)

def chartDensity (k : Atlas.Tensor) (q : Label) (s t : ℝ) :=
  spinQ (chartU k q) (chartV k q) s t

/-- The Section 5 gauge and end data are fixed to those of Sections 8 and 9.
This functional is used for the family h₁ δ with these same data. -/
def gaugeMoment (k : Atlas.Tensor) (q : Label) (i : Side) :=
  radialMass i (fun t => (∫ s in (0:ℝ)..2*Real.pi, chartDensity k q s t) / (2*Real.pi)) +
    endpoints q i

theorem chartDensity_eq (δ : ℝ) (q : Label) (s t : ℝ) (ht : regular t) :
    chartDensity (h₁ δ) q s t = matchedDensity δ q s t := by
  have h : ∀ᶠ r in 𝓝 t, regular r := Ioo_mem_nhds ht.1 ht.2
  apply spinQ_congr
  · filter_upwards [h] with r hr
    intro z
    rw [chartU,readKI_h₁ δ r _ hr]
    rfl
  · filter_upwards [h] with r hr
    intro z
    rw [chartV,readKJ_h₁ δ r _ hr]
    rfl

theorem gaugeMoment_eq (δ : ℝ) (q : Label) (i : Side) :
    gaugeMoment (h₁ δ) q i = total δ q i := by
  rw [gaugeMoment,total,endpoints_eq]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ModelMoments.ae_regular] with t ht
  simp only [fun s => chartDensity_eq δ q s t ht]

/-- The same smooth first variation gives both inequalities. -/
theorem both (q : Label) (hq : special q) :
    1/2 < gaugeMoment first q .minus ∧ 1/2 < gaugeMoment first q .plus := by
  unfold first
  rw [gaugeMoment_eq,gaugeMoment_eq]
  exact ⟨width_spec.2.2 q hq .minus, width_spec.2.2 q hq .plus⟩

end Twisted.First9

/-!
# A direct two-moment test for the twisted-bundle construction

The two-moment reduction. The main theorem is conditional.
For the round reference it suffices to integrate the actual minimized
coefficient at m = 0, 1, -1. The real geometric family is still required.
The first four proofs specialize the existing argument to just the
inequality used at each step, avoiding any model for the round mean.
-/
namespace Twisted.Weighted
open Atlas Hopf Motion LabelExtension BandRealization Filter

theorem strict_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : Matched r) (h : MomentFacts d r b a)
    (n : ℕ) (hn : 0 < n) (i : Side) (q : Label) :
    b.gap ≤ blockMean d n i d.Q q + d.scale * (a q).value i := by
  have hx := (a q).estimate b.gain b.err (h.glue q) i
  by_cases hm : d.middle q
  · rw [h.amplitude q hm, mul_one] at hx
    have hh := mul_le_mul_of_nonneg_left hx b.scale_pos.le
    linarith only [h.bounded n hn i q, hh, b.dominates, b.smallError]
  · have hz : 0 ≤ (a q).size := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he : -b.err ≤ (a q).value i := by
      linarith only [hx, mul_nonneg b.gain_pos.le hz]
    have hh := mul_le_mul_of_nonneg_left he b.scale_pos.le
    have hl := h.persistence hRef n hn i q hm
    linarith only [hl, hh, b.initial, b.smallError]

/-- A single time works for both signs and every label. -/
theorem time_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (hRef : Matched r) (h : MomentFacts d r b a) :
    ∃ T : ℝ, 0 < T ∧ ∀ i q, b.gap / 2 ≤ d.avg T i q := by
  obtain ⟨N, hN⟩ := h.uniformBand (b.gap / 4) (div_pos b.gap_pos (by norm_num))
  have hn : 0 < N + 1 := Nat.succ_pos N
  have ht : 0 < blockTime (N + 1) :=
    mul_pos Real.pi_pos (by exact_mod_cast hn)
  refine ⟨blockTime (N+1), ht, ?_⟩
  intro i q
  have ha := (abs_le.mp (hN (N+1) (Nat.le_succ N) hn i q)).1
  have hc := h.cutoffCost (N+1) hn i q
  rw [h.combine (N+1) hn i q] at hc
  linarith only [strict_from_bounds hRef h (N+1) hn i q, ha, hc]

theorem correction_from_bounds {d : Data} {r : Reference} {b : Budget d}
    {a : Label → Angular} (h : InputBounds d r b a) (hr : Matched r)
    (m : Background.Model d) (hb : Variation d.kBand)
    (hi : d.b.RegularInjective) (hband : BandRegularity d)
    (hcore : (OrbitCoordinates.of_injective hi).CoreCharts)
    (hreg : (OrbitCoordinates.of_injective hi).RegularCharts)
    {B u : ℝ} (hu : 0 < u) (hs : 2*u < Real.pi) (hf : d.F = Conformal.potential B hu)
    (hβ₀ : d.β = Fill.beta) (hc : Collar d) :
    ∃ k, Variation k ∧ (OrbitCoordinates.of_injective hi).CoreFormula d.g d.kBand k d.scale B ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ t q, regular t → μ ≤ coefficient d k t q := by
  have hpt := h.pointwise
  obtain ⟨T,hT,htime⟩ := time_from_bounds hr (MomentFacts.ofPointwise hpt)
  have hβ : ∀ i, Continuous (d.β i) := by
    rw [hβ₀]
    exact fun i => (Fill.beta_smooth i 0).continuous
  have hdual : DualBumps d := by
    refine dualBumps_of_continuous h.radial hβ ?_
    rw [hβ₀]
    exact Fill.beta_dual
  obtain ⟨v⟩ := Fill.exists_filling h.cutoff hdual (h.smoothTrim.averages T)
    ⟨b.gap / 2, half_pos b.gap_pos, htime⟩
  have hlin := correction_identity (timeEquation_of_continuous hpt.continuousV hT)
    (radialEquation_of_continuous h.radial hβ v)
    (linearization_of_components (d.canonical_components hi hband h.trim.conformal m)
      h.radial hβ hpt.continuousV hT v)
  have supp : InteriorSupport (d.radialPrimitive T v.B) := by
    apply radialPrimitive_support h.radial hβ v
    obtain ⟨u',hu',he⟩ := h.cutoff.vanish
    obtain ⟨z,hz,he'⟩ := Fill.beta_support
    refine ⟨min u' z, lt_min hu' hz, ?_⟩
    intro t q ht
    constructor
    · simp only [Data.trimmed, he t (Fill.widen ht (min_le_left _ _)), zero_mul]
    · rw [hβ₀]
      exact he' t (Fill.widen ht (min_le_right _ _))
  obtain ⟨hv,hg⟩ := (OrbitCoordinates.of_injective hi).extend_second hcore hreg
    m.initial.variation hb hu hs hf (h.smoothTrim.smoothTime hT hβ₀)
    (time_support hβ₀ T) (h.smoothTrim.smoothRadial hβ₀ v) supp
  exact ⟨second d (d.canonicalLift hi) T v.B,hv,hg,_,lt_min (by norm_num) v.floor_pos,
    coefficient_floor hc v hlin⟩

theorem Construction.estimate_from_bounds {d : Data} {C δ : ℝ} (p : Construction d C δ)
    {r : Reference} (rad : Matched r)
    (hq : OpenRadial d.Q C) (he : EndMargin d δ) :
    ∃ k : Tensor, QuadraticEstimate d.g d.h₁ k := by
  obtain ⟨L,hL,hv⟩ := p.coframes.variation p.pos p.nonneg p.model.initial p.first
  obtain ⟨B,hBC,hc⟩ := choose_core_constant p.model.initial p.first p.band d.scale (L+1) p.bound
  have hu : 0 < Real.pi/4 := by positivity
  have hs : 2*(Real.pi/4) < Real.pi := by linarith only [Real.pi_pos]
  obtain ⟨cut,hin,hcol,hreg⟩ :=
    p.modes.prepare r hu hs hBC p.uniform p.regularity (he.mono p.radius) le_rfl hq p.low p.controlled
  obtain ⟨k,hk,hg,μ,hμ,hval⟩ :=
    correction_from_bounds hin rad (p.model.prepared B hu cut) p.band p.charts.injective hreg
      p.charts.coreCharts (p.charts.regular_of_chosen p.forward p.backward p.velocities)
      hu hs (B := B) rfl rfl hcol
  exact ⟨k, fixed_estimate p.model.initial p.first hk hL hμ hval p.coframes p.pos p.regular
    (hc p.charts.radialCharts k hk hg) hv⟩

/-- Record the actual measured period means. The decomposition of
those means into phase, radial and error terms is unused. -/
def actualMeans (d : Data) : Reference where
  value := periodMean d
  D₀ := 0
  Dπ := 0
  error i q := periodMean d i q - Radial.referenceJ/2

end Twisted.Weighted

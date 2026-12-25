import StepRealMoments
import StepCommute
import StepFieldSmooth

/-!
# The boundary slopes before and after circle integration

The coefficient on the right is measured in the inward radial variable.
The quarter-turn and the derivative in I are taken before transport by P₀.
The reduction uses the product rule on a full circle and holds for every
label, independently of the special-circle restriction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.RealMoments
open Hopf Phase Gauge9
open Kernel9 (SmoothLabel)
open End8 (minus plus)
open scoped ContDiff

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

theorem rawSlopeLeft_eq (p : Label) : rawSlopeLeft p =
    leftFinite p * (minus (End8.spinI (Real.pi/2) p) + 8*y₂ p) -
    2*K leftFinite p * K (I (A minus)) p := rfl

theorem rawSlopeRight_eq (p : Label) : rawSlopeRight p =
    rightFinite p * (plus (End8.spinI (Real.pi/2) (First9.P p)) + 8*y₁ p) -
    2*K rightFinite p * K (I (A plus)) (First9.P p) := rfl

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

theorem raw_slopes {q : Label} (hq : special q) :
    rawMeanSlope q .minus = -144/5 ∧ rawMeanSlope q .plus = 144/5 := by
  rw [rawMeanSlope,rawMeanSlope,rawSlopeLeft_integral,rawSlopeRight_integral,← neg_mul]
  exact slopes hq

/-- Substitution in the two boundary terms obtained from the unmodified
constant and linear coefficients of the gauge expansion. -/
theorem raw_edge (q : Label) :
    -rawMeanSlope q .minus / 4 +
        (rawEndpoint plus (P0 q) - rawEndpoint minus q) / (4*Real.pi) = edge q .minus ∧
    rawMeanSlope q .plus / 4 +
        (rawEndpoint minus q - rawEndpoint plus (P0 q)) / (4*Real.pi) = edge q .plus := by
  simp only [rawMeanSlope,rawSlopeLeft_integral,rawSlopeRight_integral,edge,
    equal_boundary,equal_raw_boundary,sub_self,zero_div,add_zero]
  constructor <;> ring

end Twisted.RealMoments
end

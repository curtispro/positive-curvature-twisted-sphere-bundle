import StepSlope

/-! Ambient first jets at a pole, with joint smoothness in the spin label. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Boundary5
open Kernel9 Topology Filter
open scoped ContDiff

def Jet (F : FieldOnCylinder) (a b : Label → ℝ) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ 2 G (0,x)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = F t q) ∧
    ∀ q : Label, G (0,q.val) = a q ∧ deriv (fun t => G (t,q.val)) 0 = b q

def base (F : Label → ℝ) (q : Label) :=
  RealMoments.coeff F q * F q +
  RealMoments.Ia F q * (RealMoments.turn F q + 8 * Spectral8.realY F q)

def SmoothZero (R : FieldOnCylinder) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ 2 G (0,x)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = R t q)

namespace SmoothZero

theorem const (c : ℝ) : SmoothZero (fun _ _ => c) :=
  ⟨fun _ => c, fun _ => contDiffAt_const, Eventually.of_forall fun _ _ => rfl⟩

theorem label {a : Label → ℝ} (h : SmoothLabel a) :
    SmoothZero (fun _ p => a p) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun p => f p.2,fun _ => ((hf 2).comp contDiff_snd).contDiffAt,
    Eventually.of_forall fun _ => he⟩

theorem radial {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    SmoothZero (fun t _ => f t) :=
  ⟨fun p => f p.1,fun p => (contDiffAt_infty.mp h 2).comp (0,p)
    contDiffAt_fst,Eventually.of_forall fun _ _ => rfl⟩

variable {f g : FieldOnCylinder}

theorem add (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f + g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F+G,fun p => (hF p).add (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· + ·) (ht q) (hu q)

theorem sub (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f - g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F-G,fun p => (hF p).sub (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· - ·) (ht q) (hu q)

theorem mul (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f * g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F*G,fun p => (hF p).mul (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· * ·) (ht q) (hu q)

theorem neg (hf : SmoothZero f) : SmoothZero (-f) := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨-F,fun p => (hF p).neg,?_⟩
  filter_upwards [eF] with t ht using fun q => congrArg Neg.neg (ht q)

theorem pow (hf : SmoothZero f) (n : ℕ) : SmoothZero (f ^ n) := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨F ^ n,fun p => (hF p).pow n,?_⟩
  filter_upwards [eF] with t ht using fun q => congrArg (· ^ n) (ht q)

end SmoothZero

theorem jet_of_remainder {F R : FieldOnCylinder} {a b : Label → ℝ}
    (ha : SmoothLabel a) (hb : SmoothLabel b) (hR : SmoothZero R)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, F t q = a q + t*b q + t^2*R t q) :
    Jet F a b := by
  obtain ⟨A,hA,eA⟩ := ha
  obtain ⟨B,hB,eB⟩ := hb
  obtain ⟨G,hG,eG⟩ := hR
  refine ⟨fun p => A p.2 + p.1*B p.2 + p.1^2*G p,?_,?_,?_⟩
  · intro x
    exact (((hA 2).comp contDiff_snd).contDiffAt.add
      (contDiffAt_fst.mul ((hB 2).comp contDiff_snd).contDiffAt)).add
        ((contDiffAt_fst.pow 2).mul (hG x))
  · filter_upwards [eG,he] with t ht h
    intro q
    simp only [h,eA,eB,ht]
  · intro q
    have hd : DifferentiableAt ℝ (fun t => G (t,q.val)) 0 :=
      ((hG q.val).differentiableAt (by norm_num)).comp (0:ℝ)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hh := ((((hasDerivAt_id' (0:ℝ)).mul_const (B q.val)).const_add (A q.val)).fun_add
      (((hasDerivAt_id' (0:ℝ)).pow 2).fun_mul hd.hasDerivAt)).deriv
    simpa using (And.intro (eA q) (by simpa [eB] using hh :
      deriv (fun t : ℝ => A q.val+t*B q.val+t^2*G (t,q.val)) 0 = b q))

open End8 (minus plus)
open RealMoments

private theorem minus_A : SmoothLabel (coeff minus) := First9.fm_smooth.U_smooth.neg.div_const 2

private theorem plus_A : SmoothLabel (coeff plus) :=
  (SmoothLabel.of_extension End8.plus_smooth).U_smooth.neg.div_const 2

theorem left_base_smooth : SmoothLabel (base minus) :=
  (minus_A.mul First9.fm_smooth).add
    (minus_A.alongI.mul ((First9.fm_smooth.turnI _).add (RealMoments.y₂_smooth.const_mul 8)))

theorem right_base_smooth : SmoothLabel (fun q => base plus (P0 q)) :=
  ((plus_A.spin (Real.pi/4)).mul First9.fp_smooth).add
    ((plus_A.alongI.spin (Real.pi/4)).mul
      ((((SmoothLabel.of_extension End8.plus_smooth).turnI (Real.pi/2)).spin (Real.pi/4)).add
        (RealMoments.y₁_smooth.const_mul 8)))

theorem left_slope_smooth : SmoothLabel rawSlopeLeft :=
  (leftFinite_smooth.mul ((First9.fm_smooth.turnI _).add
    (RealMoments.y₂_smooth.const_mul 8))).sub
    ((leftFinite_smooth.alongK.const_mul 2).mul minus_A.alongI.alongK)

theorem right_slope_smooth : SmoothLabel rawSlopeRight :=
  (rightFinite_smooth.mul
    ((((SmoothLabel.of_extension End8.plus_smooth).turnI (Real.pi/2)).spin (Real.pi/4)).add
      (RealMoments.y₁_smooth.const_mul 8))).sub
    ((rightFinite_smooth.alongK.const_mul 2).mul (plus_A.alongI.alongK.spin (Real.pi/4)))

end Twisted.Boundary5
end

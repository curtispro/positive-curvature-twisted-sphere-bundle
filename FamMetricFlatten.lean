import FamMetric
import FamCollarGlobal
/-! The flattened reference metric. At either pole two powers of the squared
fiber coordinate absorb the angular forms. A squared argument regularizes
the cutoff itself. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open FamCollar (χ χ_smooth χ_one)
open RadialBlock (deficit)
open PolarCalculation (reflected)
open Kernel9 (pair form value)

variable {ε a t : ℝ}

theorem χ_square (ε a : ℝ) (ht : 0 ≤ t) : χ ε a t = χ (ε/2) (a^2) (t^2) := by
  rcases ht.eq_or_lt with he|ht
  · subst t; simp [χ,Profile.extend]
  rw [χ,χ,Profile.extend_pos _ _ _ ht,Profile.extend_pos _ _ _ (sq_pos_of_pos ht),
    Background.flatten,Background.flatten,← div_pow,Real.log_pow]
  rw [show ε / 2 * ((↑(2 : ℕ) : ℝ) * Real.log (a / t)) = ε * Real.log (a / t) by
    push_cast
    ring]

theorem χ_depth_smooth (hε : 0 < ε) (ha : 0 < a) (c : Chart) :
    ContDiff ℝ ∞ (fun p => χ ε a (chartDepth c p)) := by
  have hh : ContDiff ℝ ∞ (fun p => chartDepth c p ^ 2) := by
    apply contDiff_infty.mpr
    intro n
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact contDiffAt_atanSquare ((contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt)
      (Eventually.of_forall (fiberSquare_nonneg c))
  have he : (fun p => χ ε a (chartDepth c p)) = χ (ε / 2) (a^2) ∘
      (fun p => chartDepth c p ^ 2) := by
    funext p
    apply χ_square
    exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
  rw [he]
  exact (χ_smooth (by positivity) (by positivity)).comp hh

theorem deficit_eq (ht : regular t) : deficit t = 1 - Gauge9.f₂sq t := by
  have he : PolarCalculation.f₂ t ^ 2 = Gauge9.f₂sq t :=
    PolarCalculation.f₁_sq (PolarCalculation.reflected_regular ht)
  rw [← he,PolarCalculation.f₂_orbit ht,sub_sub_cancel]
  rfl

def bump (ε a t : ℝ) := deficit t * (1 - χ ε a t)
def bumpBoth (ε a t : ℝ) := bump ε a t + bump ε a (reflected t)
def addition (ε a : ℝ) : Atlas.Tensor := pair .second .second (fun t _ => bumpBoth ε a t)
def flattened (ε a : ℝ) : Atlas.Tensor := extended + addition ε a

theorem bump_smooth (hε : 0 < ε) (ha : 0 < a) : ContDiff ℝ ∞ (bump ε a) := by
  have hd : ContDiff ℝ ∞ deficit := by
    unfold deficit
    fun_prop (disch := intro x; positivity)
  exact hd.mul (contDiff_const.sub (χ_smooth hε ha))

theorem both_smooth (hε : 0 < ε) (ha : 0 < a) : ContDiff ℝ ∞ (bumpBoth ε a) :=
  (bump_smooth hε ha).add ((bump_smooth hε ha).comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (ε a : ℝ) (ht : regular t) : 0 ≤ bump ε a t := by
  have h : χ ε a t ≤ 1 := by
    rw [χ,Profile.extend_pos _ _ _ ht.1,Background.flatten,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Profile.psi_admissible.nonneg _)
  exact mul_nonneg (by unfold deficit; positivity) (sub_nonneg.mpr h)

theorem bump_zero (hε : 0 < ε) (ha : 0 < a) (ht : a ≤ t) :
    bump ε a t = 0 := by simp [bump,χ_one hε ha ht]

theorem both_depth (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (c : Chart) {p : E} (hw : w p ≠ 0) (hl : chartDepth c p < 1) :
    bumpBoth ε a (time c p) =
      fiberSquare c p ^ 2 / denom (fiberSquare c p) * (1 - χ ε a (chartDepth c p)) := by
  have ht : regular (chartDepth c p) := by
    rw [chartDepth_eq c hw]
    split
    · exact Gauge9.reflected_regular (time_regular c hw)
    · exact time_regular c hw
  have hb : bumpBoth ε a (time c p) = bump ε a (chartDepth c p) := by
    rw [chartDepth_eq c hw] at hl ⊢
    unfold bumpBoth reflected
    by_cases h : c.2 = true
    · simp only [if_pos h] at hl ⊢
      rw [bump_zero hε ha (by linarith [Real.pi_gt_three] : a ≤ time c p),zero_add]
    · simp only [if_neg h] at hl ⊢
      rw [bump_zero hε ha (by linarith [Real.pi_gt_three] : a ≤ Real.pi - time c p),add_zero]
  have hz : Gauge9.z (chartDepth c p) = fiberSquare c p := by
    simp [Gauge9.z,Hopf.ρ,chartDepth,Real.tan_arctan,Real.sq_sqrt (fiberSquare_nonneg c p)]
  rw [hb,bump,deficit_eq ht,Gauge9.f₂sq_eq ht,hz]
  have hd := denom_pos (fiberSquare_nonneg c p)
  congr 1
  change 1 - _ / denom _ = _
  field_simp
  unfold denom
  ring


def oneForm (c : Chart) (u p : E) := σ₂ (B c p) (fderiv ℝ (B c) p u)

theorem oneForm_eq (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    oneForm c u p = fiberSquare c p * form .second c p u := by
  rw [oneForm,B_eq,(radial_derivatives c hw u).1,← r_sq c p]
  change _ = _ * σ₂ (labelValue c p) (fderiv ℝ (ambientCoords c) p u).2
  simp [σ₂]
  ring

theorem oneForm_smooth (c : Chart) (u : E) : ContDiff ℝ ∞ (oneForm c u) := by
  have hs := B_smooth c
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ (B c) p u) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))
  unfold oneForm σ₂
  fun_prop

def addCartesian (ε a : ℝ) (c : Chart) (u v p : E) : ℝ :=
  ((1 - χ ε a (chartDepth c p)) / denom (fiberSquare c p)) * oneForm c u p * oneForm c v p

theorem addCartesian_eq (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (c : Chart) {p : E} (hl : chartDepth c p < 1) (i j : I4) :
    addition ε a c p i j = addCartesian ε a c (Pi.single i 1) (Pi.single j 1) p := by
  by_cases hw : w p ≠ 0
  · rw [addition,pair,value,dif_pos hw,both_depth hε ha ha' c hw hl,
      addCartesian,oneForm_eq c hw,oneForm_eq c hw]
    ring
  · push Not at hw
    simp [addition,pair,value,hw,addCartesian,oneForm,B_zero c hw,σ₂]

theorem addCartesian_smooth (hε : 0 < ε) (ha : 0 < a) (c : Chart) (u v : E) :
    ContDiff ℝ ∞ (addCartesian ε a c u v) := by
  have hy := fiberSquare_smooth c
  have hg : ContDiff ℝ ∞ (fun p => denom (fiberSquare c p)) := by unfold denom; fun_prop
  exact (((contDiff_const.sub (χ_depth_smooth hε ha c)).div hg
    (fun p => (denom_pos (fiberSquare_nonneg c p)).ne')).mul
      (oneForm_smooth c u)).mul (oneForm_smooth c v)

theorem addition_variation (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1) :
    Atlas.Variation (addition ε a) := by
  refine ⟨?_,Kernel9.pair_symm _ _ _,Kernel9.pair_compatible _ _ _⟩
  intro c i j
  apply contDiff_infty.mp
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hw : w p = 0
  · have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    apply (addCartesian_smooth hε ha c (Pi.single i 1) (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (a := chartDepth c p) (b := 1) (by rw [chartDepth_zero c hw]; norm_num))]
      with x h
    exact addCartesian_eq hε ha ha' c h i j
  · exact Kernel9.pair_regular_field _ _ (Kernel9.RegularField.radial_of_smooth
      (both_smooth hε ha)) c hw i j

theorem addition_nonneg (ε a : ℝ) (c : Chart) (p u : E) :
    0 ≤ eval (addition ε a) c p u u := by
  rw [addition,Kernel9.eval_pair,mul_assoc,← sq]
  have hv : 0 ≤ value (fun t _ => bumpBoth ε a t) c p := by
    unfold value
    split
    · rename_i hw
      have ht := time_regular c hw
      exact add_nonneg (bump_nonneg ε a ht) (bump_nonneg ε a (Gauge9.reflected_regular ht))
    · exact le_rfl
  exact mul_nonneg hv (sq_nonneg _)

theorem flattened_metric (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1) :
    Atlas.IsMetric (flattened ε a) (Atlas.inverseField (flattened ε a)) := by
  have hh := addition_variation hε ha ha'
  have hv : Atlas.Variation (flattened ε a) := by
    refine ⟨fun c i j n => (variation.smooth c i j n).add (hh.smooth c i j n),?_,
      Kernel9.compatible_add compatible hh.transition⟩
    intro c p i j
    simp only [flattened,Pi.add_apply,symmetric c p i j,hh.symmetry c p i j]
  apply hv.toMetric
  intro c p u hu
  rw [flattened,Kernel9.eval_add]
  exact add_pos_of_pos_of_nonneg (definite c p u hu) (addition_nonneg ε a c p u)

end Twisted.RoundAtlas
end

import StepFactor
import Section4

/-! The nine inputs of ScaledBlocks.Profile, as functions of the physical
radius and the flattening cutoff. Uniformity in the latter is needed since
it can take every value from zero to one arbitrarily close to the pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.FamCollar
open Filter Topology Radial.Scaled PolarCalculation
open scoped ContDiff
open Twisted.Profile (dot)
open ScaledBlocks.Profile (base)
open RadialBlock (collar deficit)

def sine (x : ℝ) := Real.sin (x/2)
def Δ (x : ℝ) := dslope sine 0 x ^ 4 / (1 + Real.sin x ^ 2 / 2)

theorem Δ_analytic (x : ℝ) : AnalyticAt ℝ Δ x := by
  have hs : AnalyticAt ℝ sine x :=
    Real.analyticAt_sin.comp (analyticAt_id.div analyticAt_const (by norm_num))
  have ha : AnalyticAt ℝ (dslope sine 0) x := by
    by_cases hx : x = 0
    · subst x
      obtain ⟨p,hp⟩ := hs
      exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
    · have he : dslope sine 0 =ᶠ[𝓝 x] fun y => (sine y - sine 0) / (y-0) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with u hu
        rw [dslope_of_ne _ hu,slope_def_field]
      exact (((hs.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (by simpa using hx))).congr he.symm
  exact (ha.pow 4).div (analyticAt_const.add
    (((Real.analyticAt_sin).pow 2).div analyticAt_const (by norm_num))) (by dsimp; positivity)

@[simp] theorem Δ_zero : Δ 0 = 1/16 := by
  have he : deriv sine 0 = 1/2 := by
    unfold sine; rw [(((hasDerivAt_id' (0:ℝ)).div_const 2).sin.deriv)]; norm_num
  norm_num [Δ,dslope_same,he]

theorem deficit_factor (x : ℝ) : deficit x = x^4 * Δ x := by
  have he := sub_smul_dslope sine 0 x
  simp only [sub_zero,smul_eq_mul,show sine 0 = 0 by simp [sine]] at he
  rw [deficit,Δ,← mul_div_assoc,← mul_pow,he]
  rfl

def quotient (x : ℝ) := dslope radialMap 0 x

theorem radial_initial : HasDerivAt radialMap (1/2) 0 := by
  simpa [radial_zero,s] using radial_deriv 0 Set.left_mem_uIcc

@[simp] theorem quotient_zero : quotient 0 = 1/2 := by
  rw [quotient,dslope_same,radial_initial.deriv]

theorem quotient_cont : ContinuousAt quotient 0 :=
  continuousAt_dslope_same.mpr radial_initial.differentiableAt

theorem radial_factor (x : ℝ) : x * quotient x = radialMap x := by
  simpa [quotient,radial_zero] using sub_smul_dslope radialMap 0 x

def unitSq (x : ℝ) := quotient x ^ 2 * F (radialMap x) / P (radialMap x)
def slope (x : ℝ) :=
  p (radialMap x) / (quotient x * F (radialMap x) * P (radialMap x))
def radiusCurv (x : ℝ) := R₁ (radialMap x)

theorem unitSq_eq {x : ℝ} (hx : regular x) : f₁ x ^ 2 = x^2 * unitSq x := by
  rw [f₁_sq hx,unitSq,← mul_div_assoc,← mul_assoc,← mul_pow,radial_factor]
  rfl

theorem slope_eq {x : ℝ} (hx : regular x) : x * rate₁ x = slope x := by
  have hr := (radial_interior hx).1
  have hq : quotient x ≠ 0 := right_ne_zero_of_mul
    (show x * quotient x ≠ 0 from (radial_factor x).trans_ne hr.ne')
  have h₀ := hx.1
  rw [rate₁_eq hx,p₁,slope,← radial_factor x]
  field_simp

theorem radiusCurv_eq {x : ℝ} (hx : regular x) : rad₁ x = radiusCurv x :=
  rad₁_eq hx

@[simp] theorem unitSq_zero : unitSq 0 = 1 := by norm_num [unitSq,radial_zero,F,P,s]
@[simp] theorem slope_zero : slope 0 = 1 := by norm_num [slope,radial_zero,p,F,P,s]
@[simp] theorem radiusCurv_zero : radiusCurv 0 = 37/16 := by
  norm_num [radiusCurv,R₁,R,F,P,s,radial_zero]

theorem unitSq_cont : ContinuousAt unitSq 0 := by
  have hc := radial_initial.continuousAt
  have hq := quotient_cont
  unfold unitSq F P s
  fun_prop (disch := norm_num [radial_zero])

theorem slope_cont : ContinuousAt slope 0 := by
  have hc := radial_initial.continuousAt
  have hq := quotient_cont
  unfold slope p F P s
  fun_prop (disch := norm_num [radial_zero])

theorem radiusCurv_cont : ContinuousAt radiusCurv 0 := by
  have hc := radial_initial.continuousAt
  unfold radiusCurv R₁ R F P s
  fun_prop (disch := norm_num [radial_zero])


theorem dotΔ_analytic (x : ℝ) : AnalyticAt ℝ (Profile.dot Δ) x :=
  analyticAt_id.mul (Δ_analytic x).deriv

theorem ddotΔ_analytic (x : ℝ) : AnalyticAt ℝ (Profile.dot (Profile.dot Δ)) x :=
  analyticAt_id.mul (dotΔ_analytic x).deriv

def secondSq (x c : ℝ) := 1 - x^4 * Δ x * c

def inputs (x c : ℝ) : ScaledBlocks.Profile.P :=
  ![x^2,unitSq x,slope x,Δ x,Profile.dot Δ x,Profile.dot (Profile.dot Δ) x,
    (Real.sqrt (unitSq x) * Real.sqrt (secondSq x c))⁻¹,(secondSq x c)⁻¹,radiusCurv x]

@[simp] theorem secondSq_zero (c : ℝ) : secondSq 0 c = 1 := by simp [secondSq]

@[simp] theorem variables_zero (c : ℝ) : inputs 0 c = base := by
  simp [inputs,base,Profile.dot]

theorem variables_cont (c : ℝ) :
    ContinuousAt (fun y : ℝ × ℝ => inputs y.1 y.2) (0,c) := by
  have hu : ContinuousAt (fun y : ℝ × ℝ => unitSq y.1) (0,c) :=
    unitSq_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  have hv : ContinuousAt (fun y : ℝ × ℝ => secondSq y.1 y.2) (0,c) :=
    continuousAt_const.sub ((((continuousAt_fst.pow 4).mul
      ((Δ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst))).mul continuousAt_snd)
  have hU : unitSq 0 ≠ 0 := by simp
  have hV : secondSq 0 c ≠ 0 := by simp
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_fst.pow 2
  · exact hu
  · exact slope_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (Δ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (dotΔ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (ddotΔ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (hu.sqrt.mul hv.sqrt).inv₀ (by simp)
  · exact hv.inv₀ hV
  · exact radiusCurv_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst

/-- A single neighborhood of the core works for every cutoff value. -/
theorem variables_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, 0 < x → x ≤ ρ → ∀ c, 0 ≤ c → c ≤ 1 →
      inputs x c ∈ Metric.ball base ε := by
  let S := {y : ℝ × ℝ | inputs y.1 y.2 ∈ Metric.ball base ε}
  have hi : ({0} : Set ℝ) ×ˢ Set.Icc 0 1 ⊆ interior S := by
    rintro ⟨x,c⟩ ⟨hx,_⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    apply (variables_cont c).preimage_mem_nhds
    simp only [variables_zero]
    exact Metric.ball_mem_nhds _ hε
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  obtain ⟨ρ,hρ,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (Set.mem_singleton 0)))
  refine ⟨ρ/2,by positivity,?_⟩
  intro x hx hxr c hc hc'
  have hmem : x ∈ U := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  exact (show (x,c) ∈ S from interior_subset (hsub (show (x,c) ∈ U ×ˢ V from ⟨hmem,hv ⟨hc,hc'⟩⟩)))

end Twisted.FamCollar
end

import FamMetricReference
/-! Instantiation of the background record for the untilted reference
flow, using a smooth interpolation between the two orbit formulas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open Background (Components fSquared squared orbit flatten defect)
open FamCollar (left right χ)
open PolarCalculation (reflected)
open First9 (readFrame)
variable {ε a t : ℝ}

def mix (t : ℝ) := Real.smoothTransition (t - 1)
def components (v : Relabel.Frame) : Components := ⟨v.dt,v.k,v.j,-v.i,-v.i,-v.j⟩
def coframeAt (t : ℝ) (q : Label) (v : E) := components (readFrame t q v)

theorem right_squared (ε a : ℝ) (ht : regular t) :
    1 - defect t * flatten Profile.psi ε a t = right ε a t ^ 2 := by
  change _ = Real.sqrt (RadialBlock.collar (χ ε a) t) ^ 2
  rw [Real.sq_sqrt (FamCollar.positive_square ε a ht).le,
    RadialBlock.collar,χ,Profile.extend_pos _ _ _ ht.1,
    RadialBlock.deficit_eq,defect,fSquared,sub_sub_cancel]

theorem fSquared_eq (ht : regular t) : fSquared t = Gauge9.f₁sq t :=
  (PolarCalculation.f₁_orbit ht).symm.trans (PolarCalculation.f₁_sq ht)

theorem squared_eq (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (ht : regular t) (q : Label) (v : Relabel.Frame) :
    squared (flatten Profile.psi ε a) mix t (components v) =
      Relabel.bilinear (flatCoeffs ε a) t q v v := by
  have hl : (1-mix t) * bump ε a (reflected t) = 0 := by
    by_cases h : 2 ≤ t
    · have he : mix t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [he,sub_self,zero_mul]
    · rw [bump_zero hε ha (by unfold reflected; linarith [Real.pi_gt_three]),mul_zero]
  have hr : mix t * bump ε a t = 0 := by
    by_cases h : t ≤ 1
    · have he : mix t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [he,zero_mul]
    · rw [bump_zero hε ha (by linarith),mul_zero]
  have hu : right ε a (Real.pi - t) = left ε a t := rfl
  have ht' := Gauge9.reflected_regular ht
  simp only [squared,components,orbit,right_squared ε a ht,right_squared ε a ht',hu,
    Relabel.bilinear,flatCoeffs,Pi.one_apply,Pi.zero_apply,fSquared_eq ht,fSquared_eq ht']
  rw [left_profile ε a ht,right_profile ε a ht]
  have hx : Gauge9.f₁sq (Real.pi - t) = Gauge9.f₂sq t := rfl
  rw [hx]
  linear_combination -(v.i^2) * hl - v.j^2 * hr

theorem formula (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (ht : regular t) (q : Label) (u : E) :
    eval (flattened ε a) (Relabel.cylinder.chart t q) (Relabel.cylinder.point t q) u u =
      squared (flatten Profile.psi ε a) mix t (coframeAt t q u) := by
  have hw : w (Relabel.cylinder.point t q) ≠ 0 :=
    point_nonzero (ρ_pos ht) (Relabel.shift t q)
  rw [eval_flattened hε ha ha' _ hw,First9.eval_relabel _ t q ht,
    coframeAt,squared_eq hε ha ha' ht q]

theorem coframe_pair (ht : regular t) (q : Label) (u v : ℝ) :
    coframeAt t q (u • Relabel.cylinder.T t q + v • Relabel.cylinder.X t q) =
      ⟨u,v,0,0,0,0⟩ := by
  have hh : readFrame t q (Relabel.cylinder.T t q) = ⟨1,0,0,0⟩ := by
    rw [← Geo.frameVec_T ht q,Geo.frameVec,First9.readVector_correct _ _ ht]
    rfl
  have hg := First9.readFrame_X t q ht
  simp only [coframeAt,components,Background.Components.mk.injEq]
  simp only [readFrame,Relabel.transform,First9.asFrame,Relabel.Frame.mk.injEq,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh hg ⊢
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination u*h₁ + v*k₁
  · linear_combination u*h₂ + v*k₂
  · linear_combination u*h₄ + v*k₄
  · linear_combination -u*h₃ - v*k₃
  · linear_combination -u*h₃ - v*k₃
  · linear_combination -u*h₄ - v*k₄

/-- The data fields other than g are inherited from the reference data.
In particular its Q is the limiting unflattened coefficient. -/
def referenceData (ε a : ℝ) : Data := { Geo.base with g := flattened ε a }

def background (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1) :
    Background.Model (referenceData ε a) where
  inv := inverseField (flattened ε a)
  initial := flattened_metric hε ha ha'
  N := 2
  large := le_rfl
  latitudeCut := 0
  ψ := Profile.psi
  ε := ε
  width := a
  εpos := hε
  width_pos := ha
  mix := mix
  component := coframeAt
  metricFormula := fun _ q v ht => formula hε ha ha' ht q v
  flatPair := fun _ q u v ht => coframe_pair ht q u v

end Twisted.RoundAtlas
end


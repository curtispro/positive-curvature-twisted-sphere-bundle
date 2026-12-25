import FamRealMetricFrame
import FamPassBackground

/-! A positive determinant for every label and every mixing time,
    uniformly for all sufficiently large indices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Metric10
open Pass Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open scoped ContDiff

def blendD (s : ℝ) (x : Pass.Six) := -((1-s)*x.2.2.2.1 + s*x.2.2.2.2.1)
def blendE (s : ℝ) (x : Pass.Six) := (1-s)*x.2.2.1 - s*x.2.2.2.2.2

def blendDet (s r : ℝ) (x y : Pass.Six) := blendD s x * blendE r y - blendD s y * blendE r x

theorem det_pos {x y : Pass.Six} (h₀ : 0 < blendDet 0 0 x y)
    (h₁ : 0 < blendDet 1 0 x y) (h₂ : 0 < blendDet 0 1 x y)
    (h₃ : 0 < blendDet 1 1 x y) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    0 < blendDet s s x y := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1-s)*a+s*b := by
    rcases hs.eq_or_lt with h | h
    · simpa [← h] using ha
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) ha.le) (mul_pos h hb)
  convert h _ _ (h _ _ h₀ h₁) (h _ _ h₂ h₃) using 1
  unfold blendDet blendD blendE
  ring

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

theorem six_limit (q : Label) (i : Idx) :
    Tendsto (fun z : ℕ × Label => sixAt Y z.1 i (0,z.2.val)) (atTop ×ˢ 𝓝 q)
      (𝓝 (sixUnit i)) := by
  have hz := moving_tangent (t:=0) q 0 0
  have hs (z : ℕ × Label) : ∃ p : Label, (tangentAt 0 0 (0,z.2.val)).1.1.2 = p.val := ⟨z.2,rfl⟩
  have hx := (six_moves Y tendsto_fst hz hs i).tends.fst_nhds.fst_nhds
  rw [← sixBase_eq Y 0 q i]
  exact hx

def axesDet (s r : ℝ) (n : ℕ) (q : Label) :=
  blendDet s r (sixAt Y n 2 (0,q.val)) (sixAt Y n 3 (0,q.val))

theorem axesDet_pos (s r : ℝ) :
    ∀ᶠ n in atTop, ∀ q : Label, 0 < axesDet Y s r n q := by
  apply eventually_all_labels
  intro q
  have hc : Continuous (fun z : Pass.Six × Pass.Six => blendDet s r z.1 z.2) := by
    unfold blendDet blendD blendE; fun_prop
  have hl := (hc.tendsto _).comp ((six_limit Y q 2).prodMk_nhds (six_limit Y q 3))
  have h : 0 < blendDet s r (sixUnit 2) (sixUnit 3) := by
    simp [blendDet,blendD,blendE,sixUnit,unitFrame]
  exact hl.eventually (lt_mem_nhds h)

theorem axesDet_eq (n : ℕ) (q : Label) (t : ℝ) :
    orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val) =
      axesDet Y (ramp t) (ramp t) n q := by
  simp only [axesDet,blendDet,blendD,blendE,sixAt,six,evalSix,
    show velocity 2 (0,q.val) = frameVelocity q 2 from rfl,
    show velocity 3 (0,q.val) = frameVelocity q 3 from rfl,
    rightMap_eq,rightMap_deriv,orient,Plane.det,plane_D,plane_E,
    gamma,tran,vertical,forward,Mix.J_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,vert,Gluing.restrict]
  rfl

theorem orient_eventual : ∀ᶠ n in atTop, ∀ t : ℝ, ∀ q : Label,
    0 < orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val) := by
  filter_upwards [axesDet_pos Y 0 0,axesDet_pos Y 1 0,axesDet_pos Y 0 1,
    axesDet_pos Y 1 1] with n h₀ h₁ h₂ h₃ t q
  rw [axesDet_eq]
  exact det_pos (h₀ q) (h₁ q) (h₂ q) (h₃ q) _ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

end Twisted.Metric10
end

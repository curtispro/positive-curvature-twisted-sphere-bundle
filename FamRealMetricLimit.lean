import FamRealMetricConverges

/-! At every regular time the chosen frame tends to the four
    normalized axes of the round cylinder, locally in the label. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Twisted.Metric10
open Pass Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul PolarCalculation
open scoped ContDiff
variable {u ρ B t : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε b : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hb : ∀ n, 0 < b n)
    (hb₀ : Tendsto b atTop (𝓝 0)) (ht : regular t) (q : Label)

def current (ε b : ℕ → ℝ) (t : ℝ) (z : ℕ × Label) : Plane :=
  plane ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1)) (ε z.1) (b z.1) (t,z.2.val)

theorem D_current (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) (z : ℕ × Label) :
    (current Y ε b t z).D (frameVelocity z.2 i) =
      blendD (ramp t) (sixAt Y z.1 i (0,z.2.val)) := by
  simp only [current,plane_D,blendD,sixAt,six,evalSix,
    show Pass.velocity i (0,z.2.val) = frameVelocity z.2 i from rfl,
    rightMap_eq,rightMap_deriv,gamma,tran,forward,Mix.J_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,vert,Gluing.restrict]
  rfl

theorem E_current (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) (z : ℕ × Label) :
    (current Y ε b t z).E (frameVelocity z.2 i) =
      blendE (ramp t) (sixAt Y z.1 i (0,z.2.val)) := by
  simp only [current,plane_E,blendE,sixAt,six,evalSix,
    show Pass.velocity i (0,z.2.val) = frameVelocity z.2 i from rfl,
    rightMap_eq,rightMap_deriv,vertical,forward,Mix.J_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,Gluing.restrict]
  rfl

theorem D_limit (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).D (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (unitFrame i).i) := by
  have hc : Continuous (blendD (ramp t)) := by unfold blendD; fun_prop
  have hl := (hc.tendsto _).comp (six_limit Y q i)
  have he : blendD (ramp t) (sixUnit i) = (unitFrame i).i := by unfold blendD sixUnit; dsimp; ring
  simp only [D_current,← he]
  exact hl

theorem E_limit (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).E (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (unitFrame i).j) := by
  have hc : Continuous (blendE (ramp t)) := by unfold blendE; fun_prop
  have hl := (hc.tendsto _).comp (six_limit Y q i)
  have he : blendE (ramp t) (sixUnit i) = (unitFrame i).j := by unfold blendE sixUnit; dsimp; ring
  simp only [E_current,← he]
  exact hl

include he hb hb₀ ht in
theorem B_limit (i j : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).B (frameVelocity z.2 i) (frameVelocity z.2 j))
      (atTop ×ˢ 𝓝 q) (𝓝 (atR ht q (back i j) -
        (unitFrame i).dt * (unitFrame j).dt - (unitFrame i).k * (unitFrame j).k)) := by
  have hl := (metric_scalar Y he hb hb₀ ht q i j).val
  unfold Pass.Converges at hl
  have h := (hl.sub ((six_limit Y q i).fst_nhds.mul (six_limit Y q j).fst_nhds)).sub
    ((six_limit Y q i).snd_nhds.fst_nhds.mul (six_limit Y q j).snd_nhds.fst_nhds)
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [metricField_eq]
  rfl

include he hb hb₀ ht in
theorem I_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label =>
      (current Y ε b t z).B (current Y ε b t z).I (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (f₁ t ^ 2 * (unitFrame i).i)) := by
  have h := B_limit Y he hb hb₀ ht q 2 i
  have h' : atR ht q (back 2 i) - (unitFrame 2).dt * (unitFrame i).dt -
      (unitFrame 2).k * (unitFrame i).k = f₁ t ^ 2 * (unitFrame i).i := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ ht in
theorem J_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label =>
      (current Y ε b t z).B (current Y ε b t z).J (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (f₂ t ^ 2 * (unitFrame i).j)) := by
  have h := B_limit Y he hb hb₀ ht q 3 i
  have h' : atR ht q (back 3 i) - (unitFrame 3).dt * (unitFrame i).dt -
      (unitFrame 3).k * (unitFrame i).k = f₂ t ^ 2 * (unitFrame i).j := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ ht in
theorem current_limit :
    Plane.Converges (atTop ×ˢ 𝓝 q) (current Y ε b t) (f₁ t) (f₂ t) := by
  have h₁ := I_limit Y he hb hb₀ ht q 2
  have h₂ := I_limit Y he hb hb₀ ht q 3
  have h₃ := J_limit Y he hb hb₀ ht q 2
  have h₄ := J_limit Y he hb hb₀ ht q 3
  simp [unitFrame] at h₁ h₂ h₃ h₄
  exact ⟨f₁_pos ht,f₂_pos ht,D_limit Y q ε b t 2,D_limit Y q ε b t 3,
    E_limit Y q ε b t 2,E_limit Y q ε b t 3,h₁,h₂,h₃,h₄⟩

include he hb hb₀ ht in
theorem coform_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label => coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
      (ε z.1) (b z.1) (t,z.2.val) (frameVelocity z.2 i)) (atTop ×ˢ 𝓝 q)
      (𝓝 ![(unitFrame i).dt, f₁ t * (unitFrame i).i, f₂ t * (unitFrame i).j,(unitFrame i).k]) := by
  obtain ⟨h₁,h₂⟩ := (current_limit Y he hb hb₀ ht q).coordinates
    (I_limit Y he hb hb₀ ht q i) (J_limit Y he hb hb₀ ht q i)
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact (six_limit Y q i).fst_nhds
  · exact h₁
  · exact h₂
  · exact (six_limit Y q i).snd_nhds.fst_nhds

end Twisted.Metric10
end

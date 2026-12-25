import FamRealMetricTrackRead

/-! Inverse coframe convergence also permits a varying radial parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Metric10 Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul PolarCalculation
open scoped ContDiff
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε b : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hb : ∀ n, 0 < b n)
    (hb₀ : Tendsto b atTop (𝓝 0)) (p : Pt)

def planeNow (ε b : ℕ → ℝ) (z : ℕ × Pt) := current Y ε b z.2.1.val (z.1,z.2.2)

theorem six_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt => sixAt Y z.1 i (0,z.2.2.val)) (atTop ×ˢ 𝓝 p)
      (𝓝 (sixUnit i)) := by
  have hl : Tendsto (fun z : ℕ × Pt => (z.1,z.2.2)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 p.2) :=
    tendsto_fst.prodMk ((continuous_snd.tendsto p).comp tendsto_snd)
  simpa only [Function.comp_def] using (Metric10.six_limit Y p.2 i).comp hl

theorem D_limit (ε b : ℕ → ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).D (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (unitFrame i).i) := by
  have hc : Continuous (fun v : ℝ × Pass.Six => blendD (ramp v.1) v.2) := by
    have h : Continuous (fun v : ℝ × Pass.Six => ramp v.1) := ramp_smooth.continuous.comp continuous_fst
    unfold blendD
    fun_prop
  have hl := (hc.tendsto _).comp ((locations p).fst_nhds.prodMk_nhds (six_limit Y p i))
  have h : blendD (ramp (loc p).1) (sixUnit i) = (unitFrame i).i := by unfold blendD sixUnit; dsimp; ring
  simp only [planeNow,D_current,← h]
  exact hl

theorem E_limit (ε b : ℕ → ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).E (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (unitFrame i).j) := by
  have hc : Continuous (fun v : ℝ × Pass.Six => blendE (ramp v.1) v.2) := by
    have h : Continuous (fun v : ℝ × Pass.Six => ramp v.1) := ramp_smooth.continuous.comp continuous_fst
    unfold blendE
    fun_prop
  have hl := (hc.tendsto _).comp ((locations p).fst_nhds.prodMk_nhds (six_limit Y p i))
  have h : blendE (ramp (loc p).1) (sixUnit i) = (unitFrame i).j := by unfold blendE sixUnit; dsimp; ring
  simp only [planeNow,E_current,← h]
  exact hl

include he hb hb₀ in
theorem B_limit (i j : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).B (frameVelocity z.2.2 i) (frameVelocity z.2.2 j))
      (atTop ×ˢ 𝓝 p) (𝓝 (atR p.1.2 p.2 (back i j) -
        (unitFrame i).dt * (unitFrame j).dt - (unitFrame i).k * (unitFrame j).k)) := by
  have hl := (metric_scalar Y he hb hb₀ p i j).val
  unfold Converges at hl
  have h := (hl.sub ((six_limit Y p i).fst_nhds.mul (six_limit Y p j).fst_nhds)).sub
    ((six_limit Y p i).snd_nhds.fst_nhds.mul (six_limit Y p j).snd_nhds.fst_nhds)
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [metricField_eq]
  rfl

include he hb hb₀ in
theorem I_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt =>
      (planeNow Y ε b z).B (planeNow Y ε b z).I (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (f₁ p.1.val ^ 2 * (unitFrame i).i)) := by
  have h := B_limit Y he hb hb₀ p 2 i
  have h' : atR p.1.2 p.2 (back 2 i) - (unitFrame 2).dt * (unitFrame i).dt -
      (unitFrame 2).k * (unitFrame i).k = f₁ p.1.val ^ 2 * (unitFrame i).i := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ in
theorem J_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt =>
      (planeNow Y ε b z).B (planeNow Y ε b z).J (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (f₂ p.1.val ^ 2 * (unitFrame i).j)) := by
  have h := B_limit Y he hb hb₀ p 3 i
  have h' : atR p.1.2 p.2 (back 3 i) - (unitFrame 3).dt * (unitFrame i).dt -
      (unitFrame 3).k * (unitFrame i).k = f₂ p.1.val ^ 2 * (unitFrame i).j := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ in
theorem current_limit :
    Plane.Converges (atTop ×ˢ 𝓝 p) (planeNow Y ε b) (f₁ p.1.val) (f₂ p.1.val) := by
  have h₁ := I_limit Y he hb hb₀ p 2
  have h₂ := I_limit Y he hb hb₀ p 3
  have h₃ := J_limit Y he hb hb₀ p 2
  have h₄ := J_limit Y he hb hb₀ p 3
  simp [unitFrame] at h₁ h₂ h₃ h₄
  exact ⟨f₁_pos p.1.2,f₂_pos p.1.2,D_limit Y p ε b 2,D_limit Y p ε b 3,
    E_limit Y p ε b 2,E_limit Y p ε b 3,h₁,h₂,h₃,h₄⟩

include he hb hb₀ in
theorem coform_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt => coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
      (ε z.1) (b z.1) (z.2.1.val,z.2.2.val) (frameVelocity z.2.2 i)) (atTop ×ˢ 𝓝 p)
      (𝓝 ![(unitFrame i).dt, f₁ p.1.val * (unitFrame i).i, f₂ p.1.val * (unitFrame i).j,(unitFrame i).k]) := by
  obtain ⟨h₁,h₂⟩ := (current_limit Y he hb hb₀ p).coordinates
    (I_limit Y he hb hb₀ p i) (J_limit Y he hb hb₀ p i)
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact (six_limit Y p i).fst_nhds
  · exact h₁
  · exact h₂
  · exact (six_limit Y p i).snd_nhds.fst_nhds

include he hb hb₀ in
theorem inverse_limit (v : PointVec) :
    Tendsto (fun z : ℕ × Pt => liftAxis Y ε b z.1 v (loc z.2)) (atTop ×ˢ 𝓝 p)
      (𝓝 (invColumn (roundCoframe p.1.val) v)) := by
  apply column_limit p.1.2
    (C:=fun z : ℕ × Pt => ambientAxes Y ε b z.1 (loc z.2))
  exact coform_limit Y he hb hb₀ p

end Twisted.Pass.Band
end

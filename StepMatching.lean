import StepVariation
import StepRealMoments

/-! Localization of the error from the actual transverse entries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.First9
open PolarCalculation Filter Topology MeasureTheory Radial.Scaled

variable {t δ : ℝ} {q : Label} {u₁ u₂ v₁ v₂ : ℝ → ℝ → ℝ}

theorem spinQ_congr (hu : ∀ᶠ r in 𝓝 t, ∀ z, u₁ z r = u₂ z r)
    (hv : ∀ᶠ r in 𝓝 t, ∀ z, v₁ z r = v₂ z r) (s : ℝ) :
    spinQ u₁ v₁ s t = spinQ u₂ v₂ s t := by
  have hc₁ : spinC₁ u₁ v₁ s =ᶠ[𝓝 t] spinC₁ u₂ v₂ s := by
    filter_upwards [hu,hv] with r hr hr'
    simp only [spinC₁,hr,hr']
  have hb₁ (z : ℝ) : spinB f₁ u₁ z =ᶠ[𝓝 t] spinB f₁ u₂ z := by
    have h : u₁ z =ᶠ[𝓝 t] u₂ z := hu.mono (fun _ h => h z)
    filter_upwards [h.deriv] with r hr
    rw [spinB,spinB,hr]
  have hc₂ : spinC₂ u₁ v₁ s =ᶠ[𝓝 t] spinC₂ u₂ v₂ s := by
    filter_upwards [hu,hv] with r hr hr'
    simp only [spinC₂,hr,hr']
  have hb₂ (z : ℝ) : spinB f₂ v₁ z =ᶠ[𝓝 t] spinB f₂ v₂ z := by
    have h : v₁ z =ᶠ[𝓝 t] v₂ z := hv.mono (fun _ h => h z)
    filter_upwards [h.deriv] with r hr
    rw [spinB,spinB,hr]
  simp only [spinQ,spinG₁,spinG₂,hc₁.deriv_eq,hc₂.deriv_eq,(hb₁ s).deriv_eq,
    (hb₂ s).deriv_eq,fun z => (hb₁ z).self_of_nhds,fun z => (hb₂ z).self_of_nhds]

def matchedDensity (δ : ℝ) (q : Label) (s t : ℝ) := spinQ (u δ q) (v δ q) s t

theorem middle (hδ : 0 < δ) (hl : 2*δ < t) (hr : 2*δ < Real.pi-t) (q : Label) (s : ℝ) :
    matchedDensity δ q s t = RealMoments.density q s t := by
  have hh : ∀ᶠ r in 𝓝 t, 2*δ < r ∧ 2*δ < Real.pi-r := by
    filter_upwards [Ioo_mem_nhds hl (show t < Real.pi-2*δ by linarith)] with r hr
    exact ⟨hr.1,by linarith [hr.2]⟩
  exact spinQ_congr (u₂ := w₁ ∘ Phase.onCircle y₁ q) (v₂ := w₂ ∘ Phase.onCircle y₂ q)
    (hh.mono (fun _ h => u_eq hδ h.1.le h.2.le q))
    (hh.mono (fun _ h => v_eq hδ h.1.le h.2.le q)) s

/-- The polar error uses only regular derivatives. -/
def loss (δ : ℝ) (q : Label) (t s : ℝ) :=
  if 0 < t ∧ t < Real.pi then matchedDensity δ q s t - RealMoments.density q s t else 0

def total (δ : ℝ) (q : Label) (i : Side) :=
  radialMass i (fun t => (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi)) +
    RealMoments.edge q i

abbrev OpenTime := Set.Ioo (0:ℝ) Real.pi

def Interior (δ : ℝ) (q : Label) :=
  Continuous (fun p : OpenTime × ℝ => loss δ q p.1.val p.2)

theorem support (hδ : 0 < δ) (q : Label)
    (ht : t ∈ Set.Icc (3*δ) (Real.pi-3*δ)) (s : ℝ) : loss δ q t s = 0 := by
  have hu := middle hδ (t:=t) (by linarith [ht.1]) (by linarith [ht.2]) q s
  simp [loss,hu]

theorem collar {C : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (hc : Interior δ q)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss δ q t s| ≤ C) :
    ModelMoments.SpinCollar (loss δ q) (3*δ) C := by
  refine ⟨?_,?_,by positivity,by linarith [Real.pi_gt_three],
    fun _ ht _ _ => support hδ q ht _,hb⟩
  · intro t ht
    have h : Continuous (loss δ q t) := hc.comp
      (f := fun s : ℝ => ((⟨t,ht⟩ : OpenTime),s)) (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable _ _
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hcont : ContinuousOn (ModelMoments.spinMean (loss δ q)) OpenTime :=
      continuousOn_iff_continuous_restrict.mpr
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ:=volume) (f:= fun t : OpenTime => loss δ q t.val) hc 0 (2*Real.pi)).div_const _)
    have hC : IntegrableOn (fun _ => C) OpenTime volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply Integrable.mono' hC (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp : 0 < 2*Real.pi := by positivity
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=2*Real.pi) (f:=loss δ q t) (C:=C) (by
        intro s hs
        rw [Set.uIoc_of_le hp.le] at hs
        rw [Real.norm_eq_abs]
        exact hb t ⟨ht.1.le,ht.2.le⟩ s ⟨hs.1.le,hs.2⟩)
    rw [Real.norm_eq_abs, sub_zero,abs_of_pos hp] at h
    rw [Real.norm_eq_abs,ModelMoments.spinMean,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr h

theorem total_corrected (δ : ℝ) (q : Label) (i : Side) :
    total δ q i = RealMoments.corrected q (loss δ q) i := by
  unfold total RealMoments.corrected
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ModelMoments.ae_regular] with t ht
  simp only [ModelMoments.spinMean,loss,if_pos (show 0 < t ∧ t < Real.pi from ht),
    add_sub_cancel]

theorem matched_gain {C : ℝ} (hq : special q) (hδ : 0 < δ) (hd : δ < 1/4)
    (hc : Interior δ q)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss δ q t s| ≤ C)
    (hcst : 6*δ*C < 11/200) (i : Side) :
    1/2 < total δ q i := by
  rw [total_corrected]
  exact RealMoments.corrected_gain hq (collar hδ hd hc hb) (by linarith) i

/-- One width simultaneously controls both signs, all three levels and all
    initial spin labels. -/
theorem choose_width {C ε : ℝ} (he : 0 < ε) (hC : 0 < C)
    (hc : ∀ d, 0 < d → d < ε → ∀ p, special p → Interior d p)
    (hb : ∀ d, 0 < d → d < ε → ∀ p, special p →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi), |loss d p t s| ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i := by
  obtain ⟨d,hd,hle⟩ := exists_between (show (0:ℝ) < min ε (min (1/4) ((11/200)/(6*C)))
    by positivity)
  obtain ⟨ha,hd',hb'⟩ := (show d < ε ∧ d < 1/4 ∧ d < (11/200)/(6*C) by
    simpa only [lt_min_iff] using hle)
  refine ⟨d,hd,hd',fun p hp => matched_gain hp hd hd' (hc d hd ha p hp) (hb d hd ha p hp) ?_⟩
  linarith [(lt_div_iff₀ (show 0 < 6*C by positivity)).mp hb']

end Twisted.First9
end

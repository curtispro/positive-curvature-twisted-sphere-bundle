import StepResult
import StepRead

/-!
# The two moments of the smooth matched variation

The Section 5 expression uses the actual KI and KJ entries of the chart
tensor, the prescribed gauge and the two raw boundary jets. The comparison
to the sectional curvature coefficient is kept in a separate theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.First9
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

/-- Every sufficiently small positive matching width works uniformly. -/
theorem all_small :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ δ, 0 < δ → δ < ε →
       ∀ q, special q → ∀ i, 1/2 < gaugeMoment (h₁ δ) q i := by
  obtain ⟨C,r,hC,hr,h⟩ := joint_loss fits_left.small fits_right.small
  refine ⟨min (1/4) (min r ((11/200)/(6*C))),?_,min_le_left _ _,?_⟩
  · exact lt_min (by norm_num) (lt_min hr (by positivity))
  intro δ hδ hd q hq i
  obtain ⟨ha,hb,hc⟩ : δ < 1/4 ∧ δ < r ∧ δ < (11/200)/(6*C) := by
    simpa only [lt_min_iff] using hd
  rw [gaugeMoment_eq]
  exact matched_gain hq hδ ha (interior δ q) (h δ hδ hb q hq)
    (by linarith [(lt_div_iff₀ (show 0 < 6*C by positivity)).mp hc]) i

/-- The same smooth first variation gives both inequalities. -/
theorem both (q : Label) (hq : special q) :
    1/2 < gaugeMoment first q .minus ∧ 1/2 < gaugeMoment first q .plus := by
  unfold first
  rw [gaugeMoment_eq,gaugeMoment_eq]
  exact ⟨width_spec.2.2 q hq .minus, width_spec.2.2 q hq .plus⟩

theorem level_zero (q : Label) (hq : roundClairaut q = 0) :
    1/2 < gaugeMoment first q .minus ∧ 1/2 < gaugeMoment first q .plus :=
  both q (.inl hq)

theorem level_one (q : Label) (hq : roundClairaut q = 1) :
    1/2 < gaugeMoment first q .minus ∧ 1/2 < gaugeMoment first q .plus :=
  both q (.inr (.inl hq))

theorem level_neg_one (q : Label) (hq : roundClairaut q = -1) :
    1/2 < gaugeMoment first q .minus ∧ 1/2 < gaugeMoment first q .plus :=
  both q (.inr (.inr hq))

theorem round_variation_and_moments :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ Atlas.Variation (h₁ δ) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (h₁ δ) t q = 0) ∧
      ∀ q, special q → 1/2 < gaugeMoment (h₁ δ) q .minus ∧
        1/2 < gaugeMoment (h₁ δ) q .plus :=
  ⟨width,width_spec.1,width_spec.2.1,first_variation,first_kernel,both⟩

end Twisted.First9
end

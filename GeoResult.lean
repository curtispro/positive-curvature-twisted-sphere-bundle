import GeoMeans
import GeoPlanes
import GeoDefinite
import GeoBrackets
import GeoArea

/-!
# Section 5 at the round reference

Read the perturbed metric itself, take the infimum of sectional
curvature over all pairs of positive area, then take the two-sided
second-order limit. Only after those operations take the two integrals.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology

def readMetric (k : Atlas.Tensor)
    (h : ∀ i j, Kernel9.RegularField (fun t q => atlasMatrix k t q i j)) :
    Koszul.Form := fun i j => liftR (h i j)

def roundLine (δ s : ℝ) : Koszul.Form :=
  readMetric (Atlas.family roundCylinder (h₁ δ) 0 s) (family_represents δ s).regularEntry

theorem roundLine_eq (δ s : ℝ) :
    roundLine δ s = Koszul.family (Koszul.variation (physical δ) normalBlock) s :=
  funext fun i => funext fun j => (family_represents δ s).entry i j

variable {t : ℝ}

theorem roundLine_pos (δ : ℝ) (ht : regular t) (q : Label) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (Koszul.atMat ht q (roundLine δ s)).PosDef := by
  simp only [roundLine_eq]
  exact Koszul.family_posDef ht q (physical δ) normalBlock

def minRatio (δ : ℝ) (ht : regular t) (q : Label) (s : ℝ) :=
  Koszul.fiberMin ht q (roundLine δ s) / s^2

def coefficient (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun t q => if ht : regular t then limUnder (𝓝[≠] (0 : ℝ)) (minRatio δ ht q) else 0

theorem minRatio_limit (δ : ℝ) (ht : regular t) (q : Label) :
    Tendsto (minRatio δ ht q) (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  unfold minRatio
  simp only [roundLine_eq]
  exact Koszul.fiber_limit ht q δ normalBlock

theorem coefficient_eq (δ : ℝ) : coefficient δ = geomQ δ := by
  funext t q
  by_cases ht : regular t
  · rw [coefficient,dif_pos ht]
    exact (minRatio_limit δ ht q).limUnder_eq
  · simp only [coefficient,geomQ,dif_neg ht]

theorem coefficient_limit (δ : ℝ) (ht : regular t) (q : Label) :
    Tendsto (minRatio δ ht q) (𝓝[≠] 0) (𝓝 (coefficient δ t q)) := by
  rw [coefficient_eq]
  exact minRatio_limit δ ht q

theorem coefficient_average (δ : ℝ) (q : Label) (t : ℝ) (ht : regular t) :
    (∫ s in (0:ℝ)..2*Real.pi, coefficient δ t (Hopf.spin s q)) / (2*Real.pi) =
      (∫ s in (0:ℝ)..2*Real.pi, chartDensity (h₁ δ) q s t) / (2*Real.pi) +
      ((∫ s in (0:ℝ)..2*Real.pi, T (T (lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) / 4 := by
  simp only [coefficient_eq,fun s => chartDensity_eq δ q s t ht]
  exact geomQ_average δ q t ht

def sectionMean (δ : ℝ) (q : Label) (i : Side) :=
  (∫ s in (0:ℝ)..(2 * Real.pi), moment i (coefficient δ) (Hopf.spin s q)) / (2 * Real.pi)

theorem sectionMean_eq (δ : ℝ) (q : Label) (i : Side) :
    sectionMean δ q i = geomMean δ q i := by rw [sectionMean,coefficient_eq]; rfl

theorem period_identity {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (q : Label) (i : Side) :
    sectionMean δ q i = gaugeMoment (h₁ δ) q i := by
  rw [sectionMean_eq,mean_eq hδ hd]

theorem both_means (q : Label) (hq : special q) :
    1/2 < sectionMean width q .minus ∧ 1/2 < sectionMean width q .plus := by
  rw [sectionMean_eq,sectionMean_eq]
  exact mean_both q hq

theorem level_zero (q : Label) (hq : roundClairaut q = 0) :
    1/2 < sectionMean width q .minus ∧ 1/2 < sectionMean width q .plus :=
  both_means q (.inl hq)

theorem level_one (q : Label) (hq : roundClairaut q = 1) :
    1/2 < sectionMean width q .minus ∧ 1/2 < sectionMean width q .plus :=
  both_means q (.inr (.inl hq))

theorem level_neg_one (q : Label) (hq : roundClairaut q = -1) :
    1/2 < sectionMean width q .minus ∧ 1/2 < sectionMean width q .plus :=
  both_means q (.inr (.inr hq))

theorem section_five :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ δ, 0 < δ → δ < ε →
      Atlas.Variation (h₁ δ) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (h₁ δ) t q = 0) ∧
      (∀ t (ht : regular t) (q : Label),
        (∀ᶠ s in 𝓝 (0 : ℝ), (Koszul.atMat ht q (roundLine δ s)).PosDef) ∧
        Tendsto (minRatio δ ht q) (𝓝[≠] 0) (𝓝 (coefficient δ t q))) ∧
      (∃ C, OpenRadial (coefficient δ) C) ∧
      (∀ q i, sectionMean δ q i = gaugeMoment (h₁ δ) q i) ∧
      ∀ q, special q → 1/2 < sectionMean δ q .minus ∧ 1/2 < sectionMean δ q .plus := by
  obtain ⟨ε,he,hb,h⟩ := mean_all_small
  refine ⟨ε,he,hb,?_⟩
  intro δ hδ hd
  refine ⟨h₁_variation δ,h₁_kernel δ,fun _ ht q => ⟨roundLine_pos δ ht q,
    coefficient_limit δ ht q⟩,?_,period_identity hδ (hd.trans_le hb),?_⟩
  · rw [coefficient_eq]
    exact geomQ_open hδ (hd.trans_le hb)
  · intro q hq
    rw [sectionMean_eq,sectionMean_eq]
    exact ⟨h δ hδ hd q hq .minus,h δ hδ hd q hq .plus⟩

def roundReference (d : Data) : Data :=
  { reference d width with Q := coefficient width }

theorem round_comparison (d : Data) : Comparison (roundReference d) := by
  rw [roundReference,coefficient_eq]
  exact comparison d

theorem round_bound (d : Data) : ∃ C, OpenRadial (roundReference d).Q C := by
  simp only [roundReference,coefficient_eq]
  exact geomQ_open width_spec.1 width_spec.2.1

theorem round_periods (d : Data) (q : Label) (hq : special q) (i : Side) :
    1/2 < periodMean (roundReference d) i q := by
  obtain ⟨_,hQ⟩ := round_bound d
  exact (round_comparison d).means hQ q hq i

/-- The separate perturbation family is the remaining hypothesis here. -/
theorem standard_of_family (d : Data)
    (hp : ∀ r : ℝ, 0 < r → r < 1/4 → Weighted.FamilyAt (roundReference d) r) :
    Atlas.StandardTarget := by
  obtain ⟨_,hQ⟩ := round_bound d
  exact (round_comparison d).standard hQ hp

end Twisted.Geo
end

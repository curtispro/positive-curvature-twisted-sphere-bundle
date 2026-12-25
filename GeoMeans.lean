import GeoTensor
import GeoCompare
import GeoBoundary
import GeoBound
import StepWidths

/-! The ungauged period means on all three special levels. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo
open First9 PolarCalculation

variable {δ : ℝ}

theorem geomQ_open (hδ : 0 < δ) (hd : δ < 1/4) :
    ∃ C, OpenRadial (geomQ δ) C := by
  obtain ⟨C,hC⟩ := gaugeQ_open hδ hd
  refine ⟨C,?_,?_,?_⟩
  · intro t ht q
    rw [geomQ_gauge δ ht]
    exact hC.bound t ht q
  · intro q
    exact (hC.radial q).congr (fun _ ht => geomQ_gauge δ ht q)
  · intro t ht
    rw [show geomQ δ t = gaugeQ δ t from funext (geomQ_gauge δ ht)]
    exact hC.transverse t ht

theorem geomQ_average (δ : ℝ) (q : Label) (t : ℝ) (ht : regular t) :
    (∫ s in (0:ℝ)..2*Real.pi, geomQ δ t (Hopf.spin s q)) / (2*Real.pi) =
      (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
      ((∫ s in (0:ℝ)..2*Real.pi, T (T (lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) / 4 :=
  average (δ:=δ) (Q:=geomQ δ) (fun _ p h => geomQ_gauge δ h p) q t ht

def geomMean (δ : ℝ) (q : Label) (i : Side) :=
  (∫ s in (0:ℝ)..(2 * Real.pi), moment i (geomQ δ) (Hopf.spin s q)) / (2 * Real.pi)

/-- The fields b, h₁ and Q participate in the reference comparison.
We also set the background to the regular round cylinder. -/
def reference (d : Data) (δ : ℝ) : Data :=
  { d with g := roundCylinder, b := Relabel.cylinder, h₁ := h₁ δ, Q := geomQ δ }

theorem comparison (d : Data) : Comparison (reference d width) := by
  refine ⟨rfl,rfl,?_⟩
  intro q _
  obtain ⟨D',hD,he,ends⟩ :=
    Boundary5.lieKK_boundary width_spec.1 width_spec.2.1 q
  refine ⟨D',hD,?_,ends⟩
  intro t ht
  simp only [reference,fun s => chartDensity_eq width q s t ht,he t ht]
  exact geomQ_average width q t ht

theorem comparison_means (d : Data) (q : Label) (hq : special q) (i : Side) :
    1/2 < periodMean (reference d width) i q := by
  obtain ⟨_,hQ⟩ := geomQ_open width_spec.1 width_spec.2.1
  exact (comparison d).means hQ q hq i

/-- Only used to apply the existing Fubini theorem. Its only projections
used in periodMean are the flow and Q. -/
private def integrationData (δ : ℝ) : Data where
  b := Relabel.cylinder
  g := roundCylinder
  h₁ := h₁ δ
  kBand := 0
  Q := geomQ δ
  scale := 0
  F := 0
  cut := 0
  β := 0
  δ := 1/8
  δpos := by norm_num
  δsmall := by norm_num

theorem mean_eq (hδ : 0 < δ) (hd : δ < 1/4) (q : Label) (i : Side) :
    geomMean δ q i = gaugeMoment (h₁ δ) q i := by
  obtain ⟨C,hQ⟩ := geomQ_open hδ hd
  obtain ⟨D',hD,he,h₀,hπ,hl,hr⟩ := Boundary5.lieKK_boundary hδ hd q
  rw [gaugeMoment_eq]
  apply periodMean_eq_total_raw (d:=integrationData δ) (δ:=δ) (q:=q) (C:=C)
    hQ rfl hD _ h₀ hπ hl hr
  intro t ht
  rw [he t ht]
  exact geomQ_average δ q t ht

theorem mean_both (q : Label) (hq : special q) :
    1/2 < geomMean width q .minus ∧ 1/2 < geomMean width q .plus := by
  rw [mean_eq width_spec.1 width_spec.2.1,mean_eq width_spec.1 width_spec.2.1]
  exact both q hq

theorem mean_all_small :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ δ, 0 < δ → δ < ε →
      ∀ q, special q → ∀ i, 1/2 < geomMean δ q i := by
  obtain ⟨ε,he,hb,h⟩ := all_small
  refine ⟨ε,he,hb,?_⟩
  intro δ hδ hd q hq i
  rw [mean_eq hδ (hd.trans_le hb)]
  exact h δ hδ hd q hq i

theorem mean_sequence :
    ∃ N : ℕ, ∀ n ≥ N, 0 < explicitWidth n ∧ explicitWidth n < 1/4 ∧
      Atlas.Variation (explicitTensor n) ∧
      (∀ t q, regular t → Relabel.cylinder.lin (explicitTensor n) t q = 0) ∧
      ∀ q, special q → 1/2 < geomMean (explicitWidth n) q .minus ∧
        1/2 < geomMean (explicitWidth n) q .plus := by
  obtain ⟨N,h⟩ := explicit_sequence
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hp,hs,hv,hk,hm⟩ := h n hn
  refine ⟨hp,hs,hv,hk,?_⟩
  intro q hq
  rw [mean_eq hp hs,mean_eq hp hs]
  exact hm q hq

end Twisted.Geo
end

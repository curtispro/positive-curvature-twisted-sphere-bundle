import Twisted.BandBridge

/-! Selection of both collar functions after the geometric data have been fixed.
Changing the potential, cutoff and filling profiles preserves the cylinder,
the background metric, the band tensor and the pre-conformal source. -/

noncomputable section
set_option autoImplicit false
namespace Twisted
open BandRealization LabelExtension
open scoped ContDiff

variable {d : Data} {r : ℝ}

/-- Only the three radial functions change. -/
def Data.prepared (d : Data) (B : ℝ) {r : ℝ} (hr : 0 < r) (cut : ℝ → ℝ) : Data :=
  { d with F := Conformal.potential B hr, cut := cut, β := Fill.beta }

/-- The numerical budget refers to the same scale after preparing the collars. -/
def Budget.prepared (b : Budget d) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    Budget (d.prepared B hr cut) :=
  ⟨b.gap, b.low, b.bound, b.gain, b.err, b.gap_pos, b.gain_pos, b.err_nonneg,
   b.scale_pos, b.initial, b.dominates, b.smallError⟩

def Background.Model.prepared (m : Background.Model d) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    Background.Model (d.prepared B hr cut) :=
  ⟨m.inv, m.initial, m.N, m.large, m.latitudeCut, m.ψ, m.ε, m.width, m.εpos,
   m.width_pos, m.mix, m.component, m.metricFormula, m.flatPair⟩

def BandRealization.Tangential.prepared (e : Tangential d) (B : ℝ) (hr : 0 < r)
    (cut : ℝ → ℝ) : Tangential (d.prepared B hr cut) :=
  ⟨e.B, e.xx, e.tt, e.tx, e.diff, e.diff', e.continuous₂⟩

/-- On the sphere the new source differs from Q₁ by a smooth radial function.
No extension or regularity at either singular orbit is used here. -/
theorem Data.regularSource_prepared
    (h : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels)
    (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) : RegularSource (d.prepared B hr cut) := by
  intro n
  obtain ⟨_, h₁⟩ := contDiff_infty_iff_deriv.mp
    (contDiff_infty.mpr (Conformal.potential_smooth B hr))
  obtain ⟨_, h₂⟩ := contDiff_infty_iff_deriv.mp h₁
  have hF : ContDiff ℝ n (fun p : ℝ × Atlas.X =>
      deriv (deriv (Conformal.potential B hr)) p.1) :=
    (contDiff_infty.mp h₂ n).comp contDiff_fst
  apply ((h n).sub hF.contDiffOn).congr
  intro p hp
  have hs : square p.2 = 1 := hp.2
  simp only [onLabel, dif_pos hs, Data.Q₂, Data.prepared]
  rfl

namespace BandRealization.Isotopy.BandData
variable {a : Label → Angular} {g : Isotopy d.b a} {e : Tangential d}
  {b : Budget d} {L M P : ℝ}

theorem prepared (h : BandData g e b L M P) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    BandData (d := d.prepared B hr cut) g (e.prepared B hr cut) (b.prepared B hr cut) L M P :=
  ⟨h.positive, h.leftEnd, h.rightEnd, h.continuousJet, h.poles, h.speedS, h.speedP,
    h.smallS, h.smallP, h.gain, h.middle⟩

/-- Choose the cutoff and discharge the collar, band and moment conditions for
the very same updated datum. C bounds the original Q and C₁ bounds Q₁. -/
theorem prepare (h : BandData g e b L M P) (ref : Reference)
    {B C C₁ δ : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi) (hB : C₁ + 1 ≤ B)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |d.Q₁ t q| ≤ C₁)
    (hd : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels)
    (hm : EndMargin d δ) (hδ : d.δ ≤ δ) (hQ : OpenRadial d.Q C)
    (hl : b.low ≤ 1/2) (hb : C * Real.pi ≤ b.bound) :
    ∃ cut : ℝ → ℝ,
      InputBounds (d.prepared B hr cut) ref (b.prepared B hr cut) (g.realized L) ∧
      Collar (d.prepared B hr cut) ∧ BandRegularity (d.prepared B hr cut) := by
  obtain ⟨cut, hc⟩ := Conformal.prepare hr hs b.gap_pos hB h₁
  obtain ⟨ht, hcol, hcut⟩ := hc (d.prepared B hr cut) (b.prepared B hr cut) rfl rfl rfl rfl
  have htrim := (h.prepared B hr cut).bandAndTrim (Data.regularSource_prepared hd B hr cut)
    hcut ht
  exact ⟨cut, EndMargin.inputs (d := d.prepared B hr cut) hm hδ hQ hl hb htrim,
    hcol, (e.prepared B hr cut).bandRegularity⟩

end BandRealization.Isotopy.BandData
end Twisted
end

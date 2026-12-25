import FamCollarAtlas

/-! Source convergence for the flattened reference. The last transfer
is conditional on the radial bound and continuity through the active
strips. The exact comparison of plane minima on the interior is
independent of that estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.FamCollar
open Geo First9 Filter Topology PolarCalculation

variable {I : Type*} {l : Filter I} {ε r : I → ℝ}
  (he : ∀ i, 0 < ε i) (hr : ∀ i, 0 < r i)

def atStage (i : I) : Data := { Geo.base with
  g := RoundAtlas.flattened (ε i) (r i)
  Q := limitQ (he i) (hr i) width }

theorem stage_source (hs : Tendsto r l (𝓝 0)) (t : ℝ) (ht : regular t) (q : Label) :
    Tendsto (fun z : I × Label => (atStage he hr z.1).Q t z.2)
      (l ×ˢ 𝓝 q) (𝓝 (Geo.base.Q t q)) := by
  obtain ⟨_,hb⟩ := Geo.base_bound
  have h : Tendsto (fun z : I × Label => Geo.base.Q t z.2) (l ×ˢ 𝓝 q)
      (𝓝 (Geo.base.Q t q)) := ((hb.transverse t ht).tendsto q).comp tendsto_snd
  apply h.congr'
  have h₁ := hs.eventually (gt_mem_nhds ht.1)
  have h₂ := hs.eventually (gt_mem_nhds (reflected_regular ht).1)
  filter_upwards [tendsto_fst.eventually h₁,tendsto_fst.eventually h₂] with z hx hy
  exact ((limitQ_eq (he z.1) (hr z.1) ht z.2 hx hy width).trans
    (congrFun (congrFun (geometricQ_eq width) t) z.2)).symm

private theorem time_flow (b : Cylinder) (l : Filter I) (t : ℝ) (q : Label) :
    Tendsto (fun z : I × Label => b.φ t z.2) (l ×ˢ 𝓝 q) (𝓝 (b.φ t q)) := by
  have h : Tendsto (fun z : I × Label => (t,z.2)) (l ×ˢ 𝓝 q) (𝓝 (t,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  exact (b.continuousFlow.tendsto (t,q)).comp h

private theorem stage_level (l : Filter I) (q : Label) :
    Tendsto (fun z : I × Label => roundClairaut z.2) (l ×ˢ 𝓝 q) (𝓝 (roundClairaut q)) := by
  have c (i : Fin 4) : Continuous (fun q : Label => q.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hc : Continuous roundClairaut :=
    ((((c 0).pow 2).sub ((c 1).pow 2)).sub ((c 2).pow 2)).add ((c 3).pow 2)
  exact (hc.tendsto q).comp tendsto_snd

theorem stage_roundLimit (hs : Tendsto r l (𝓝 0)) {C : ℝ}
    (hb : ∀ᶠ i in l, OpenRadial (limitQ (he i) (hr i) width) C) :
    RoundLimit l (atStage he hr) Geo.base C where
  radial := hb
  source := stage_source he hr hs
  flow := fun t _ q => time_flow Geo.base.b l t q
  clairaut := stage_level l

theorem stage_transfer [l.IsCountablyGenerated] (hs : Tendsto r l (𝓝 0)) {C : ℝ}
    (hb : ∀ᶠ i in l, OpenRadial (limitQ (he i) (hr i) width) C) :
    ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧ ∀ᶠ i in l, ∀ q : Label,
      (|roundClairaut q| ≤ 2*a ∨ 1-2*a ≤ |roundClairaut q|) →
        ∀ j, 1/2 < periodMean (atStage he hr i) j q := by
  obtain ⟨a,ha,hb',hm⟩ := Geo.radius
  exact ⟨a,ha,hb',(stage_roundLimit he hr hs hb).transfer hm⟩

end Twisted.FamCollar
end




import FamPassDirections
import FamPassGraph

/-! Transfer of the fifteen samples from convergence of the underlying
metric components, their two directional jets, and the graph columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Pass
open Geo Geo.Koszul First9 Weighted Filter Topology Schedule Spin LabelExtension

variable {t : ℝ} (ht : regular t) (q : Label)
  (g h : ℕ → Form) (D : ℕ × Label → Columns)

def input (n : ℕ × Label) : Args :=
  ((read ht n.2 (g n.1), read ht n.2 (h n.1)), D n)

def slopeSection (n : ℕ × Label) (s : ℝ) :=
  FamCollar.sec ht n.2 (pencil (g n.1) (h n.1) s)
    ((D n).1.1 + s • (D n).2.1) ((D n).1.2 + s • (D n).2.2)

theorem input_section (n : ℕ × Label) (s : ℝ)
    (hsy : ∀ i j, pencil (g n.1) (h n.1) s i j = pencil (g n.1) (h n.1) s j i)
    (hp : (atMat ht n.2 (pencil (g n.1) (h n.1) s)).PosDef) :
    lineSec (input ht g h D n) s = slopeSection ht g h D n s := by
  simp only [lineSec,input,← read_pencil]
  exact read_sec ht n.2 _ _ _ hsy hp

variable {g h D ht q} {N : Fin 3 → R} {v : schurSpace}

theorem input_limit (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v))) :
    Tendsto (input ht g h D) (atTop ×ˢ 𝓝 q) (𝓝 (refArgs ht q N v)) :=
  (hg.packet.prodMk_nhds hh.packet).prodMk_nhds hc

theorem coeff_limit (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v))) :
    Tendsto (fun z => coeff (input ht g h D z)) (atTop ×ˢ 𝓝 q)
      (𝓝 ((Graph.ref width ht q).poly v)) := by
  rw [← ref_coeff ht q N v]
  exact (coeff_cont (ref_good ht q N v)).tendsto.comp (input_limit hg hh hc)

theorem sample_limit {r : ℕ × Label → ℝ}
    (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v)))
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 q, r z = coeff (input ht g h D z)) :
    Tendsto (fun z : ℕ × Label => r z - Graph.sectionSample
      zero_lt_one (tol_pos z.1) ht z.2 v) (atTop ×ˢ 𝓝 q) (𝓝 0) := by
  have hl := (coeff_limit hg hh hc).congr' (he.mono fun _ h => h.symm)
  simpa only [sub_self] using hl.sub
    (Graph.reference_samples (fun _ : ℕ => zero_lt_one) tol_pos tol_limit ht q v)

def Realizes (ht : regular t) (g h : ℕ → Form) (D : ℕ × Label → Columns)
    (z : ℕ × Label) (r : ℝ) : Prop :=
  Good (input ht g h D z) ∧
  (∀ᶠ s in 𝓝 (0:ℝ),
    (∀ i j, pencil (g z.1) (h z.1) s i j = pencil (g z.1) (h z.1) s j i) ∧
    (atMat ht z.2 (pencil (g z.1) (h z.1) s)).PosDef) ∧
  Tendsto (fun s => slopeSection ht g h D z s / s^2) (𝓝[≠] 0) (𝓝 r)

theorem Realizes.eq {z : ℕ × Label} {r : ℝ} (hz : Realizes ht g h D z r) :
    r = coeff (input ht g h D z) := by
  refine (coeff_eq hz.1 (hz.2.2.congr' ?_)).symm
  filter_upwards [hz.2.1.filter_mono nhdsWithin_le_nhds] with s hs
  rw [input_section ht g h D z s hs.1 hs.2]

/-- Realization is pointwise and involves just one metric pencil.
There is no convergence hypothesis on any sequence of curvatures. -/
structure Interior (P : ℕ → Probe.Domain → Probe) where
  symmetry : ∀ n z, z ∈ regularLabels → ∀ x y, (P n z).B x y = (P n z).B y x
  background : ℕ → Form
  variationField : ℕ → Form
  normal : Fin 3 → R
  metricJet : ∀ t, ∀ ht : regular t, ∀ q, TwoJet ht q background back
  firstJet : ∀ t, ∀ ht : regular t, ∀ q,
    TwoJet ht q variationField (variation (physical width) normal)
  columns : ℝ → schurSpace → ℕ × Label → Columns
  basis : ∀ t, regular t → ∀ q : Label, ∀ v, Graph.Selected v →
    Tendsto (columns t v) (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v))
  pointwise : ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ v, Graph.Selected v →
    ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
      Realizes ht background variationField (columns t v) z
        (FamCollar.graphPolynomial (P z.1 (t,z.2.val)) v)

theorem Interior.samples {P : ℕ → Probe.Domain → Probe}
    (J : Interior P) (hr : ∀ n, Probe.Regular (P n))
    (t : ℝ) (ht : regular t) (q : Label) :
    ∃ f : ℕ × Label → Graph,
      (∀ z, (f z).p = P z.1 (t,z.2.val)) ∧
      ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label =>
        (f z).poly v - Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
        (atTop ×ˢ 𝓝 q) (𝓝 0) := by
  have hz (z : ℕ × Label) : (t,z.2.val) ∈ regularLabels := ⟨ht,z.2.property⟩
  let f (z : ℕ × Label) : Graph :=
    ⟨P z.1 (t,z.2.val), J.symmetry z.1 _ (hz z), (hr z.1).pd _ (hz z)⟩
  refine ⟨f,fun _ => rfl,fun v hv => ?_⟩
  apply sample_limit (r:=fun z => (f z).poly v) (J.metricJet t ht q)
    (J.firstJet t ht q) (J.basis t ht q v hv)
  exact (J.pointwise t ht q v hv).mono fun _ h => h.eq

theorem checks_of_interior {a ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop}
    {Y : Adaptive a ρ (R + ceilingLoss κ C) Q} {e : Y.Active} {T : Tensors}
    (J : Interior T.P) (hk : 0 < κ) (hc : 0 ≤ C)
    (hs : ∀ n, Probe.Regular (T.P n))
    (hb : ∀ n z, z ∈ regularLabels → Probe.Controlled κ C R (T.P n z))
    (hf : ∀ᶠ n in atTop, Nonempty (FrameChecks e T n)) :
    Checks e T :=
  ⟨hk,hc,hs,hb,hf,J.samples hs⟩

end Twisted.Pass
end

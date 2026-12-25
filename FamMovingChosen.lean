import FamMovingRead
import FamPassBackground
import FamPassVariation
import FamLeafChosen
import FamPoleClose

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

def Reads (n : ℕ) (t : ℝ) (ht : regular t) (q : Label)
    (L : Geo.Koszul.PointVec →ₗ[ℝ] PureTrace.V) :=
  ReadMatrix (P n (t,q.val)) (read ht q (metricField Y he hr n))
    (read ht q (firstField e n)) L

def Matches : Prop :=
  ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ v, Graph.Selected v →
    ∃ Z : ℕ × Label → Columns,
      Tendsto Z (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v)) ∧
      ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
        ∃ L, e.Reads he hr P z.1 t ht z.2 L ∧ follows L (Z z) v

theorem moving_samples (hr₀ : Tendsto r atTop (𝓝 0))
    (hm : e.Matches he hr P)
    (hs : ∀ n z, z ∈ regularLabels → ∀ v w, (P n z).B v w = (P n z).B w v)
    (hp : ∀ n, Probe.Regular (P n)) (t : ℝ) (ht : regular t) (q : Label) :
    ∃ f : ℕ × Label → Graph, (∀ z, (f z).p = P z.1 (t,z.2.val)) ∧
    ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label => (f z).poly v -
      Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
      (atTop ×ˢ 𝓝 q) (𝓝 0) := by
  have hz (z : ℕ × Label) : (t,z.2.val) ∈ regularLabels := ⟨ht,z.2.property⟩
  let f (z : ℕ × Label) : Graph :=
    ⟨P z.1 (t,z.2.val),hs z.1 _ (hz z),(hp z.1).pd _ (hz z)⟩
  refine ⟨f,fun _ => rfl,fun v hv => ?_⟩
  obtain ⟨Z,hZ,h⟩ := hm t ht q v hv
  apply sample_limit (r:=fun z => (f z).poly v) (background_limit Y he hr hr₀ ht q)
    (first_limit e ht q) hZ
  filter_upwards [h] with z hz'
  obtain ⟨L,hL,hc⟩ := hz'
  exact (ReadMatrix.coefficient (d:=input ht (metricField Y he hr) (firstField e) Z z) hL hc).symm

end Twisted.Schedule.Spin.Adaptive.Active
end

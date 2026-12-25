import FamLeafCoefficients
import FamPoleChosen
import FamPassSamples

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide Weighted LeafChart Filter Topology Hopf Hopf.AngularCharts LabelExtension
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
  (e : Y.Active) (ε b : ℕ → ℝ) (P : ℕ → Probe.Domain → Probe)

def tensors : Tensors := ⟨fun n => e.background n (ε n) (b n),e.band,P⟩

local notation "dy" => (datum e (e.tensors ε b P))

theorem detected (n : ℕ) (hε : 0 < ε n) (hb : 0 < b n) (hk : 0 < κ)
    (F : Coefficients (dy n) κ C R (P n))
    (c : Chart) (x : Triple) (hx : x ∈ unitFrames (dy n).g c) (hw : Atlas.w x.1 ≠ 0)
    (hz : frameSection (dy n).g (e.first n) 0 c x 0 ≤ 0) :
    let t := time c x.1
    let q := inverseLabel (e.A n) c x.1 hw
    InPlane (e.chart n) c x t q ∧
    (P n (t,q.val)).fixed = quadraticAt (dy n).g (e.first n) 0 c x ∧
    ∀ k, Variation k → deriv (frameSection (dy n).g k 0 c x) 0 = (e.chart n).lin k t q := by
  let ha := sq_pos_of_pos (Y.x n).hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  have ha' := angular ha (amplitude n) hf hi
  have ht := time_regular c hw
  let q := inverseLabel (e.A n) c x.1 hw
  have hp := (ha'.cover c hw).2
  obtain ⟨B,hB,hH,hx',hw'⟩ := F.realize _ ht q c x.1 hp hx.1
  have hg := e.background_metric n hε hb
  have hu := LeafChart.unique ha hf hi ((Y.x n).tiltData (bound Y n)) (ε n) (b n)
    ht hg (u:=x.2.1) (v:=x.2.2) hp B hk (F.pos _ ht) hx' hw' hx hz
  exact ⟨hu,(F.axis _ ht q).trans (hu.quadratic hg (e.variation n)).symm,
    LeafChart.variation ha hf hi ((Y.x n).tiltData (bound Y n)) (ε n) (b n) ht hg hu⟩

theorem frames (n : ℕ) (hε : 0 < ε n) (hb : 0 < b n) (hk : 0 < κ)
    (F : Coefficients (dy n) κ C R (P n)) (hs : Probe.Regular (P n)) :
    Nonempty (FrameChecks e (e.tensors ε b P) n) := by
  have hi := (e.diffeo n).2
  have ha : AngularCharts (dy n).b (e.A n) :=
    angular (sq_pos_of_pos (Y.x n).hu) (amplitude n) (e.diffeo n).1 hi
  refine ⟨⟨e.background_model n hε hb _ rfl,e.band_variation n,
    F.adapted ha,?_⟩⟩
  intro c x hx hw hz
  obtain ⟨h₁,h₂,h₃⟩ := e.detected ε b P n hε hb hk F c x hx hw hz
  let q := inverseLabel (e.A n) c x.1 hw
  refine ⟨⟨Coefficients.localData hs c x hw ha hi F,time c x.1,q,
    time_regular c hw,h₁.1,?_,?_,h₃⟩⟩
  · change (P n (inverseMap (e.A n) c x.1)).fixed = _
    rw [inverseMap_eq _ c hw]
    exact h₂
  · change (P n (time c x.1,q.val)).value = (P n (inverseMap (e.A n) c x.1)).value
    rw [inverseMap_eq _ c hw]

theorem verify (hε : ∀ n, 0 < ε n) (hb : ∀ n, 0 < b n) (hk : 0 < κ) (hc : 0 ≤ C)
    (F : ∀ n, Coefficients (dy n) κ C R (P n)) (hs : ∀ n, Probe.Regular (P n))
    (J : Pass.Interior P) :
    Checks e (e.tensors ε b P) :=
  ⟨hk,hc,hs,fun n => (F n).controlled hk,
    Eventually.of_forall fun n => e.frames ε b P n (hε n) (hb n) hk (F n) (hs n),J.samples hs⟩

end Twisted.Schedule.Spin.Adaptive.Active
end

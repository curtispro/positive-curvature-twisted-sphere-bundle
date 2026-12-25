import FamRightCover
import FamPassChosen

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

include he hr in
theorem local_readout (n : ℕ) (hk : 0 < κ)
    (F : Cover (D n) κ C R (P n)) (hs : Probe.Regular (P n))
    (c : Chart) (x : Triple) (hx : x ∈ unitFrames (D n).g c) (hw : Atlas.w x.1 ≠ 0)
    (hz : frameSection (D n).g (e.first n) 0 c x 0 ≤ 0) :
    Nonempty (Probe.Readout (D n) κ C c x) := by
  let ha := sq_pos_of_pos (Y.x n).hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  have ha' := angular ha (amplitude n) hf hi
  have ht := Hopf.time_regular c hw
  let q := Hopf.AngularCharts.inverseLabel (e.A n) c x.1 hw
  have hp := (ha'.cover c hw).2
  obtain ⟨L,hL,hV⟩ := F.local_exists ha' hi hs c x hw
  obtain ⟨B,_,_,_,h₁,h₂⟩ := L.frame.self_of_nhds hx.1
  have hg := e.background_metric n (he n) (hr n)
  have hu := LeafChart.unique ha hf hi ((Y.x n).tiltData (bound Y n)) (ε n) (r n)
    ht hg (u:=x.2.1) (v:=x.2.2) hp B hk L.pos h₁ h₂ hx hz
  exact ⟨⟨L,Hopf.time c x.1,q,ht,hp,hL.trans (hu.quadratic hg (e.variation n)).symm,
    hV.symm,LeafChart.variation ha hf hi ((Y.x n).tiltData (bound Y n))
      (ε n) (r n) ht hg hu⟩⟩

def geometry_from_cover (hε : ∀ n, 0 < ε n) (hb : ∀ n, 0 < r n)
    (n : ℕ) (hk : 0 < κ) (hc : 0 ≤ C)
    (F : Cover (D n) κ C R (P n)) (hs : Probe.Regular (P n)) : Geometry (D n) where
  model := e.background_model n (hε n) (hb n) _ rfl
  first := e.variation n
  band := e.band_variation n
  A := e.A n
  charts := angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  forward := (e.diffeo n).1
  backward := (e.diffeo n).2
  velocities := Glide.velocities (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  κ := κ
  M := C
  pos := hk
  nonneg := hc
  coframes := F.adapted (angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2)
  regular := Probe.regular_calculation hk (e.variation n) (e.local_readout hε hb P n hk F hs)
  smoothQ := hs.on_sphere

end Twisted.Schedule.Spin.Adaptive.Active
end

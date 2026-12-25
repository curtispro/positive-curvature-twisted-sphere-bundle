import FamRayGeometry
import FamPassKoszulResult
import FamEndFrameJet

/-! Uniform control of the exact background curvature in the two
physical end frames, down to arbitrarily small positive depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted Filter Topology Schedule Spin
open TiltBound (depth Valid sample width)
open ScaledBlocks (mass)
open EndFrame (jet_brackets_pole select_chart E_local ready_eventual angular_eventual Z)

theorem uniform_back :
    ∃ b : ℝ, 0 < b ∧ ∀ {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active) {ε : ℝ} (he : Valid ε), ∀ᶠ n in atTop, ∀ j t, regular t →
      depth j t < b → ∀ q : Label, let p := Probe.side j (sample he e n (t,q.val))
                                    let w := FamCollar.weight ε (tolerance n) (depth j t)
                                    (∀ κ, Model κ (depth j t) w (fun v => p.B v v)) ∧
                                      ∀ v, 1/104 * mass (depth j t) w v ≤ p.B v v := by
  obtain ⟨b,δ,hb,hδ,hs⟩ := stable
  refine ⟨min b 1,lt_min hb zero_lt_one,?_⟩
  intro u ρ B Q Y e ε he
  filter_upwards [ready_eventual Y,angular_eventual Y δ hδ]
    with n hn ho j t ht ht' q
  have hx : 0 < depth j t := by
    cases j
    · exact ht.1
    · exact sub_pos.mpr ht.2
  obtain ⟨hb',h₁⟩ := lt_min_iff.mp ht'
  obtain ⟨c,x,hp,hc,_⟩ := select_chart e n j ht q h₁
  obtain ⟨a,d,hB,hD⟩ := jet_brackets_pole e hn hc ε (tolerance n) ht q hp
  have hχ := he.2 _ _ (tol_pos n) hx
  have hw := hχ.weight_pos (FamCollar.χ_pos ε (tolerance n) hx)
  have hu := hs _ hx hb'.le _ _ _ hχ hw _ (ho j (Metric10.Q (EndFrame.data Y n) j q))
  have hf := field_curvature e (ε:=fun _ => ε) (width he) tol_pos n ht q hp j hn hc
    _ a d (Z e n j c) (E_local e hn hc) hB hD hw
  exact ⟨fun κ => (funext hf).symm ▸ hu.1 κ,fun v => (hu.2 v).trans_eq (hf v).symm⟩

end Twisted.Inward
end

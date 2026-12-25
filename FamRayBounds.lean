import FamRayAxial
import FamPolarRowsEstimate
import FamRealMetricBands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}


theorem pos (ht : regular t) (j : Bool) : 0 < depth j t := by
  cases j
  · exact ht.1
  · exact sub_pos.mpr ht.2

theorem weight_pos (he : Valid ε) (hr : 0 < r) (hx : 0 < x) :
    0 < FamCollar.weight ε r x :=
  (he.2 r x hr hx).weight_pos (χ_pos ε r hx)

theorem axial :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active) {ε : ℝ} (he : Valid ε) (n : ℕ), EndFrame.Ready Y n →
    ∀ j t, regular t → depth j t < First9.width → ∀ q : Label,
      Axial C R (depth j t) (FamCollar.weight ε (tolerance n) (depth j t))
        (Probe.side j (sample he e n (t,q.val))) := by
  obtain ⟨C,R,hC,hR,h⟩ := EndFrame.uniform_radial
  refine ⟨C,R,hC,hR,?_⟩
  intro u ρ B Q Y e ε he n hn j t ht hd q
  obtain ⟨c,y,hp,hx,hj,hz⟩ := EndFrame.select_chart e n j ht q (by linarith [First9.width_spec.2.1])
  have ha := h e hn he (tol_pos n) hx hj (hz.trans_lt hd)
  rw [hz] at ha
  exact from_radial e (ε:=fun _ => ε) (width he) tol_pos n ht q hp j hn hx hC
    (weight_pos he (tol_pos n) (pos ht j)).le ha

def Back (x w : ℝ) (p : Probe) := ∀ k, Model k x w (fun v => p.B v v)

structure Local (C R x w : ℝ) (p : Probe) : Prop where
  back : Back x w p
  rows : Rows C x w p.H
  fixed : |p.fixed| ≤ R

theorem local_of_bounds {p : Probe} {C' w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : Axial C R x w p) (h₁ : Ordinary C' x p.H)
    (h₂ : p.H 5 5 = 0) (hb : Back x w p) : Local (max C C') R x w p := by
  refine ⟨hb,(h₁.increase (le_max_right _ _) hx).complete ?_ h₂,h.2⟩
  intro i j hi hj
  exact (h.1 i j hi hj).trans (by gcongr; exact le_max_left _ _)

theorem Local.mono {C' R' w : ℝ} {p : Probe} (h : Local C R x w p)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hc : C ≤ C') (hr : R ≤ R') : Local C' R' x w p :=
  ⟨h.back,raise_rows h.rows hx hw hc,h.fixed.trans hr⟩

end Twisted.Inward
end

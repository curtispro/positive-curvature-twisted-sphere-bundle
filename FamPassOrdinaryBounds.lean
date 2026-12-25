import FamPassOrdinaryProbe
import FamEndCombine

/-! Transfer the affine chart estimate to the actual probe on a closed
    collar, using a bounded affine representative adapted to its end. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Atlas Hopf Filter Topology Weighted Schedule Spin LeafChart
open Metric10.CoreRow (Axes)
open Metric10.PolarRows (H coordinates Ordinary ball)
open TiltBound (Valid depth width sample)

def ChartRows (u C δ : ℝ) : Prop :=
  ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < δ →
    ∀ W : Axes, (∀ i, EndFrame.frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) →
      Ordinary C (chartDepth c x) (coordinates (H (e.background n ε b) (e.first n) c x) W)

theorem ordinary_transfer {u C δ : ℝ} (hd : 0 < δ) (h : ChartRows u C δ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
      ∀ᶠ n in atTop, ∀ {ε : ℝ} (he : Valid ε), ∀ j t, regular t → depth j t ≤ a → ∀ q : Label,
        Ordinary C (depth j t) (Probe.side j (sample he e n (t,q.val))).H := by
  obtain ⟨b,hb,hb₁,hc⟩ := chart_margin
  refine ⟨min b (δ/2),lt_min hb (half_pos hd),(min_le_left _ _).trans_lt hb₁,?_⟩
  intro ρ B Q Y e
  filter_upwards [h e,EndFrame.ready_eventual Y] with n hn hr ε he j t ht hz q
  obtain ⟨c,x,hx,hp,hs,hj,h₁⟩ := bounded_chart e n ht q j hb₁ hc (hz.trans (min_le_left _ _))
  subst j
  obtain ⟨W,hW,h₂⟩ := unit_axes e (ε:=fun _ => ε) (width he) tol_pos n ht q hp c.2 hr hs
  have hδ : chartDepth c x < δ :=
    h₁.trans_lt ((hz.trans (min_le_right _ _)).trans_lt (half_lt_self hd))
  have hw := hn he (tol_pos n) c x hx hs.1 hδ W hW
  rw [h₁,h₂] at hw
  exact hw

end Twisted.Inward
end

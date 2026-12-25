import FamEndPatches
import FamCodaKernel
import FamRealMetricCover
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
open scoped ContDiff
variable {ε r t x D κ C a R u ρ B : ℝ}

theorem raise_rows {x w : ℝ} {H : Six → Six → ℝ} (h : Rows C x w H)
    (hx : 0 ≤ x) (hw : 0 ≤ w) {C' : ℝ} (hc : C ≤ C') : Rows C' x w H :=
  ⟨fun i j => (h.all i j).trans hc,
    fun i j hi hj => (h.mixed i j hi hj).trans (by gcongr),
    fun i j hi hj => (h.radial i j hi hj).trans (by gcongr),h.flat⟩

theorem AtEnd.mono {i : Bool} {p : Probe} (h : AtEnd D C R ε r x i p)
    (he : Valid ε) (hr : 0 < r) (hx : 0 < x)
    {C' R' : ℝ} (hc : C ≤ C') (hR : R ≤ R') : AtEnd D C' R' ε r x i p := by
  obtain ⟨⟨e⟩,h'⟩ := h
  have hw := (he.2 r x hr hx).weight_pos (χ_pos ε r hx)
  exact ⟨⟨{e with rows := raise_rows e.rows hx.le hw.le hc}⟩,h'.trans hR⟩

theorem Middle.mono {p : Probe} (h : Middle κ C R p)
    {κ' C' R' : ℝ} (hk : κ' ≤ κ) (hc : C ≤ C') (hR : R ≤ R') : Middle κ' C' R' p :=
  ⟨fun v => (mul_le_mul_of_nonneg_right hk (show 0 ≤ mass 1 1 v by unfold mass; positivity)).trans
    (h.1 v),raise_rows h.2.1 zero_le_one zero_le_one hc,h.2.2.trans hR⟩

def width (he : Valid ε) (_ : ℕ) : 0 < ε := he.1

def sample {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (he : Valid ε) (e : Y.Active) :=
  Actual.probe e (ε:=fun _ => ε) (width he) tol_pos

def Centers (u ρ κ C ε : ℝ) : Prop :=
  ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ c p, p ∈ Metric.closedBall (0 : Atlas.X) 1 → Atlas.w p = 0 →
      Nonempty (Coframe (e.background n ε (tolerance n)) (e.first n) κ C c p)

def EndControl (u ρ D C R a : ℝ) (he : Valid ε) : Prop :=
  ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ i t, regular t → depth i t ≤ a → ∀ q : Label,
      AtEnd D C R ε (tolerance n) (depth i t) i (sample he e n (t,q.val))

def MidControl (u ρ κ C R a : ℝ) (he : Valid ε) : Prop :=
  ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ t, regular t → a/2 ≤ t → a/2 ≤ Real.pi - t → ∀ q : Label,
      Middle κ C R (sample he e n (t,q.val))

theorem combine {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) (he : Valid ε) (hm : EndMargin Geo.base ρ) (hk : 0 < κ) (hc : 0 ≤ C)
    (hD : 0 ≤ D) (ha : Small D a) (hz : Centers u ρ κ C ε)
    (h : ∀ᶠ n in atTop, Regions D C κ R a ε (tolerance n) (sample he e n)) :
    Atlas.StandardTarget := by
  refine e.estimated (ε:=fun _ => ε) (width he) tol_pos hm tol_limit hk hc ?_
  filter_upwards [h, hz e, Actual.kills_eventual e (ε:=fun _ => ε) (width he) tol_pos]
    with n hn h₀ h₁
  exact ⟨h₀,h₁,fun _ ht => hn.bound ha ht,fun _ ht => hn.patches he (tol_pos n) hD ha ht⟩

end Twisted.TiltBound
end

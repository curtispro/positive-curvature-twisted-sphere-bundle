import FamTiltBoundModel
import FamActualTest

/-! The two end intervals and the fixed middle interval give a local
positive lower weight everywhere on the cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
open scoped ContDiff
variable {ε r t x D κ C a : ℝ}

def Valid (ε : ℝ) :=
  0 < ε ∧ ∀ r x : ℝ, 0 < r → 0 < x →
    Cutoff (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x)

theorem exists_valid : ∃ ε, Valid ε := by
  obtain ⟨ε,hε,h⟩ := χ_cutoff
  exact ⟨ε,hε,h ε hε le_rfl⟩

theorem weight_cont (he : 0 < ε) (hr : 0 < r) : Continuous (FamCollar.weight ε r) := by
  have h := χ_smooth he hr
  have hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dot f) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp hf).2
  exact (h.continuous.add (hd h).continuous).add (hd (hd h)).continuous.abs

structure EndEntries (D C ε r x : ℝ) (p : Probe) where
  K : ℝ
  U : ℝ
  V : ℝ
  k : ℝ
  l : ℝ
  A : Mat
  E : Mat
  near : Near (1/5120) K U V k l
  errors : Remainders D x (FamCollar.weight ε r x) A E
  back : ∀ v, p.B v v = leading x (χ ε r x) (dot (χ ε r) x)
    (dot (dot (χ ε r)) x) K U V k l v + perturbation (A+E) v
  rows : Rows C x (FamCollar.weight ε r x) p.H

def Small (D a : ℝ) :=
  0 < a ∧ a ≤ 1 ∧ ∀ x, 0 < x → x ≤ a → 1/5120+3*D*x^2 ≤ 1/2560

theorem shrink (hD : 0 ≤ D) {b : ℝ} (hb : 0 < b) : ∃ a, Small D a ∧ a < b := by
  obtain ⟨x,hx,h⟩ := uniform D hD
  refine ⟨min (min x 1) (b/2),⟨by positivity,by simp,?_⟩,
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb)⟩
  intro y hy hy'
  exact h y hy (hy'.trans ((min_le_left _ _).trans (min_le_left _ _)))

theorem EndEntries.model {p : Probe} (e : EndEntries D C ε r x p)
    (he : Valid ε) (hr : 0 < r) (hD : 0 ≤ D) (ha : Small D a)
    (hx : 0 < x) (hu : x ≤ a) (κ : ℝ) :
    Model κ x (FamCollar.weight ε r x) (fun v => p.B v v) ∧
    ∀ v, 1/104 * mass x (FamCollar.weight ε r x) v ≤ p.B v v := by
  have h := he.2 r x hr hx
  exact collar h (h.weight_pos (χ_pos ε r hx)) hx e.near e.errors hD (ha.2.2 x hx hu) e.back κ

def EndEntries.weights {p : Probe} (e : EndEntries D C ε r x p)
    (he : Valid ε) (hr : 0 < r) (hD : 0 ≤ D) (ha : Small D a)
    (hx : 0 < x) (hu : x ≤ a) (κ : ℝ) {η : ℝ} (h : η ≤ x) (h' : η ≤ FamCollar.weight ε r x) :
    Weights κ C η p :=
  ⟨x,FamCollar.weight ε r x,⟨h,hu.trans ha.2.1⟩,⟨h',(he.2 r x hr hx).bounded⟩,
    (e.model he hr hD ha hx hu κ).1,e.rows⟩

end Twisted.TiltBound
end

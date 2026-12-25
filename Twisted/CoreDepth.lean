import Twisted.HopfCoords
import Twisted.AtanSquare
import Twisted.PolarExtension

/-! Smooth squared depth in the two types of fiber charts. The argument
works for any change of the angular gluing that leaves the radius fixed. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff

def fiberSquare (c : Chart) (p : X) : ℝ :=
  if c.2 then Complex.normSq (w p) / (1 + Complex.normSq (z p))
  else (1 + Complex.normSq (z p)) * Complex.normSq (w p)

theorem fiberSquare_nonneg (c : Chart) (p : X) : 0 ≤ fiberSquare c p := by
  have hz := Complex.normSq_nonneg (z p)
  have hw := Complex.normSq_nonneg (w p)
  unfold fiberSquare
  split <;> positivity

theorem fiberSquare_smooth (c : Chart) : ContDiff ℝ ∞ (fiberSquare c) := by
  have ha := normSq_smooth.comp z_smooth
  have hb := normSq_smooth.comp w_smooth
  have hh : ∀ y : X, (1:ℝ) + Complex.normSq (z y) ≠ 0 := fun y =>
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
  rcases c with ⟨u,_|_⟩
  · exact (contDiff_const.add ha).mul hb
  · exact hb.div (contDiff_const.add ha) hh

def chartDepth (c : Chart) (p : X) : ℝ := 2 * Real.arctan (Real.sqrt (fiberSquare c p))

theorem chartDepth_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    chartDepth c p = if c.2 then Real.pi - time c p else time c p := by
  have h := (radius_pos c hw).le
  rcases c with ⟨u,_|_⟩
  · simp only [chartDepth, fiberSquare, Bool.false_eq_true, if_false,
      ← radius_sq_finite u p, Real.sqrt_sq h, time]
  · simp only [chartDepth, fiberSquare, if_true, ← radius_inv_sq_recip u p,
      Real.sqrt_sq (inv_nonneg.mpr h), time_recip hw]

theorem chartDepth_zero (c : Chart) {p : X} (hw : w p = 0) :
    chartDepth c p = 0 := by
  simp [chartDepth, fiberSquare, hw]

theorem chartDepth_small (c : Chart) {p : X} (hw : w p = 0) :
    ∀ᶠ y in 𝓝 p, chartDepth c y < Real.pi / 2 := by
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  exact hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; exact Real.pi_div_two_pos))

/-- These equalities refer only to the radial coordinate. They allow an
arbitrary smooth change of the angular labels and their derivatives. -/
structure RadialCharts {b : Cylinder} (r : OrbitCoordinates b) : Prop where
  none : ∀ {c p}, r.read c p = Option.none ↔ w p = 0
  radial : ∀ {c p}, w p ≠ 0 → r.radialTime c p = time c p

theorem RadialCharts.depth_eq {b : Cylinder} {r : OrbitCoordinates b}
    (h : RadialCharts r) {c : Chart} {p : X} (hp : r.read c p = Option.none) :
    ∀ᶠ y in 𝓝 p, r.depth c y = chartDepth c y := by
  filter_upwards [chartDepth_small c (h.none.mp hp)] with y hy
  by_cases hw : w y = 0
  · simp [OrbitCoordinates.depth, OrbitCoordinates.radialTime, h.none.mpr hw,
      chartDepth_zero c hw, Real.pi_pos.le]
  rw [chartDepth_eq c hw] at hy ⊢
  unfold OrbitCoordinates.depth
  rw [h.radial hw]
  split at hy <;> rename_i hi
  · rw [if_pos hi, min_eq_right (by linarith)]
  · rw [if_neg hi, min_eq_left (by linarith)]

theorem RadialCharts.core {b : Cylinder} {r : OrbitCoordinates b}
    (h : RadialCharts r) : r.CoreCharts := by
  intro c p hp n
  have hf : ContDiffAt ℝ n (fiberSquare c) p :=
    (contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt
  apply (contDiffAt_atanSquare hf (Eventually.of_forall (fiberSquare_nonneg c))).congr_of_eventuallyEq
  filter_upwards [h.depth_eq hp] with y hy
  exact congrArg (fun x : ℝ => x^2) hy

end Twisted.Hopf
end

import FamPassReading

/-! The actual positive-definite nonround background in the fixed cylinder frame.
At each regular time the flattening is eventually absent on a neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul Background
open scoped ContDiff

def metricSix (a b : ℝ → ℝ) (w : ℝ × Six × Six) : ℝ :=
  let t := w.1
  let x := w.2.1
  let y := w.2.2
  x.1 * y.1 + x.2.1 * y.2.1 +
    (1-ramp t) * (a t * (x.2.2.1 * y.2.2.1) +
      fSquared t * (x.2.2.2.1 * y.2.2.2.1)) +
    ramp t * (b t * (x.2.2.2.2.1 * y.2.2.2.2.1) +
      fSquared (Real.pi-t) * (x.2.2.2.2.2 * y.2.2.2.2.2))

def metricBoth (ε r : ℝ) := metricSix (Metric10.coeff ε r)
  (fun t => Metric10.coeff ε r (Real.pi-t))

def metricCore := metricSix (fun t => fSquared (Real.pi-t)) fSquared

theorem metricSix_smooth {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (metricSix a b) := by
  have h := ramp_smooth
  have hf := Metric10.f_smooth
  unfold metricSix
  fun_prop

theorem metricBoth_smooth {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    ContDiff ℝ ∞ (metricBoth ε r) :=
  metricSix_smooth (Metric10.coeff_smooth he hr)
    ((Metric10.coeff_smooth he hr).comp (contDiff_const.sub contDiff_id))

theorem metricCore_smooth : ContDiff ℝ ∞ metricCore :=
  metricSix_smooth (Metric10.f_smooth.comp (contDiff_const.sub contDiff_id)) Metric10.f_smooth

theorem metric_core {ε r t : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hl : r ≤ t) (hu : r ≤ Real.pi-t) (x y : Six) :
    metricBoth ε r (t,x,y) = metricCore (t,x,y) := by
  simp only [metricBoth,metricCore,metricSix,Metric10.coeff,FamCollar.χ_one he hr hl,
    FamCollar.χ_one he hr hu,defect,mul_one,sub_sub_cancel]

theorem metric_ref {t : ℝ} (ht : regular t) (q : Label) (i j : Idx) :
    metricCore (t,sixUnit i,sixUnit j) = atR ht q (back i j) := by
  have hf : fSquared t = PolarCalculation.f₁ t ^ 2 := (PolarCalculation.f₁_orbit ht).symm
  have hg : fSquared (Real.pi-t) = PolarCalculation.f₂ t ^ 2 :=
    (PolarCalculation.f₁_orbit (Gauge9.reflected_regular ht)).symm
  fin_cases i <;> fin_cases j <;> simp [metricCore,metricSix,sixUnit,unitFrame,back,hf,hg] <;> ring

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def metricAt (n : ℕ) (ε r : ℝ) (i j : Idx) (x : Domain) :=
  metricBoth ε r (x.1,sixAt Y n i x,sixAt Y n j x)

theorem metricAt_smooth (n : ℕ) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (i j : Idx) :
    ContDiff ℝ ∞ (metricAt Y n ε r i j) :=
  (metricBoth_smooth he hr).comp (contDiff_fst.prodMk
    ((sixAt_smooth Y n i).prodMk (sixAt_smooth Y n j)))

theorem metricAt_eq (n : ℕ) (ε r t : ℝ) (q : Label) (i j : Idx) :
    metricAt Y n ε r i j (t,q.val) = Metric10.forms
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) ε r (t,q.val)
        (frameVelocity q i) (frameVelocity q j) := by
  simp only [metricAt,metricBoth,metricSix,sixAt,six,evalSix,
    show velocity i (t,q.val) = frameVelocity q i from rfl,
    show velocity j (t,q.val) = frameVelocity q j from rfl,
    rightMap_eq,rightMap_deriv,Metric10.forms_apply,vert,Gluing.restrict]
  rfl

end Twisted.Pass
end

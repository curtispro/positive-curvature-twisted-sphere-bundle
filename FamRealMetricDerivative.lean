import FamRealMetricPatch

/-! Differentiation of the metric and its Christoffel symbols in a
    moving frame on a five-dimensional ambient parameter space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff
variable {g h : Atlas.Tensor} {z : Domain} {F U V W : Domain → X}

structure Scalar (i : Idx) (z : Domain) (f : Domain → ℝ) (r : ℝ) : Prop where
  diff : DifferentiableAt ℝ f z
  eq : d i f z = r

namespace Scalar
variable {i : Idx} {f k : Domain → ℝ} {a b : ℝ}

theorem add (hf : Scalar i z f a) (hg : Scalar i z k b) :
    Scalar i z (fun y => f y + k y) (a+b) := by
  refine ⟨hf.diff.fun_add hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold d
  rw [fderiv_fun_add hf.diff hg.diff]
  rfl

theorem sub (hf : Scalar i z f a) (hg : Scalar i z k b) :
    Scalar i z (fun y => f y - k y) (a-b) := by
  refine ⟨hf.diff.fun_sub hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold d
  rw [fderiv_fun_sub hf.diff hg.diff]
  rfl

theorem half (hf : Scalar i z f a) : Scalar i z (fun y => f y / 2) (a/2) := by
  simp only [div_eq_mul_inv]
  refine ⟨hf.diff.mul_const _,?_⟩
  rw [← hf.eq]
  unfold d
  rw [fderiv_fun_mul hf.diff (differentiableAt_const _)]
  simp [mul_comm]

end Scalar

variable (hg : IsMetric g h) (c : Chart) (i : Idx) (hF : ContDiffAt ℝ ∞ F z)
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) (hW : ContDiffAt ℝ ∞ W z)

include hg hF hU hV in
theorem Dmetric :
    Scalar i z (fun y => coordinateForm g c (F y) (U y) (V y))
      (firstD g c (F z) (U z) (V z) (d i F z) +
        coordinateForm g c (F z) (d i U z) (V z) +
        coordinateForm g c (F z) (U z) (d i V z)) := by
  have hd := ((((hg.coordinateForm_smooth c).differentiable (by simp)
    (F z)).hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hU.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hV.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  unfold d
  rw [he]
  simp [firstD]
  ring

include hg hF hU hV hW in
theorem Dfirst :
    Scalar i z (fun y => firstD g c (F y) (U y) (V y) (W y))
      (secondD g c (F z) (U z) (V z) (W z) (d i F z) +
       firstD g c (F z) (U z) (V z) (d i W z) +
       firstD g c (F z) (d i U z) (V z) (W z) +
       firstD g c (F z) (U z) (d i V z) (W z)) := by
  have hh := ((hg.coordinateForm_smooth c).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have hd := ((((hh (F z)).hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hW.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hU.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hV.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  unfold d firstD
  rw [he]
  simp [secondD]
  ring

def dChrist (g : Atlas.Tensor) (c : Chart) (x a b u r : X) :=
  (secondD g c x b u a r + secondD g c x a u b r - secondD g c x a b u r)/2

include hg hF hU hV hW in
theorem Dgamma :
    Scalar i z (fun y => mixedGamma g c (F y) (U y) (V y) (W y))
      (dChrist g c (F z) (U z) (V z) (W z) (d i F z) +
       mixedGamma g c (F z) (d i U z) (V z) (W z) +
       mixedGamma g c (F z) (U z) (d i V z) (W z) +
       mixedGamma g c (F z) (U z) (V z) (d i W z)) := by
  have h₁ := Dfirst hg c i hF hV hW hU
  have h₂ := Dfirst hg c i hF hU hW hV
  have h₃ := Dfirst hg c i hF hU hV hW
  convert ((h₁.add h₂).sub h₃).half using 1
  unfold mixedGamma dChrist
  ring

end Twisted.PacketChart
end

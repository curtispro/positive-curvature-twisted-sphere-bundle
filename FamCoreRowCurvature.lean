import FamCoreRowData
/- Reflection interchanges the tensors at deformation parameters ±1.
   At the core the inverse metric is constant in that parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


abbrev Four := I4 → I4 → I4 → I4 → ℝ

def R (g h : Atlas.Tensor) (c : Chart) (x : X) (s : ℝ) : Four :=
  curvature (family g h 0 s) (inverseField (family g h 0 s)) c x

def changeR (g h : Atlas.Tensor) (c : Chart) (x : X) : Four :=
  fun i j k l => (R g h c x 1 i j k l - R g h c x (-1) i j k l)/2

namespace Parity
variable {g h : Atlas.Tensor} {c : Chart} {x : X} (d : Parity g h c x)
include d

lemma family_var (s : ℝ) : Variation (family g h 0 s) :=
  Variation.family_tensor d.metric.variation d.variation zero_variation s

lemma dg_pm (i j k : I4) :
    dg (family g h 0 (-1)) c x i j k =
    sign i * sign j * sign k * dg (family g h 0 1) c x i j k := by
  rw [← d.pencil_jets.matrices.2.1]
  have h₁ := contDiff_infty.mpr ((d.family_var 1).smooth c i j)
  simpa only [flip_at_core d.core] using pd_flip h₁ (sign i * sign j) k x

lemma ddg_pm (i j k l : I4) :
    ddg (family g h 0 (-1)) c x i j k l =
    sign i * sign j * sign k * sign l * ddg (family g h 0 1) c x i j k l := by
  rw [← d.pencil_jets.matrices.2.2]
  have h₁ := contDiff_infty.mpr ((d.family_var 1).smooth c i j)
  simpa only [flip_at_core d.core] using dd_flip h₁ (sign i * sign j) k l x

lemma gamma_pm (i j k : I4) :
    christoffel (family g h 0 (-1)) c x i j k =
    sign i * sign j * sign k * christoffel (family g h 0 1) c x i j k := by
  simp only [christoffel,d.dg_pm]
  ring

lemma contract_pm (i j k l : I4) :
    contract (family g h 0 (-1)) (inverseField g) c x i j k l =
    sign i * sign j * sign k * sign l * contract (family g h 0 1) (inverseField g) c x i j k l := by
  simp only [contract,d.gamma_pm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  conv_rhs => rw [← d.inv_fixed a b]
  ring

lemma R_pm (i j k l : I4) :
    R g h c x (-1) i j k l = sign i * sign j * sign k * sign l * R g h c x 1 i j k l := by
  unfold R curvature
  have hv (s : ℝ) (i j k l : I4) :
      contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l =
      contract (family g h 0 s) (inverseField g) c x i j k l := by simp only [contract,d.inv_frozen]
  simp only [hv,d.ddg_pm,d.contract_pm]
  ring

lemma change_odd (i j k l : I4) :
    sign i * sign j * sign k * sign l * changeR g h c x i j k l = -changeR g h c x i j k l := by
  have ht : (sign i * sign j * sign k * sign l)^2=1 := by
    simp only [mul_pow];simp only [sq,flip_sign,mul_one]
  rw [changeR,d.R_pm]
  linear_combination -R g h c x 1 i j k l / 2 * ht

lemma change_left (i j k l : I4) :
    changeR g h c x j i k l = -changeR g h c x i j k l := by
  have hc (s : ℝ) : R g h c x s j i k l = -R g h c x s i j k l :=
    curvature_swap_first _ (inverseField_symm_at ((d.family_var s).symmetry c x)) i j k l
  rw [changeR,changeR,hc,hc]
  ring

omit d in
lemma change_right (i j k l : I4) :
    changeR g h c x i j l k = -changeR g h c x i j k l := by
  have hc (s : ℝ) : R g h c x s i j l k = -R g h c x s i j k l :=
    curvature_swap_last _ _ _ _ i j k l
  rw [changeR,changeR,hc,hc]
  ring

end Parity

end Twisted.Metric10.CoreRow
end

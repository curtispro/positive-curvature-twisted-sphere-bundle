import Twisted.ChartCurvature
import Twisted.StandardBridge

/-!
# Comparison with the Levi-Civita connection in an arbitrary surface chart
The metric is the input. Its connection terms are characterized uniquely by
torsion freeness and metric compatibility in commuting coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.LC
open scoped ContDiff
variable {g h : Tensor} {c : Chart} {p : X}

abbrev Symbols := X → X → X → X

def LeviCivita (g : Tensor) (c : Chart) (A : Symbols) : Prop :=
  (∀ p i j, A p i j = A p j i) ∧
  ∀ p i j k, firstD g c p j k i =
    coordinateForm g c p k (A p i j) + coordinateForm g c p j (A p i k)

theorem canonical (hg : IsMetric g h) (c : Chart) :
    LeviCivita g c (gammaVec g h c) := by
  constructor
  · intro p i j
    apply hg.eq_of_pairings c p
    intro k
    rw [gammaVec_pair hg, gammaVec_pair hg]
    unfold mixedGamma
    rw [firstD_swap hg c p i j k]
    ring
  · intro p i j k
    rw [gammaVec_pair hg, gammaVec_pair hg]
    unfold mixedGamma
    rw [firstD_swap hg c p k j i]
    ring

theorem unique (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A) :
    A = gammaVec g h c := by
  funext p i j
  apply hg.eq_of_pairings c p
  intro k
  rw [gammaVec_pair hg, mixedGamma, ha.2, ha.2, ha.2, ha.1 p j i, ha.1 p k i, ha.1 p k j]
  ring

def nabla (A : Symbols) (U V : X → X) (p : X) : X :=
  fderiv ℝ V p (U p) + A p (U p) (V p)

theorem torsion {A : Symbols} (ha : LeviCivita g c A) (U V : X → X) (p : X) :
    nabla A U V p - nabla A V U p = fderiv ℝ V p (U p) - fderiv ℝ U p (V p) := by
  rw [nabla, nabla, ha.1 p (V p) (U p)]
  abel

theorem compatible {A : Symbols} (hg : IsMetric g h) (ha : LeviCivita g c A)
    (U V W : X → X) (hv : DifferentiableAt ℝ V p) (hw : DifferentiableAt ℝ W p) :
    fderiv ℝ (fun y => coordinateForm g c y (V y) (W y)) p (U p) =
    coordinateForm g c p (nabla A U V p) (W p) +
      coordinateForm g c p (V p) (nabla A U W p) := by
  have hf := (hg.coordinateForm_smooth c).differentiable (by simp) p
  rw [((hf.hasFDerivAt.clm_apply hv.hasFDerivAt).clm_apply hw.hasFDerivAt).fderiv]
  simp only [nabla, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [← firstD]
  rw [ha.2 p (U p) (V p) (W p), form_symm hg c p (A p (U p) (V p)) (W p)]
  ring

theorem first_regular (hg : IsMetric g h) (c : Chart) (p a b w : X) :
    DifferentiableAt ℝ (fun y => firstD g c y a b w) p := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  exact ((hf.clm_apply (differentiableAt_const w)).clm_apply
    (differentiableAt_const a)).clm_apply (differentiableAt_const b)

theorem first_deriv (hg : IsMetric g h) (c : Chart) (p a b w z : X) :
    fderiv ℝ (fun y => firstD g c y a b w) p z = secondD g c p a b w z := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  unfold firstD
  rw [(((hf.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).clm_apply
    (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv]
  simp [secondD]

theorem gamma_regular (hg : IsMetric g h) (c : Chart) (p i j : X) :
    DifferentiableAt ℝ (fun y => gammaVec g h c y i j) p := by
  have hh : ∀ a b, DifferentiableAt ℝ (fun y => h c y a b) p := by
    intro a b
    have hh := inverse_contDiffAt (M := matrixAt g c) (n:=1) (x:=p)
      (fun m n => (hg.smooth c m n 1).contDiffAt) (hg.posDef c p).det_pos.ne' a b
    change ContDiffAt ℝ 1 (fun y => inverseField g c y a b) p at hh
    rw [hg.inverse_eq] at hh
    exact hh.differentiableAt le_rfl
  apply differentiableAt_pi.mpr
  intro a
  unfold gammaVec raiseVec
  apply DifferentiableAt.fun_sum
  intro b _
  apply (hh a b).mul
  unfold mixedGamma
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul_const
  exact ((first_regular hg c p j (e b) i).add
    (first_regular hg c p i (e b) j)).sub (first_regular hg c p i j (e b))

end Twisted.Atlas.LC
end

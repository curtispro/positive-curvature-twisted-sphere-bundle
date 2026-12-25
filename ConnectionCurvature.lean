import ConnectionAtlas
import Twisted.Solution

/-! Compute curvature by iterating ∇ on commuting constant coordinate fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.LC
open scoped ContDiff
variable {g h : Tensor} {c : Chart} {p : X}

def flatField (u : X) : X → X := fun _ => u

theorem constant (A : Symbols) (u v : X) :
    nabla A (flatField u) (flatField v) = fun y => A y u v := by
  funext y
  unfold nabla flatField
  simp

/-- R(i,j)l = ∇ᵢ∇ⱼl − ∇ⱼ∇ᵢl for the commuting extensions. -/
def commutator (A : Symbols) (p i j l : X) : X :=
  nabla A (flatField i) (nabla A (flatField j) (flatField l)) p -
    nabla A (flatField j) (nabla A (flatField i) (flatField l)) p

theorem lower_nested (hg : IsMetric g h) (c : Chart) (p i j k l : X) :
    coordinateForm g c p k
      (nabla (gammaVec g h c) (flatField i)
        (nabla (gammaVec g h c) (flatField j) (flatField l)) p) =
    fderiv ℝ (fun y => mixedGamma g c y j l k) p i - gammaPair g h c p i k j l := by
  have h1 := compatible hg (canonical hg c) (flatField i) (flatField k)
    (fun y => gammaVec g h c y j l) (p:=p) (differentiableAt_const k)
    (gamma_regular hg c p j l)
  rw [constant] at h1
  simp only [flatField, gammaVec_pair hg] at h1
  rw [constant, gammaPair_flip hg c p i k, gammaPair, h1]
  ring

theorem mixed_deriv (hg : IsMetric g h) (c : Chart) (p j l k i : X) :
    fderiv ℝ (fun y => mixedGamma g c y j l k) p i =
      (secondD g c p l k j i + secondD g c p j k l i -
        secondD g c p j l k i) / 2 := by
  have a := (first_regular hg c p l k j).hasFDerivAt
  have b := (first_regular hg c p j k l).hasFDerivAt
  have d := (first_regular hg c p j l k).hasFDerivAt
  unfold mixedGamma
  simp only [div_eq_mul_inv]
  rw [(((a.fun_add b).fun_sub d).mul_const (2:ℝ)⁻¹).fderiv]
  simp [first_deriv hg, mul_comm]

theorem swapD (hg : IsMetric g h) (c : Chart) (p a b i j : X) :
    secondD g c p a b i j = secondD g c p a b j i := by
  have hf := (contDiff_infty.mp (hg.coordinateForm_smooth c) 2).contDiffAt (x:=p)
  unfold secondD
  rw [hf.isSymmSndFDerivAt (by norm_num) j i]

theorem lower_commutator (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A)
    (p i j k l : X) :
    coordinateForm g c p k (commutator A p i j l) =
      curvLin g c p i j k l + curvQuad g h c p i j k l := by
  rw [unique hg ha, commutator, map_sub, lower_nested hg, lower_nested hg, mixed_deriv hg,
      mixed_deriv hg, curvLin, curvQuad]
  simp only [swapD hg, gammaPair_flip hg]
  ring

def sectional (g : Tensor) (c : Chart) (A : Symbols) (p u v : X) : ℝ :=
  coordinateForm g c p u (commutator A p u v v) / areaSquared g c p u v

theorem section_eq (hg : IsMetric g h) {A : Symbols} (ha : LeviCivita g c A)
    (p u v : X) :
    sectional g c A p u v = sectionalAt g h c p u v := by
  rw [sectional, lower_commutator hg ha, sectionalAt_directional hg]

end Twisted.Atlas.LC
end

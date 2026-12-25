import Twisted.ChartTensors
import Twisted.ChartLinear

/-!
# Raising Christoffel symbols and expanding the quadratic curvature term

The inverse matrix raises the last slot of a Christoffel symbol. First
check this against the metric on every vector, then evaluate the two
quadratic contractions on the coordinate basis.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

variable {g h : Tensor}

theorem mixedGamma_last (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, a k * mixedGamma g c p i j (e k) := by
  calc
    _ = mixedGamma g c p i j (∑ k : I4, a k • e k) := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem raiseVec_pair (hg : IsMetric g h) (c : Chart) (p a : X) (F : X → ℝ) :
    coordinateForm g c p a (raiseVec h c p F) = ∑ k : I4, a k * F (e k) := by
  rw [coordinateForm_eval, eval]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ j : I4, ∑ l : I4, g c p k j * h c p j l * (a k * F (e l)) := by
      unfold raiseVec
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hg.inverse]
      simp

theorem gammaVec_pair (hg : IsMetric g h) (c : Chart) (p i j a : X) :
    coordinateForm g c p a (gammaVec g h c p i j) = mixedGamma g c p i j a := by
  rw [gammaVec,raiseVec_pair hg,← mixedGamma_last]

theorem mixedGamma_first (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, mixedGamma g c p (e k) j a * i k := by
  calc
    _ = mixedGamma g c p (∑ k : I4, i k • e k) j a := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring


theorem mixedGamma_second (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, mixedGamma g c p i (e k) a * j k := by
  calc
    _ = mixedGamma g c p i (∑ k : I4, j k • e k) a := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem gammaPair_flip (hg : IsMetric g h) (c : Chart) (p i j k l : X) :
    gammaPair g h c p i j k l = gammaPair g h c p k l i j := by
  unfold gammaPair
  rw [← gammaVec_pair hg, ← gammaVec_pair hg, coordinateForm_eval,
    coordinateForm_eval, hg.eval_symm]

private theorem pair_first (g h : Tensor) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p (e i) b d f * a i :=
  mixedGamma_first g c p a b (gammaVec g h c p d f)

private theorem pair_second (g h : Tensor) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a (e i) d f * b i :=
  mixedGamma_second g c p a b (gammaVec g h c p d f)

private theorem pair_third (hg : IsMetric g h) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a b (e i) f * d i := by
  rw [gammaPair_flip hg,pair_first]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaPair_flip hg]

private theorem pair_fourth (hg : IsMetric g h) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a b d (e i) * f i := by
  rw [gammaPair_flip hg,pair_second]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaPair_flip hg]

theorem mixedGamma_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j k : I4) :
    mixedGamma g c p (e i) (e j) (e k) = christoffel g c p i j k := by
  simp only [mixedGamma,firstD_basis hg,christoffel]

theorem gammaPair_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j k l : I4) :
    gammaPair g h c p (e i) (e j) (e k) (e l) = contract g h c p i j k l := by
  rw [gammaPair,mixedGamma_last,contract]
  simp only [gammaVec,raiseVec,mixedGamma_basis hg,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem curvQuad_expand (hg : IsMetric g h) (c : Chart) (p w x y z : X) :
    curvQuad g h c p w x y z = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      (contract g h c p i l j k - contract g h c p i k j l) * w i * x j * y k * z l := by
  calc
    _ = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
        curvQuad g h c p (e i) (e j) (e k) (e l) * w i * x j * y k * z l := by
      apply expand_four (curvQuad g h c p)
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_first g h c p a f b d, pair_first g h c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_third hg c p a f b d, pair_third hg c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_fourth hg c p a f b d, pair_second g h c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_second g h c p a f b d, pair_fourth hg c p a d b f]
    _ = _ := by simp only [curvQuad,gammaPair_basis hg]

theorem curvQuad_sum (hg : IsMetric g h) (c : Chart) (p u v : X) :
    curvQuad g h c p u v u v = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      (contract g h c p i l j k - contract g h c p i k j l) * u i * v j * u k * v l :=
  curvQuad_expand hg c p u v u v

end Twisted.Atlas
end

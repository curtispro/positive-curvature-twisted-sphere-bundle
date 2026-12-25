import FamRealMetricCurvature

/-! From ordered frame coefficients to arbitrary planes in the chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

def R4 (g h : Atlas.Tensor) (c : Chart) (x i j k l : X) :=
  curvLin g c x i j k l + curvQuad g h c x i j k l

variable {g h : Atlas.Tensor} (hg : IsMetric g h) (c : Chart) (x : X)
    (F : Domain → X) (z : Domain)

include hg in
theorem swap₁ (i j k l : X) :
    R4 g h c x i j k l = -R4 g h c x j i k l := by
  simp only [R4,curvLin,curvQuad,gammaPair_flip hg]
  ring

theorem swap₂ (i j k l : X) :
    R4 g h c x i j k l = -R4 g h c x i j l k := by
  simp only [R4,curvLin,curvQuad]
  ring

theorem linear₁ (v : PointVec) (j k l : X) :
    R4 g h c x (assemble F z v) j k l =
      ∑ a, v a * R4 g h c x (d a F z) j k l := by
  simp only [R4,curvLin,curvQuad,gammaPair,mixedGamma,firstD,secondD,assemble,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

include hg in
theorem linear₂ (v : PointVec) (i j l : X) :
    R4 g h c x i j (assemble F z v) l =
      ∑ a, v a * R4 g h c x i j (d a F z) l := by
  have he (k : X) : R4 g h c x i j k l =
      curvLin g c x i j k l + (gammaPair g h c x j k i l - gammaPair g h c x i k j l) := by
    rw [R4,curvQuad,gammaPair_flip hg c x i l]
  simp only [he,curvLin,gammaPair,mixedGamma,firstD,secondD,assemble,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem wedge_sum (A : Idx → Idx → ℝ) (hs : ∀ i j, A i j = -A j i) (v w : PointVec) :
    wedgeEval v w A = ∑ i, v i * ∑ j, w j * A i j := by
  have hz (i : Idx) : A i i = 0 := by linarith only [hs i i]
  simp only [wedgeEval,minor,Idx,Fin.sum_univ_four,hz,hs 1 0,hs 2 0,hs 3 0,hs 1 2,hs 1 3,hs 3 2]
  ring

theorem wedge_eval (P : X → X → ℝ) (hs : ∀ u v, P u v = -P v u)
    (hl : ∀ v w, P (assemble F z v) w = ∑ i, v i * P (d i F z) w)
    (v w : PointVec) :
    wedgeEval v w (fun i j => P (d i F z) (d j F z)) = P (assemble F z v) (assemble F z w) := by
  rw [wedge_sum _ (fun i j => hs (d i F z) (d j F z)),hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs (d i F z) (assemble F z w),hl]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs (d i F z),mul_neg]

namespace Link
variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label} {m : Form}
    (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
    (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
local notation "φ" => (fixedMap A c)
local notation "y" => (t,q.val)
include L ht hx hs hd

theorem square (v w : PointVec) :
    wedgeSquare v w (curv (read ht q m)) =
      R4 g (inverseField g) c (φ y) (assemble φ y v) (assemble φ y w)
        (assemble φ y v) (assemble φ y w) := by
  let f := R4 g (inverseField g) c (φ y)
  have hh (i j : Idx) :
      wedgeEval v w (curv (read ht q m) i j) =
        f (d i φ y) (d j φ y) (assemble φ y v) (assemble φ y w) := by
    have he : curv (read ht q m) i j = fun k l => f (d i φ y) (d j φ y) (d k φ y) (d l φ y) :=
      funext fun k => funext fun l => L.curvature ht hx hs hd i j k l
    rw [he]
    exact wedge_eval φ y (f (d i φ y) (d j φ y)) (swap₂ _ _ _ _) (fun p l =>
      linear₂ L.metric c _ φ y p _ _ l) v w
  simp only [wedgeSquare,hh]
  exact wedge_eval φ y (fun x u => f x u (assemble φ y v) (assemble φ y w))
    (fun _ _ => swap₁ L.metric _ _ _ _ _ _) (fun _ _ => linear₁ _ _ _ _ _ _ _ _) v w

end Link
end Twisted.PacketChart
end

import Twisted.ChartPullback
import Twisted.ChartQuadratic
import Twisted.ChartLinear
import Twisted.UnitRemainder

/-!
# Curvature under a change of chart

Nondegeneracy identifies the vector corresponding to each first-kind
Christoffel form. The second derivatives of a chart change contribute
to that vector. These contributions cancel those in the second derivatives
of the pulled-back metric. The third derivatives cancel by symmetry.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace Twisted.Atlas
open Filter Topology
open scoped ContDiff

variable {g h : Tensor} {c d : Chart} {p q : X} {F : X → X}

theorem IsMetric.eq_of_pairings (hg : IsMetric g h) (c : Chart) (p : X) {u v : X}
    (he : ∀ w, coordinateForm g c p w u = coordinateForm g c p w v) : u = v := by
  by_contra hn
  have ht := hg.definite c p (u - v) (sub_ne_zero.mpr hn)
  rw [← coordinateForm_eval, map_sub, he, sub_self] at ht
  exact (lt_irrefl (0 : ℝ)) ht

theorem gammaVec_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (a b : X) :
    transD F p (gammaVec g h c p a b) =
      gammaVec g h d (F p) (transD F p a) (transD F p b) + transH F p a b := by
  apply hg.eq_of_pairings d (F p)
  intro y
  obtain ⟨w,rfl⟩ := hs y
  have hm := mixedGamma_change hg hf he a b w
  unfold PreservesForm at he
  change coordinateForm g d (F p) (transD F p w) _ = coordinateForm g d (F p) (transD F p w) _
  rw [← he.self_of_nhds w, gammaVec_pair hg, map_add, gammaVec_pair hg]
  exact hm

theorem gammaPair_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (a b r t : X) :
    let L := transD F p
    let H := transH F p
    gammaPair g h c p a b r t =
      gammaPair g h d (F p) (L a) (L b) (L r) (L t) +
      mixedGamma g d (F p) (L a) (L b) (H r t) +
      mixedGamma g d (F p) (L r) (L t) (H a b) +
      coordinateForm g d (F p) (H r t) (H a b) := by
  dsimp only [gammaPair]
  rw [mixedGamma_change hg hf he, gammaVec_change hg hf he hs, ← gammaVec_pair hg d,
    map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    form_symm hg d (F p) (gammaVec g h d (F p) (transD F p r) (transD F p t))
      (transH F p a b)]
  simp only [gammaVec_pair hg]
  ring

set_option maxHeartbeats 2800000 in
theorem curvature_directional_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (i j k l : X) :
    let L := transD F p
    curvLin g c p i j k l + curvQuad g h c p i j k l =
      curvLin g d (F p) (L i) (L j) (L k) (L l) +
      curvQuad g h d (F p) (L i) (L j) (L k) (L l) := by
  simp only [curvLin, curvQuad, secondD_change hg hf he, gammaPair_change hg hf he hs]
  simp only [mixedGamma, transH_swap hf, transT_swap12 hf, transT_swap23 hf,
    form_symm hg d (F p), firstD_swap hg d (F p)]
  ring

theorem sectionalAt_directional (hg : IsMetric g h) (c : Chart) (p u v : X) :
    sectionalAt g h c p u v =
      (curvLin g c p u v u v + curvQuad g h c p u v u v) / areaSquared g c p u v := by
  unfold sectionalAt
  rw [curvLin_sum hg, curvQuad_sum hg]
  simp only [← Finset.sum_add_distrib, ← add_mul, curvature, add_sub_assoc]

theorem sectionalAt_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d (F p) (transD F p u) (transD F p v) := by
  rw [sectionalAt_directional hg, sectionalAt_directional hg,
    curvature_directional_change hg hf he hs]
  unfold PreservesForm at he
  simp only [areaSquared, ← coordinateForm_eval, he.self_of_nhds]

theorem IsMetric.sectionalAt_on_overlap (hg : IsMetric g h) (ho : overlap c d p) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d (chartChange c d p)
        (fderiv ℝ (chartChange c d) p u) (fderiv ℝ (chartChange c d) p v) :=
  sectionalAt_change hg (by simpa using contDiffAt_infty.mp (chartChange_smooth ho) 3)
    (hg.transition.preservesForm ho) (chartChange_derivative_bijective ho).2 u v

theorem IsMetric.sectionalAt_samePoint (hg : IsMetric g h)
    (he : SamePoint c p d q) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d q (fderiv ℝ (chartChange c d) p u)
        (fderiv ℝ (chartChange c d) p v) := by
  obtain ⟨ho, rfl⟩ := samePoint_iff_change.mp he
  exact hg.sectionalAt_on_overlap ho u v


theorem Frame.independent_map (f : Frame) (L : X →L[ℝ] X) (hinj : Function.Injective L) :
    ∃ i j : I4, L f.u i * L f.v j ≠ L f.u j * L f.v i := by
  obtain ⟨a,b,hab⟩ := f.independent
  by_contra! hn
  have hz : L f.u = 0 := by
    funext i
    have he : L f.u i • f.v = L f.v i • f.u := by
      apply hinj
      rw [map_smul, map_smul]
      funext j
      change L f.u i * L f.v j = L f.v i * L f.u j
      rw [hn i j, mul_comm]
    have hmul : ∀ j, L f.u i * f.v j = L f.v i * f.u j := congrFun he
    have hd : L f.u i * (f.u a * f.v b - f.u b * f.v a) = 0 := by
      linear_combination f.u a * hmul b - f.u b * hmul a
    exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hab)
  have hu := hinj (hz.trans (map_zero L).symm)
  exact hab (by simp [hu])

def Frame.push (f : Frame) {d : Chart} {q : X} (he : SamePoint f.chart f.point d q) : Frame :=
  let L := fderiv ℝ (chartChange f.chart d) f.point
  ⟨d, q, L f.u, L f.v, f.independent_map L
    (chartChange_derivative_bijective (samePoint_iff_change.mp he).1).1⟩

theorem IsMetric.sec_push (hg : IsMetric g h) (f : Frame) (he : SamePoint f.chart f.point d q) :
    sec g h (f.push he) = sec g h f :=
  (hg.sectionalAt_samePoint he f.u f.v).symm

end Twisted.Atlas

namespace Twisted.Motion
open Atlas

/-- The bounded-chart transfer in the uniform remainder estimate is a
theorem of the atlas and requires no extra geometric input. -/
theorem chartCovariance : ChartCovariance := by
  intro g h hg f
  obtain ⟨d,q,he,hq⟩ := bounded_representative f.chart f.point
  exact ⟨f.push he, hq, he.symm, hg.sec_push f he⟩

end Twisted.Motion
end

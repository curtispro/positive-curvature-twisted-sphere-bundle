import FamPassChosen

/-! The nonround positive definite packet. Pushing the four spin velocities
into the selected chart gives linear independence by the inverse chart map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology

def tangentSum (q : Label) (v : PointVec) : Params := ∑ i, v i • frameVelocity q i

theorem tangentSum_frame (q : Label) (v : PointVec) :
    Relabel.frame q (tangentSum q v) = ⟨v 0,v 1,v 2,v 3⟩ := by
  have h := Hopf.σ₀_unit q
  unfold Hopf.σ₀ at h
  simp [tangentSum,Fin.sum_univ_four,frameVelocity,Relabel.frame,Relabel.Frame.mk.injEq,
    Hopf.σ₃,Hopf.σ₁,Hopf.σ₂,Hopf.generator,End8.generatorI,Gauge9.generatorJ]
  refine ⟨?_,?_,?_⟩
  · linear_combination v 1 * h
  · linear_combination v 2 * h
  · linear_combination v 3 * h

theorem tangentSum_nonzero (q : Label) {v : PointVec} (hv : v ≠ 0) :
    tangentSum q v ≠ 0 := by
  intro h
  have he := tangentSum_frame q v
  rw [h] at he
  simp [Relabel.frame,Relabel.Frame.mk.injEq,Hopf.σ₃,Hopf.σ₁,Hopf.σ₂] at he
  apply hv
  funext i
  fin_cases i
  · exact he.1.symm
  · exact he.2.1.symm
  · exact he.2.2.1.symm
  · exact he.2.2.2.symm

theorem tangentSum_orthogonal (q : Label) (v : PointVec) :
    q.val ⬝ᵥ (tangentSum q v).2 = 0 := by
  simp [tangentSum,Fin.sum_univ_four,frameVelocity,dotProduct,Hopf.generator,End8.generatorI,Gauge9.generatorJ]
  ring

theorem coLinear_sum (q : Label) (C : Params →ₗ[ℝ] PureTrace.V) (u : PointVec) :
    coLinear (fun i => C (frameVelocity q i)) u = C (tangentSum q u) := by
  have he : (∑ i, u i • (Pi.single i 1 : PointVec)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,coLinear_unit,tangentSum]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

theorem packet_inner (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      Metric10.forms ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n)
        (t,q.val) (tangentSum q x) (tangentSum q y) := by
  simp only [inner,read,metricField_eq,tangentSum,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem packet_metric (ho : 0 < Metric10.orient
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)) (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      PureTrace.dot (coLinear (chosenAxes Y ε r t (n,q)) x)
        (coLinear (chosenAxes Y ε r t (n,q)) y) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  let F := Metric10.forms G (ε n) (r n) (t,q.val)
  let L := Metric10.coform G (ε n) (r n) (t,q.val)
  have h (v : Params) := Metric10.coform_norm G (ε n) (r n)
    (sq_pos_of_pos Y.hu) ht q ho v
  have hu := h _ (tangentSum_orthogonal q x)
  have hv := h _ (tangentSum_orthogonal q y)
  have hw := h (tangentSum q x + tangentSum q y) (by
    rw [Prod.snd_add,dotProduct_add,tangentSum_orthogonal,tangentSum_orthogonal,add_zero])
  rw [packet_inner]
  change F (tangentSum q x) (tangentSum q y) =
    PureTrace.dot (coLinear (fun i => L (frameVelocity q i)) x)
      (coLinear (fun i => L (frameVelocity q i)) y)
  rw [coLinear_sum,coLinear_sum]
  change PureTrace.dot (L (tangentSum q x)) (L (tangentSum q x)) = F _ _ at hu
  change PureTrace.dot (L (tangentSum q y)) (L (tangentSum q y)) = F _ _ at hv
  have hs : F (tangentSum q y) (tangentSum q x) = F (tangentSum q x) (tangentSum q y) :=
    Metric10.forms_symm _ _ _ _ _ _
  change PureTrace.dot (L (tangentSum q x + tangentSum q y))
    (L (tangentSum q x + tangentSum q y)) = F (tangentSum q x + tangentSum q y)
      (tangentSum q x + tangentSum q y) at hw
  simp only [map_add,LinearMap.add_apply,hs,← hu,← hv] at hw
  unfold PureTrace.dot at hw ⊢
  simp only [Pi.add_apply] at hw
  linear_combination -hw / 2

end Twisted.Pass
end

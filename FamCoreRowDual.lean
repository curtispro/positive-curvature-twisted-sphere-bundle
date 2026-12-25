import FamCoreRowBasis
/- The inverse of the actual orthonormal coframe intertwines the two
   normal-coordinate reflections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


variable {g h : Atlas.Tensor} {c : Chart} {x : X} {a p : ℝ}

lemma lin_flip (a p : ℝ) (c : Chart) (x v : X) :
    baseLinear a p c (flip x) (flip v) = baseLinear a p c x v := by
  simp [baseLinear,Lift.horizontal,flip_horizontal,flip_sec]

lemma core_flip (a p : ℝ) (c : Chart) (hx : Atlas.w x = 0) (v : X) :
    coreBasis a p c x (flip v) = -flip (coreBasis a p c x v) := by
  have he := lin_flip a p c x v
  rw [flip_at_core hx] at he
  ext i
  fin_cases i <;> simp [coreBasis,he,flip_apply,sign]

structure Dual (g : Atlas.Tensor) (a p : ℝ) (c : Chart) (x : X) (A : X →ₗ[ℝ] X) : Prop where
  left : ∀ v, A (coreBasis a p c x v) = v
  twisted : ∀ i, flip (A (Atlas.e i)) = (-sign i) • A (Atlas.e i)
  unit : ∀ i, eval g c x (A (Atlas.e i)) (A (Atlas.e i)) = 1

lemma dual (hg : IsMetric g (inverseField g)) (hx : Atlas.w x = 0)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    ∃ A, Dual g a p c x A := by
  let L := coreBasis a p c x
  have hi : Function.Injective L := by
    intro v w hv
    by_contra h
    have hz : L (v-w) = 0 := by rw [map_sub,hv,sub_self]
    have hh := hg.definite c x (v-w) (sub_ne_zero.mpr h)
    rw [← hm,hz] at hh
    simp [PureTrace.dot] at hh
  let M : X ≃ₗ[ℝ] X := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let A := M.symm.toLinearMap
  have hr (v : X) : L (A v) = v := M.apply_symm_apply v
  refine ⟨A,fun v => M.symm_apply_apply v,?_,?_⟩
  · intro i
    apply hi
    rw [core_flip a p c hx,hr,flip_e,map_smul,hr,neg_smul]
  · intro i
    rw [← hm,hr]
    fin_cases i <;> simp [PureTrace.dot,Atlas.e]

lemma derivative_matrix (d : Parity g h c x) {A : X →ₗ[ℝ] X} (ha : Dual g a p c x A)
    {u v : X} (hx : (x,u,v) ∈ unitFrames g c) :
    deriv (N g h (unitFrame g c (x,u,v) hx)) 0 =
      Weighted.form (matrix (changeR g h c x) A)
        (wedge (coreBasis a p c x u) (coreBasis a p c x v)) := by
  rw [d.derivative,← quad_wedge d.change_left Parity.change_right A,ha.left,ha.left]

lemma rows {A : X →ₗ[ℝ] X} (d : Parity g h c x) (ha : Dual g a p c x A) (C : ℝ)
    (hb : ∀ i j, |matrix (changeR g h c x) A i j| ≤ C) :
    Rows C 0 0 (matrix (changeR g h c x) A) := by
  have hm := mixed_zero d.change_odd ha.twisted
  refine ⟨hb,?_,?_,hm 5 5 (by decide) (by decide)⟩
  · intro i j hi hj
    simp [hm i j hi hj]
  · intro i j hi hj
    simp [hm i j (by omega) (by omega)]

end Twisted.Metric10.CoreRow
end

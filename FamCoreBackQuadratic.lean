import FamCoreBackGrid
/- The Plücker identity turns the skew mixed block into a single
   off-diagonal coefficient on the two pure minors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

open CoreRow (lead tail quad)
variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)

include ha hx in
lemma grid_eq (h : EvenAt (tensor a p c x)) :
    grid (tensor a p c x) = entries (tensor a p c x 0 1 0 1) (37*K c x) (curl a p c 0 1 x) := by
  have hs (i j : Six) : grid (tensor a p c x) j i = grid (tensor a p c x) i j :=
    interchange ha p c x _ _ _ _
  have he : tensor a p c x 0 1 2 3 = -curl a p c 0 1 x := by
    rw [mixed_pure ha p c hx (by decide) (by decide) (by decide) (by decide)]
    simp [A,areaF,Atlas.e]
  have hr : tensor a p c x 2 3 0 1 = -curl a p c 0 1 x := by
    rw [interchange ha p c x 0 1 2 3,he]
  ext i j
  rcases lt_or_ge i.val 2 with hi|hi <;> rcases lt_or_ge j.val 2 with hj|hj
  · fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) |
      simp [grid,lead,tail,entries,he,hr,pure_normal ha p c hx]
  · rw [mixed_off h i j hi hj]
    fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) | rfl
  · rw [hs j i,mixed_off h j i hj hi]
    fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) | rfl
  · exact mixed_grid ha p c hx i j hi hj

lemma plucker (v w : X) :
    let ξ := wedge v w
    ξ 2*ξ 4 + ξ 3*ξ 5 = -ξ 0*ξ 1 := by
  simp [wedge,PureTrace.normalMinor,PureTrace.baseMinor];ring

lemma reduced_entries (b f t : ℝ) (v w : X) :
    Weighted.form (entries b f t) (wedge v w) =
      f*(PureTrace.baseMinor v w)^2 + b*(PureTrace.normalMinor v w)^2 -
        3*t*PureTrace.normalMinor v w*PureTrace.baseMinor v w := by
  change Weighted.form (entries b f t) (wedge v w) =
    f*(wedge v w 1)^2 + b*(wedge v w 0)^2 - 3*t*wedge v w 0*wedge v w 1
  simp [Weighted.form,Six,Fin.sum_univ_succ,entries]
  linear_combination t*plucker v w

include ha hx in
lemma center_expression (h : EvenAt (tensor a p c x)) (v w : X) :
    quad (tensor a p c x) v w v w =
      chartForm a p c x (PureTrace.normalMinor v w) (PureTrace.baseMinor v w) := by
  rw [as_grid (left_swap a p c x) (right_swap a p c x),grid_eq ha p c hx h,reduced_entries]
  rfl

end Twisted.Metric10.CoreBack
end

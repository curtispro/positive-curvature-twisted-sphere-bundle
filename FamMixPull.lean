import FamAdaptive

/-! Pull back a bilinear form on the regular cylinder to the four
charts of the ruled surface, extending it by zero at each core. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide.Mix
open Atlas Hopf Hopf.AngularCharts

def pullback (A : ℝ → Label ≃ Label)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ) : Atlas.Tensor :=
  fun c x i j => if Atlas.w x = 0 then 0 else
    F (inverseMap A c x) (fderiv ℝ (inverseMap A c) x (Atlas.e i))
      (fderiv ℝ (inverseMap A c) x (Atlas.e j))

variable {A : ℝ → Label ≃ Label}

theorem eval_pullback (A : ℝ → Label ≃ Label)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ)
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    Atlas.eval (pullback A F) c x u v = F (inverseMap A c x)
      (fderiv ℝ (inverseMap A c) x u) (fderiv ℝ (inverseMap A c) x v) := by
  have hb (a : Atlas.X) : (∑ i : I4, a i • Atlas.e i) = a := by
    funext j; simp [Finset.sum_apply,Atlas.e]
  conv_rhs => rw [← hb u,← hb v]
  simp only [Atlas.eval,pullback,if_neg hw,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem pullback_change (hi : SmoothInverse A)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ)
    {c d : Chart} {x : Atlas.X} (h : overlap c d x) (u v : Atlas.X) :
    Atlas.eval (pullback A F) c x u v =
      Atlas.eval (pullback A F) d (chartChange c d x)
        (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v) := by
  have hw := Hopf.regular_iff h.samePoint
  by_cases hx : Atlas.w x ≠ 0
  · rw [eval_pullback A F c hx,eval_pullback A F d (hw.mp hx),
      inverseMap_fderiv_change hi hx h,inverseMap_fderiv_change hi hx h,
      inverseMap_change h.samePoint A]
  · simp [Atlas.eval,pullback,not_not.mp hx,not_not.mp (mt hw.mpr hx)]

theorem pullback_compatible (hi : SmoothInverse A)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ) :
    Atlas.Compatible (pullback A F) := by
  constructor
  · intro i j x hz u v
    have he : chartChange (i,j) (!i,j) = changeBase j := by
      funext y; cases i <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using pullback_change hi F
      (samePoint_iff_change.mp (SamePoint.base i j x hz)).1 u v
  · intro i j x hw u v
    have he : chartChange (i,j) (i,!j) = changeFiber := by
      funext y; cases j <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using pullback_change hi F
      (samePoint_iff_change.mp (SamePoint.fiber i j x hw)).1 u v

theorem pullback_symmetric (A : ℝ → Label ≃ Label)
    {F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ}
    (hs : ∀ t (q : Label), regular t → ∀ u v, F (t,q.val) u v = F (t,q.val) v u)
    (c : Chart) (x : Atlas.X) (i j : I4) :
    pullback A F c x i j = pullback A F c x j i := by
  by_cases hw : Atlas.w x = 0
  · simp [pullback,hw]
  · simp only [pullback,if_neg hw,inverseMap_eq A c hw]
    exact hs _ _ (time_regular c hw) _ _

end Twisted.Glide.Mix
end

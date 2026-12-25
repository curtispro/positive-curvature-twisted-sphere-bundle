import FamReturnWarp

/-! The transported, purely tangential tensor on the fixed chart atlas.
    The regular formula is evaluated using the physical spin label. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf Kernel9 Filter Topology
open scoped ContDiff

def angular (a p : ℝ) (c : Chart) (x : Atlas.X) : Atlas.X →ₗ[ℝ] Pair where
  toFun v := warp a p (labelValue c x) (Core.angular c x v)
  map_add' u v := by
    have h : Core.angular c x (u+v) = Core.angular c x u + Core.angular c x v := by
      funext i
      fin_cases i
      · exact (form .angular c x).map_add u v
      · exact (form .second c x).map_add u v
    rw [h,warp,dotProduct_add,mul_add,add_smul,warp,warp]; abel
  map_smul' r v := by
    have h : Core.angular c x (r • v) = r • Core.angular c x v := by
      funext i
      fin_cases i
      · exact (form .angular c x).map_smul r v
      · exact (form .second c x).map_smul r v
    rw [h,warp,dotProduct_smul,warp]
    simp [smul_add,smul_smul,mul_left_comm]

def valueAt (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    (c : Chart) (x u v : Atlas.X) : ℝ :=
  if hx : Atlas.w x ≠ 0 then
    b (time c x) * T (label c x hx) axis (angular a p c x u) (angular a p c x v)
  else 0

def lift (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor) : Atlas.Tensor :=
  fun c x i j => valueAt a p b T c x (Pi.single i 1) (Pi.single j 1)

def tangential (a p : ℝ) :=
  lift a p bMinus tensorMinus + lift a p bPlus tensorPlus

theorem contract (B : Atlas.X →ₗ[ℝ] Pair) (u : Atlas.X) :
    ∑ i, u i • B (Pi.single i 1) = B u := by
  have he : (∑ i, u i • (Pi.single i 1 : Atlas.X)) = u := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul] using congrArg B he

theorem eval_lift (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    (c : Chart) (x u v : Atlas.X) :
    Atlas.eval (lift a p b T) c x u v = valueAt a p b T c x u v := by
  by_cases hx : Atlas.w x ≠ 0
  · conv_rhs => rw [valueAt,dif_pos hx,← contract (angular a p c x) u,← contract (angular a p c x) v]
    simp only [Atlas.eval,lift,valueAt,dif_pos hx,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  · simp [Atlas.eval,lift,valueAt,hx]

theorem angular_change (a p : ℝ) {c d : Chart} {x : Atlas.X} (hw : Atlas.w x ≠ 0)
    (h : overlap c d x) (u : Atlas.X) :
    angular a p d (chartChange c d x) (fderiv ℝ (chartChange c d) x u) =
      angular a p c x u := by
  simp only [angular,LinearMap.coe_mk,AddHom.coe_mk,Core.angular,
    chartComponent_change hw h,← labelValue_eq h.samePoint]

theorem lift_change (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    {c d : Chart} {x : Atlas.X} (h : overlap c d x) (u v : Atlas.X) :
    Atlas.eval (lift a p b T) c x u v = Atlas.eval (lift a p b T) d (chartChange c d x)
      (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v) := by
  rw [eval_lift,eval_lift]
  have hw := Hopf.regular_iff h.samePoint
  by_cases hx : Atlas.w x ≠ 0
  · have hl : label c x hx = label d (chartChange c d x) (hw.mp hx) :=
      Subtype.ext (labelValue_eq h.samePoint)
    rw [valueAt,valueAt,dif_pos hx,dif_pos (hw.mp hx),angular_change _ _ hx h,
      angular_change _ _ hx h,time_eq h.samePoint,hl]
  · simp only [valueAt,dif_neg hx,dif_neg (mt hw.mpr hx)]

theorem compatible (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor) :
    Compatible (lift a p b T) := by
  constructor
  · intro i j x hz u v
    have he : chartChange (i,j) (!i,j) = changeBase j := by
      funext y; cases i <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using lift_change a p b T
      (samePoint_iff_change.mp (SamePoint.base i j x hz)).1 u v
  · intro i j x hw u v
    have he : chartChange (i,j) (i,!j) = changeFiber := by
      funext y; cases j <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using lift_change a p b T
      (samePoint_iff_change.mp (SamePoint.fiber i j x hw)).1 u v

theorem symmetric (a p : ℝ) (b : ℝ → ℝ) {T : Label → Pole.Tensor}
    (ht : ∀ q, TraceFreeSymm (T q)) (c : Chart) (x : Atlas.X) (i j : I4) :
    lift a p b T c x i j = lift a p b T c x j i := by
  unfold lift valueAt
  split
  · exact congrArg (_ * ·) ((ht _).1 _ _ _)
  · rfl

end Twisted.Glide.Lift

import FamEndFrameForms

/-! A smooth affine lift from the polar metric coframe. Its columns do
not use the flattening width or the exponent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open Pass (coLinear coMatrix invColumn)
open Weighted (Probe)
open scoped ContDiff

section Linear
variable (a p : ℝ) (L : X → ℝ) (P : X → Params)
def coframe (x : X) : X →ₗ[ℝ] X :=
  (read a p L (P x).2).comp (fderiv ℝ P x).toLinearMap

def columns (x : X) (i : I4) := coframe a p L P x (Pi.single i 1)
def lift : Fields := fun i x => invColumn (columns a p L P x) (Atlas.e i)

theorem matrix_eq (x : X) : coLinear (columns a p L P x) = coframe a p L P x :=
  (Pass.coLinear_unique (fun _ => rfl)).symm

variable {a L P} {x : X} (ha : 0 < a) (hl : ContDiff ℝ ∞ L)
    (hp : ContDiffAt ℝ ∞ P x)
    (hi : Function.Injective (coframe a p L P x))

include hi in
theorem det : (coMatrix (columns a p L P x)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  rw [← matrix_eq] at hi
  exact hi

include hi in
theorem coframe_lift (i : I4) :
    coframe a p L P x (lift a p L P i x) = Atlas.e i := by
  rw [← matrix_eq]
  exact Pass.column_spec (det p hi) _

include ha hl hp hi in
theorem lift_smooth (i : I4) : ContDiffAt ℝ ∞ (lift a p L P i) x := by
  have hc (w : X) : ContDiffAt ℝ ∞ (fun y => coframe a p L P y w) x :=
    (read_smooth ha p hl).contDiffAt.comp (f:=fun y => ((P y).2,fderiv ℝ P y w))
      x (hp.snd.prodMk ((hp.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const))
  apply contDiffAt_infty.mpr
  intro k
  have he (r s : I4) : ContDiffAt ℝ k (fun y => coMatrix (columns a p L P y) r s) x :=
    contDiffAt_pi.mp (contDiffAt_infty.mp (hc (Pi.single s 1)) k) r
  have hm := Atlas.inverse_contDiffAt (M:=fun y => coMatrix (columns a p L P y)) he (det p hi)
  apply contDiffAt_pi.mpr
  intro r
  unfold lift invColumn Matrix.mulVec dotProduct
  exact ContDiffAt.sum fun s _ => (hm r s).mul contDiffAt_const

end Linear

def scale (ε r x : ℝ) (v : X) : X :=
  ![v 0,Real.sqrt (Background.fSquared x)*v 1,Real.sqrt (Metric10.coeff ε r x)*v 2,v 3]

theorem scale_read (a p ε r x : ℝ) (L : X → ℝ) (q : Label) (v : Params) :
    scale ε r x (read a p L q.val v) = coords a p ε r x L q v.1 v.2 := by
  simp [read_apply,scale,coords]

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
    (n : ℕ) (j : Bool) (c : Chart) {x : X}

def E : Fields := lift (u^2) (amplitude n) (shift Y j n) (pole e n j c)
def C := coframe (u^2) (amplitude n) (shift Y j n) (pole e n j c)

theorem scale_C (ho : Pass.Oriented Y n) (hx : strip j c x) (ε r : ℝ) (v : X) :
    scale ε r (pole e n j c x).1 (C e n j c x v) = frame j (e.basis n ε r c x v) := by
  let q := inverseLabel (e.A n) c x hx.1
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  rw [basis e n ε r (time_regular c hx.1) q (ho _ _) j hx.2.le (h.cover c hx.1).2 v]
  simp only [C,coframe,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    pole_eq e n j c hx.1,pole_diff e n j c hx.1,scale_read]
  rfl

theorem injective (ho : Pass.Oriented Y n) (hx : strip j c x) :
    Function.Injective (C e n j c x) := by
  intro v w he
  apply sub_eq_zero.mp
  by_contra hne
  have hm := e.background_metric n (ε:=1) (b:=1) one_pos one_pos
  have hp := hm.definite c x _ hne
  have ha := sq_pos_of_pos Y.hu
  have hg := Metric10.normalized ha (data Y n) (e.diffeo n).2 (ε:=1) (b:=1) one_pos one_pos ho
  have heq : C e n j c x (v-w) = 0 := by rw [map_sub,he,sub_self]
  have hz : frame j (e.basis n 1 1 c x (v-w)) = 0 := by
    rw [← scale_C e n j c ho hx,heq]
    funext i
    fin_cases i <;> simp [scale]
  have hh : PureTrace.dot (e.basis n 1 1 c x (v-w)) (e.basis n 1 1 c x (v-w)) =
      eval (e.background n 1 1) c x (v-w) (v-w) := hg.metric _ _ _ _
  have hf (z : X) : PureTrace.dot (frame j z) (frame j z) = PureTrace.dot z z := by
    cases j
    · rfl
    · exact Probe.turn_metric _ _
  rw [← hh,← hf,hz] at hp
  simp [PureTrace.dot] at hp

end Twisted.EndFrame
end

import FamRealMetricSmooth

/-! The actual axes in each chart and their normalization at the two
    endpoints, on the cylinder, and across regular chart transitions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff
open PureTrace (V dot)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (G : Gluing a p)
    (hf : SmoothForward A) (hi : SmoothInverse A)

theorem coform_T (ε b t : ℝ) (q : Label) :
    coform G ε b (t,q.val) (1,0) = Atlas.e 0 := by
  have h (u : Params) : (plane G ε b (t,q.val)).B u (1,0) = 0 := by
    rw [plane_B,forms_symm,forms_T]
    simp [alpha,radialZ]
  funext i
  fin_cases i <;> simp [coform,Plane.first,Plane.second,h,Mix.K_time,Atlas.e]

include ha in
theorem coform_X (ε b t : ℝ) (q : Label) :
    coform G ε b (t,q.val) (0,field a p q.val) = Atlas.e 3 := by
  have h (u : Params) : (plane G ε b (t,q.val)).B u (0,field a p q.val) = 0 := by
    rw [plane_B,forms_symm,forms_X ha,alpha_field ha]
    simp
  funext i
  fin_cases i <;> simp [coform,Plane.first,Plane.second,h,Mix.K_field ha,Atlas.e]

include hi in
theorem regBasis_change (ε b : ℝ) {c d : Chart} {x : X} (hw : Atlas.w x ≠ 0)
    (ho : overlap c d x) (v : X) :
    regBasis G ε b A d (chartChange c d x) (fderiv ℝ (chartChange c d) x v) =
      regBasis G ε b A c x v := by
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    inverseMap_fderiv_change hi hw ho,← inverseMap_change ho.samePoint A]

include ha hi in
theorem regBasis_smooth (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hw : Atlas.w x ≠ 0) (ho : 0 < orient G (inverseMap A c x)) (v : X) :
    ContDiffAt ℝ ∞ (fun z => regBasis G ε b A c z v) x := by
  have hf := inverseMap_smooth hi c hw
  have hd := (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=v))
  have ht : regular (inverseMap A c x).1 := time_regular c hw
  exact (coform_smooth ha G hε hb (z:=(inverseMap A c x,fderiv ℝ (inverseMap A c) x v))
    ht ho).comp x (hf.prodMk hd)

local notation "Cyl" => (Glide.cylinder ha p hf hi)

theorem regBasis_read (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (v : X) :
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) v =
      coform G ε b (t,q.val) (Glide.pull A t q v) := by
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    (Glide.angular ha p hf hi).inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem regBasis_axes (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) = Atlas.e 0 ∧
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).X t q) = Atlas.e 3 := by
  rw [regBasis_read ha G hf hi ε b ht q,regBasis_read ha G hf hi ε b ht q,
    readT ha p hf hi ht q,readX ha p hf hi ht q,coform_T,coform_X ha]
  exact ⟨rfl,rfl⟩

def axes (A : ℝ → Label ≃ Label) (ε b : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] V :=
  if Atlas.w x = 0 then coreBasis a p c x else regBasis G ε b A c x

structure Normalized (g : Atlas.Tensor) (L : Chart → X → X →ₗ[ℝ] V) : Prop where
  metric : ∀ c x u v, dot (L c x u) (L c x v) = eval g c x u v
  normal : ∀ c x, Atlas.w x = 0 → ∀ u,
    normalForm c x u u = (L c x u 0)^2 + (L c x u 1)^2
  smooth : ∀ c x, Atlas.w x ≠ 0 → ∀ u, ContDiffAt ℝ ∞ (fun z => L c z u) x
  transition : ∀ c d x, Atlas.w x ≠ 0 → overlap c d x → ∀ u,
    L d (chartChange c d x) (fderiv ℝ (chartChange c d) x u) = L c x u

include ha hi in
theorem normalized (hε : 0 < ε) (hb : 0 < b)
    (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient G (t,q.val)) :
    Normalized (metric G A ε b) (axes G A ε b) := by
  have hp (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) : 0 < orient G (inverseMap A c x) := by
    rw [inverseMap_eq A c hw]
    apply ho
  constructor
  · intro c x u v
    by_cases hw : Atlas.w x = 0
    · simp only [axes,if_pos hw]
      exact coreBasis_metric _ _ _ _ _ hw u v
    · simp only [axes,if_neg hw]
      exact regBasis_metric G ε b ha hi c hw (hp c hw) u v
  · intro c x hw u
    simp only [axes,if_pos hw]
    exact coreBasis_normal _ _ _ _ _
  · intro c x hw u
    apply (regBasis_smooth ha G hi hε hb c hw (hp c hw) u).congr_of_eventuallyEq
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
    simp only [axes,if_neg hy]
  · intro c d x hw hv u
    have h := (regular_iff hv.samePoint).mp hw
    simp only [axes,if_neg hw,if_neg h]
    exact regBasis_change G hi ε b hw hv u

end Twisted.Metric10

namespace Twisted.Schedule.Spin.Adaptive.Active
open Metric10 Filter
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}

def basis (e : Y.Active) (n : ℕ) (ε b : ℝ) :=
  axes ((Y.x n).tiltData (bound Y n)) (e.A n) ε b

theorem basis_eventual (e : Y.Active) : ∀ᶠ n in atTop,
    ∀ ε b : ℝ, 0 < ε → 0 < b → Normalized (e.background n ε b) (e.basis n ε b) := by
  filter_upwards [orient_eventual Y] with n ho ε b hε hb
  exact normalized (sq_pos_of_pos Y.hu) _ (e.diffeo n).2 hε hb ho

end Twisted.Schedule.Spin.Adaptive.Active
end

import FamRealMetricForms

/-! The metric in all four affine charts. At the poles the latitude
    stretch contributes a rank one term to the tangent block. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology End8
open scoped ContDiff
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label}

def latitude (a p : ℝ) (x : X) :=
  2*(p^2*quotient a (1-Glide.z x^2)) + (p^2*quotient a (1-Glide.z x^2))^2*(1-Glide.z x^2)

def baseZ (c : Chart) (x : X) : X →ₗ[ℝ] ℝ where
  toFun v := axisPair (Core.sectionValue c x) ⬝ᵥ Core.horizontal c x v
  map_add' u v := by
    have h : Core.horizontal c x (u+v) = Core.horizontal c x u + Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> ring
    rw [h,dotProduct_add]
  map_smul' r v := by
    have h : Core.horizontal c x (r • v) = r • Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> ring
    rw [h,dotProduct_smul]; rfl

def stretchTerm (a p : ℝ) (c : Chart) (x v : X) :=
  latitude a p (Core.sectionValue c x) * (baseZ c x v)^2

def core (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  RoundAtlas.extended c x i j +
  latitude a p (Core.sectionValue c x) * (baseZ c x (Atlas.e i) * baseZ c x (Atlas.e j))

def metric (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ) : Atlas.Tensor :=
  fun c x => if Atlas.w x = 0 then core a p c x else Mix.pullback A (forms G ε b) c x

theorem eval_regular (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (u v : X) :
    Atlas.eval (metric G A ε b) c x u v = forms G ε b (inverseMap A c x)
      (fderiv ℝ (inverseMap A c) x u) (fderiv ℝ (inverseMap A c) x v) := by
  rw [← Mix.eval_pullback A _ c hw]
  simp only [Atlas.eval,metric,if_neg hw]

theorem eval_core (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    Atlas.eval (metric G A ε b) c x v v =
      Atlas.eval RoundAtlas.extended c x v v + stretchTerm a p c x v := by
  have he : (∑ i, v i • Atlas.e i) = v := by funext j; simp [Finset.sum_apply,Atlas.e]
  simp only [Atlas.eval,metric,if_pos hw,core,add_mul,Finset.sum_add_distrib]
  congr 1
  unfold stretchTerm
  conv_rhs => rw [← he]
  simp only [sq,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem stretch_nonneg (a p : ℝ) (c : Chart) (x v : X) : 0 ≤ stretchTerm a p c x v := by
  have hu : 1 - Glide.z (Core.sectionValue c x)^2 = Glide.W (Core.sectionValue c x) :=
    one_sub_z (Core.sectionLabel c x)
  have hc : 0 ≤ cap a (Glide.W (Core.sectionValue c x)) := Real.smoothTransition.nonneg _
  have hw : 0 ≤ Glide.W (Core.sectionValue c x) := by unfold Glide.W; positivity
  rw [stretchTerm,latitude,hu,quotient]
  positivity

theorem symmetric (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (x : X) (i j : I4) :
    metric G A ε b c x i j = metric G A ε b c x j i := by
  by_cases hw : Atlas.w x = 0
  · simp only [metric,if_pos hw,core,RoundAtlas.symmetric c x i j,
      mul_comm (baseZ c x (Atlas.e i))]
  · simp only [metric,if_neg hw,Mix.pullback]
    exact forms_symm G ε b _ _ _

theorem regular_smooth (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (i j : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun y => metric G A ε b c y i j) x := by
  have hh := Mix.regular_pullback (F:=forms G ε b) hi (fun m =>
    (contDiff_infty.mp (forms_smooth ha G hε hb) m).contDiffOn) c hw i j n
  apply hh.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  simp [metric,hy]

variable (ha : 0 < a) (G : Gluing a p) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => Glide.cylinder ha p hf hi

theorem read (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u v : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) u v =
      forms G ε b (t,q.val) (Glide.pull A t q u) (Glide.pull A t q v) := by
  have h := Glide.angular ha p hf hi
  have hw : Atlas.w ((Cyl).point t q) ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  rw [eval_regular G A ε b _ hw,h.inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem T_dual (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) u =
      (Glide.pull A t q u).1 := by
  rw [read ha G hf hi ε b ht q,readT ha p hf hi ht q,forms_T]

theorem X_dual (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).X t q) u =
      alpha a p q.val (Glide.pull A t q u).2 := by
  rw [read ha G hf hi ε b ht q,readX ha p hf hi ht q,forms_X ha]

end Twisted.Metric10
end


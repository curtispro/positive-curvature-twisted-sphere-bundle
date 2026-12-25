import FamStretch

/-! The two tautological 1-forms as pullbacks by the actual Hopf projection.
    All formulas include the poles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Glide
open Base

def beta (a p : ℝ) (x u : Atlas.X) : ℝ :=
  Gauge9.generatorJ x ⬝ᵥ u - p^2 * quotient a (1-z x^2) * m x * radialZ x u

def velocity (a p : ℝ) (x : Atlas.X) := shrink a p (normal x) (v x)
def transverse (a p : ℝ) (x : Atlas.X) := shrink a p (normal x) (e x)

variable {a : ℝ}

theorem velocity_frame (ha : 0 < a) (p : ℝ) (q : Label) :
    let x := q.val
    let b := project x
    let V := velocity a p x
    let E := transverse a p x
    normal x ⬝ᵥ V = 0 ∧ normal x ⬝ᵥ E = 0 ∧
      metric a p b V V = 1 ∧ metric a p b V E = 0 ∧ metric a p b E E = 1 := by
  dsimp only
  refine ⟨shrink_tangent a p (normal_unit q) (normal_v _),
    shrink_tangent a p (normal_unit q) (normal_e _),?_⟩
  simp only [velocity,transverse,metric_project,stretch_shrink ha,v_unit,e_unit,v_e,and_self]

theorem alpha_pullback (ha : 0 < a) (p : ℝ) (q : Label) (u : Atlas.X) :
    metric a p (project q.val) (velocity a p q.val) (dProject q.val u) =
      alpha a p q.val u := by
  rw [metric_project,velocity,stretch_shrink ha,stretch,dotProduct_add,dotProduct_smul,
    v_dProject,meridian_dot,dotProduct_comm _ (normal _),normal_v,mul_zero,sub_zero,
    smul_eq_mul]
  change Hopf.generator q.val ⬝ᵥ u + (p^2 * quotient a (1-z q.val^2) * radialZ q.val u) *
    y q.val = _
  rw [alpha]
  ring

theorem beta_pullback (ha : 0 < a) (p : ℝ) (q : Label) (u : Atlas.X) :
    metric a p (project q.val) (transverse a p q.val) (dProject q.val u) =
      beta a p q.val u := by
  rw [metric_project,transverse,stretch_shrink ha,stretch,dotProduct_add,dotProduct_smul,
    e_dProject,meridian_dot,dotProduct_comm _ (normal _),normal_e,mul_zero,sub_zero,
    smul_eq_mul]
  change Gauge9.generatorJ q.val ⬝ᵥ u +
    (p^2 * quotient a (1-z q.val^2) * radialZ q.val u) * (-m q.val) = _
  rw [beta]
  ring

/-- Pullback statement for an arbitrary differentiable path through the label.
    The derivative in this version is Lean's actual derivative of the composite. -/
theorem tautological (ha : 0 < a) (p : ℝ) {f : ℝ → Atlas.X} {t : ℝ} {u : Atlas.X}
    (q : Label) (hq : f t = q.val) (hf : HasDerivAt f u t) :
    let b := project q.val
    let db := deriv (fun s => project (f s)) t
    metric a p b (velocity a p q.val) db = alpha a p q.val u ∧
    metric a p b (transverse a p q.val) db = beta a p q.val u := by
  dsimp only
  rw [(project_deriv hf).deriv,hq]
  exact ⟨alpha_pullback ha p q u,beta_pullback ha p q u⟩

theorem beta_field (a p : ℝ) (q : Label) :
    beta a p q.val (field a p q.val) = 0 := by
  rw [beta,one_sub_z,radialZ_field,dotProduct_comm,dot_J]
  ring

theorem stretch_dProject (ha : 0 < a) (p : ℝ) (q : Label) (u : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) :
    stretch a p (normal q.val) (dProject q.val u) =
      alpha a p q.val u • v q.val + beta a p q.val u • e q.val := by
  have hc := alpha_pullback ha p q u
  have hs := beta_pullback ha p q u
  rw [metric_project,velocity,stretch_shrink ha] at hc
  rw [metric_project,transverse,stretch_shrink ha] at hs
  have hn := stretch_tangent a p (normal_unit q) ((normal_dProject q u).trans hu)
  have h := decompose q (stretch a p (normal q.val) (dProject q.val u))
  rw [hn,zero_smul,zero_add,hc,hs] at h
  exact h.symm

theorem dProject_field (ha : 0 < a) (p : ℝ) (q : Label) :
    dProject q.val (field a p q.val) = velocity a p q.val := by
  have ht := (dotProduct_comm _ _).trans (field_tangent a p q.val)
  have h := stretch_dProject ha p q _ ht
  rw [alpha_field ha,beta_field,one_smul,zero_smul,add_zero] at h
  rw [← shrink_stretch ha p (normal q.val) (dProject _ _),h]
  rfl

theorem projected_flow (ha : 0 < a) (p t : ℝ) (q : Label) :
    HasDerivAt (fun s => project (flow a p s q).val)
      (velocity a p (flow a p t q).val) t :=
  (project_deriv (flow_deriv_at ha p t q)).congr_deriv (dProject_field ha p _)

theorem metric_pullback (ha : 0 < a) (p : ℝ) (q : Label) (u w : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hw : q.val ⬝ᵥ w = 0) :
    metric a p (project q.val) (dProject q.val u) (dProject q.val w) =
      alpha a p q.val u * alpha a p q.val w + beta a p q.val u * beta a p q.val w := by
  have hev := (dotProduct_comm _ _).trans (v_e q.val)
  rw [metric_project,stretch_dProject ha p q u hu,stretch_dProject ha p q w hw]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    v_unit,e_unit,v_e,hev]
  ring

end Twisted.Glide
end

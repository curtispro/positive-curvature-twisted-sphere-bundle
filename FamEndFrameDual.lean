import FamEndFrameRead

/-! Explicit duals of the corrected vertical form, the unnormalized
second tautological form, and the contact form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Metric10
open End8 (generatorI)
open Gauge9 (generatorJ)

def den (L : X → ℝ) (x : X) := 1 - fderiv ℝ L x (generatorI x)
def width (a p : ℝ) (x : X) := beta a p x (generatorJ x)
def A (L : X → ℝ) (x : X) := (den L x)⁻¹ • generatorI x
def V (a p : ℝ) (L : X → ℝ) (x : X) :=
  (width a p x)⁻¹ • (generatorJ x - alpha a p x (generatorJ x) • field a p x +
    vert a p L x (generatorJ x) • A L x)

def k (L : X → ℝ) (x : X) := 2 / den L x
def m (a p : ℝ) (L : X → ℝ) (x : X) :=
  (omega a p x (generatorJ x) - vert a p L x (generatorJ x) * k L x) / width a p x

variable {a p : ℝ} {L : X → ℝ} (q : Label)

theorem width_eq (a p : ℝ) :
    width a p q.val = 1 + p^2 * quotient a (Glide.W q.val) * (Glide.m q.val)^2 := by
  have h : generatorJ q.val ⬝ᵥ generatorJ q.val = 1 := by
    apply Eq.trans _ q.property
    simp [dotProduct,Fin.sum_univ_succ,generatorJ]
    ring
  have h' : radialZ q.val (generatorJ q.val) = -Glide.m q.val := by
    simp [radialZ,generatorJ,Glide.m]
    ring
  rw [width,beta,h,h',one_sub_z]
  ring

theorem width_pos (a p : ℝ) : 0 < width a p q.val := by
  have hc : 0 ≤ cap a (Glide.W q.val) := Real.smoothTransition.nonneg _
  have hw : 0 ≤ Glide.W q.val := by unfold Glide.W; positivity
  rw [width_eq,quotient]
  positivity

theorem tangent_A (L : X → ℝ) : q.val ⬝ᵥ A L q.val = 0 := by
  have h : q.val ⬝ᵥ generatorI q.val = 0 := by
    simp [generatorI,dotProduct,Fin.sum_univ_succ]
    ring
  simp [A,dotProduct_smul,h]

theorem tangent_V (a p : ℝ) (L : X → ℝ) : q.val ⬝ᵥ V a p L q.val = 0 := by
  have h : q.val ⬝ᵥ generatorJ q.val = 0 := by
    simp [generatorJ,dotProduct,Fin.sum_univ_succ]
    ring
  simp [V,dotProduct_smul,dotProduct_add,dotProduct_sub,h,tangent_A,
    dotProduct_comm q.val (field _ _ _),field_tangent]

theorem dual_A (a p : ℝ) (hd : den L q.val ≠ 0) :
    vert a p L q.val (A L q.val) = -1 ∧ beta a p q.val (A L q.val) = 0 ∧
    alpha a p q.val (A L q.val) = 0 := by
  have h := forms_smul a p q.val (generatorI q.val) L (den L q.val)⁻¹
  rw [A,h.1,h.2.1,h.2.2,alpha_vertical,beta_vertical,vert,omega_vertical]
  refine ⟨?_,mul_zero _,mul_zero _⟩
  field_simp
  unfold den
  ring

theorem k_eq (a p : ℝ) (L : X → ℝ) : k L q.val = -omega a p q.val (A L q.val) := by
  have h := omega_vertical a p q
  rw [k,A,omega] 
  rw [omega] at h
  simp only [Coframe.i,Coframe.j,Coframe.k,dotProduct_smul,smul_eq_mul] at h ⊢
  linear_combination (den L q.val)⁻¹ * h

theorem dual_X (ha : 0 < a) (hs : ContDiff ℝ 1 L)
    (hi : ∀ s q, L (flow a p s q).val = L q.val) :
    vert a p L q.val (field a p q.val) = 0 ∧ beta a p q.val (field a p q.val) = 0 ∧
    alpha a p q.val (field a p q.val) = 1 := by
  exact ⟨by rw [vert,omega_field,flow_invariant_deriv ha hs hi]; norm_num,
    beta_field _ _ _,alpha_field ha p q⟩

theorem dual_V (ha : 0 < a) (hs : ContDiff ℝ 1 L)
    (hi : ∀ s q, L (flow a p s q).val = L q.val) (hd : den L q.val ≠ 0) :
    vert a p L q.val (V a p L q.val) = 0 ∧ beta a p q.val (V a p L q.val) = 1 ∧
    alpha a p q.val (V a p L q.val) = 0 := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := dual_A q a p hd
  obtain ⟨hx₁,hx₂,hx₃⟩ := dual_X q ha hs hi
  let v : Params := (0,generatorJ q.val)
  let f : Params := (0,field a p q.val)
  let d : Params := (0,A L q.val)
  let w := (width a p q.val)⁻¹ • (v - alpha a p q.val (generatorJ q.val) • f +
    vert a p L q.val (generatorJ q.val) • d)
  change gamma a p L q.val w = 0 ∧ Mix.J a p (0,q.val) w = 1 ∧ Mix.K a p (0,q.val) w = 0
  have hg (z : Params) : gamma a p L q.val z = vert a p L q.val z.2 := rfl
  simp only [w,map_smul,map_sub,map_add,smul_eq_mul]
  simp only [hg,Mix.J_apply,Mix.K_apply,
    v,f,d,ha₁,ha₂,ha₃,hx₁,hx₂,hx₃]
  have hw := width_pos q a p
  unfold width at *
  constructor
  · ring
  constructor
  · field_simp
    ring
  · ring

theorem m_eq (a p : ℝ) (L : X → ℝ) : m a p L q.val = omega a p q.val (V a p L q.val) := by
  let B := Mix.I a p (0,q.val)
  have hb (x : X) : B (0,x) = -omega a p q.val x / 2 := rfl
  let v : Params := (0,generatorJ q.val)
  let f : Params := (0,field a p q.val)
  let d : Params := (0,A L q.val)
  have h : (0,V a p L q.val) = (width a p q.val)⁻¹ •
      (v - alpha a p q.val (generatorJ q.val) • f + vert a p L q.val (generatorJ q.val) • d) := by
    ext <;> simp [V,v,f,d]; ring
  have hh := hb (V a p L q.val)
  rw [h,map_smul,map_add,map_sub,map_smul,map_smul] at hh
  simp only [v,f,d,hb,smul_eq_mul,omega_field] at hh
  rw [m,k_eq q a p L]
  linear_combination -2*hh

end Twisted.EndFrame
end

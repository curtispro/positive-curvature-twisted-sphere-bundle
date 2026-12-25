import FamRealMetricBasis

/-! A smooth choice of two transverse axes. On each collar the two
    seed covectors are the actual orthogonal fiber and base covectors,
    in the order prescribed by the reference coframe. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff

structure Plane where
  B : Form
  D : Line
  E : Line
  I : Params
  J : Params

namespace Plane
variable (M : Plane)

def det := M.D M.I * M.E M.J - M.D M.J * M.E M.I
def U := M.E M.J • M.I - M.E M.I • M.J
def V := M.D M.I • M.J - M.D M.J • M.I
def along := M.B M.U M.V / M.B M.U M.U
def Z := M.V - M.along • M.U

def first : Line := (Real.sqrt (M.B M.U M.U))⁻¹ • M.B M.U
def second : Line := (Real.sqrt (M.B M.Z M.Z))⁻¹ • M.B M.Z

structure Good : Prop where
  symm : ∀ u v, M.B u v = M.B v u
  pos : ∀ u, M.D u ≠ 0 ∨ M.E u ≠ 0 → 0 < M.B u u
  orient : 0 < M.det

theorem U_D : M.D M.U = M.det := by simp [U,det]; ring
theorem U_E : M.E M.U = 0 := by simp [U]; ring
theorem V_D : M.D M.V = 0 := by simp [V]; ring
theorem V_E : M.E M.V = M.det := by simp [V,det]
theorem Z_E : M.E M.Z = M.det := by rw [Z,map_sub,V_E,map_smul,U_E,smul_zero,sub_zero]

variable {M}
namespace Good
variable (h : M.Good)

include h in
theorem U_pos : 0 < M.B M.U M.U :=
  h.pos _ (Or.inl (M.U_D ▸ h.orient.ne'))

include h in
theorem Z_pos : 0 < M.B M.Z M.Z :=
  h.pos _ (Or.inr (M.Z_E ▸ h.orient.ne'))

include h in
theorem orth : M.B M.U M.Z = 0 := by
  rw [Z,map_sub,map_smul,smul_eq_mul,along,div_mul_cancel₀ _ h.U_pos.ne',sub_self]

include h in
theorem expand {u : Params} (hu : ∃ r s : ℝ, ∀ y, M.B u y =
    r * M.B M.I y + s * M.B M.J y) :
    ∃ r s : ℝ, ∀ y, M.B u y = r * M.B M.U y + s * M.B M.Z y := by
  obtain ⟨r,s,hr⟩ := hu
  let m := (r * M.D M.I + s * M.D M.J) / M.det
  let n := (r * M.E M.I + s * M.E M.J) / M.det
  refine ⟨m + n*M.along,n,?_⟩
  intro y
  rw [hr]
  simp only [Z,V,U,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold m n
  have hd := h.orient.ne'
  field_simp
  unfold det
  ring

include h in
theorem split {u : Params} (hu : ∃ r s : ℝ, ∀ y, M.B u y =
    r * M.B M.I y + s * M.B M.J y) :
    (M.first u)^2 + (M.second u)^2 = M.B u u := by
  obtain ⟨r,s,hr⟩ := h.expand hu
  have he : M.B M.U u = r * M.B M.U M.U := by
    rw [h.symm M.U u,hr,h.symm M.Z M.U,h.orth,mul_zero,add_zero]
  have hf : M.B M.Z u = s * M.B M.Z M.Z := by
    rw [h.symm M.Z u,hr,h.orth,mul_zero,zero_add]
  simp only [first,second,LinearMap.smul_apply,smul_eq_mul,hr u,he,hf,
    mul_pow,inv_pow,Real.sq_sqrt h.U_pos.le,Real.sq_sqrt h.Z_pos.le]
  have ha := h.U_pos.ne'
  have hb := h.Z_pos.ne'
  field_simp

private theorem normalize {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (x : ℝ) :
    (Real.sqrt (a*(d*d)))⁻¹ * (a*(d*x)) = Real.sqrt a * x := by
  rw [Real.sqrt_mul ha.le,Real.sqrt_mul_self hd.le]
  have hp := Real.sqrt_pos.mpr ha
  field_simp
  simp [Real.sq_sqrt ha.le]

include h in
theorem diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ u v, M.B u v = a * (M.D u * M.D v) + b * (M.E u * M.E v)) (u : Params) :
    M.first u = Real.sqrt a * M.D u ∧ M.second u = Real.sqrt b * M.E u := by
  have hZ : M.Z = M.V := by
    simp only [Z,along,hB,U_D,V_D,U_E,mul_zero,zero_mul,add_zero,zero_div,zero_smul,sub_zero]
  simp only [first,second,LinearMap.smul_apply,smul_eq_mul,hZ,hB,U_D,U_E,V_D,V_E,
    zero_mul,mul_zero,add_zero,zero_add]
  exact ⟨normalize ha h.orient _,normalize hb h.orient _⟩

end Good
end Plane
end Twisted.Metric10
end

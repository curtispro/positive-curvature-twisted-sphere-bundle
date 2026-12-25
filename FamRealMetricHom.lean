import FamGap

/-! Homogeneous extensions of angular data in the physical four-vector.
    The ambient norms on Fin 4 → ℝ are sup norms, so the radial variable
    here is defined by its coordinate polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Metric10
open Atlas Hopf Filter Topology
open scoped ContDiff

def d (x : X) := σ₀ x x
def len (x : X) := Real.sqrt (d x)
def dir (x : X) := (len x)⁻¹ • x
def hom (n : ℕ) (F : X → ℝ) (x : X) := (len x)^(n+2)*F (dir x)
def Angular (F : X → ℝ) : Prop := ∀ q : Label, ContDiffAt ℝ ∞ F q.val

theorem d_pos {x : X} (hx : x ≠ 0) : 0 < d x := by
  by_contra! h
  apply hx
  unfold d σ₀ at h
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),
    sq_nonneg (x 2),sq_nonneg (x 3)]

theorem d_smooth : ContDiff ℝ ∞ d := by unfold d σ₀; fun_prop

theorem len_cont : Continuous len := Real.continuous_sqrt.comp d_smooth.continuous

theorem len_pos {x : X} (hx : x ≠ 0) : 0 < len x := Real.sqrt_pos.mpr (d_pos hx)

@[simp] theorem len_zero : len 0 = 0 := by simp [len,d,σ₀]

theorem len_sq (x : X) : len x ^ 2 = d x := by
  by_cases hx : x = 0
  · simp [hx,d,σ₀]
  exact Real.sq_sqrt (d_pos hx).le

theorem dir_unit {x : X} (hx : x ≠ 0) : (∑ i, dir x i ^ 2) = 1 := by
  have hp := len_pos hx
  rw [← div_self hp.ne']
  simp only [dir,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  have he : (∑ i, x i ^ 2) = len x ^ 2 := by
    simp [len_sq,Fin.sum_univ_succ,d,σ₀]; ring
  rw [he]; field_simp

theorem hom_zero (n : ℕ) (F : X → ℝ) : hom n F 0 = 0 := by
  simp [hom]

theorem d_zero : HasFDerivAt (𝕜:=ℝ) d 0 0 := by
  have he : fderiv ℝ d 0 = 0 := by
    apply ContinuousLinearMap.ext; intro v
    have h := (d_smooth.differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t : ℝ => t • v) 0 ((hasDerivAt_id' (0:ℝ)).smul_const v)
    have hh := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (d v))
    have h' := h.unique (hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [d,σ₀]; ring))
    simpa using h'
  rw [← he]
  exact (d_smooth.differentiable (by simp) 0).hasFDerivAt

theorem hom_deriv_zero (n : ℕ) {F : X → ℝ} (hF : Angular F) :
    HasFDerivAt (𝕜:=ℝ) (hom n F) 0 0 := by
  let S : Set X := {q | (∑ i, q i ^ 2) = 1}
  have hc : IsCompact S := isCompact_iff_compactSpace.mpr compact_labels
  have hs : ContinuousOn F S := fun x hx => (hF ⟨x,hx⟩).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs
  have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp d_zero
  simp only [zero_add,show d 0 = 0 by simp [d,σ₀],ContinuousLinearMap.zero_apply,sub_zero] at h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hom_zero,zero_add,ContinuousLinearMap.zero_apply,sub_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ h
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [len_cont.continuousAt.eventually
    (gt_mem_nhds (show len 0 < 1 by simp))] with x hx
  by_cases hz : x = 0
  · simp [hz,hom_zero,d,σ₀]
  have hp := len_pos hz
  have hb := hC (dir x) (dir_unit hz)
  rw [hom,norm_mul,pow_add,norm_mul,len_sq]
  calc
    _ ≤ (1*‖d x‖)*C :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (by rw [Real.norm_of_nonneg (pow_nonneg hp.le n)]; exact pow_le_one₀ hp.le hx.le)
        (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem len_diff {x : X} (hx : x ≠ 0) : DifferentiableAt ℝ len x :=
  (d_smooth.differentiable (by simp) x).sqrt (d_pos hx).ne'

theorem dir_diff {x : X} (hx : x ≠ 0) : DifferentiableAt ℝ dir x :=
  ((len_diff hx).inv (len_pos hx).ne').smul differentiableAt_id

theorem hom_diff (n : ℕ) {F : X → ℝ} (hF : Angular F) : Differentiable ℝ (hom n F) := by
  intro x
  by_cases hx : x = 0
  · exact hx.symm ▸ (hom_deriv_zero n hF).differentiableAt
  exact ((len_diff hx).pow _).mul (((hF ⟨dir x,dir_unit hx⟩).differentiableAt
    (by simp)).comp x (dir_diff hx))


def nextHom (n : ℕ) (F : X → ℝ) (v q : X) : ℝ :=
  ((n:ℝ)+3)*σ₀ q v*F q + fderiv ℝ F q (v - σ₀ q v • q)

theorem next_smooth (n : ℕ) {F : X → ℝ} (hF : Angular F) (v : X) :
    Angular (nextHom n F v) := by
  intro q
  have hs : ContDiff ℝ ∞ (fun x => σ₀ x v) := by unfold σ₀; fun_prop
  exact ((contDiffAt_const.mul hs.contDiffAt).mul (hF q)).add
    (((hF q).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const.sub (hs.contDiffAt.smul contDiffAt_id)))

theorem hom_deriv (n : ℕ) {F : X → ℝ} (hF : Angular F) (v x : X) :
    fderiv ℝ (hom (n+1) F) x v = hom n (nextHom n F v) x := by
  by_cases hx : x = 0
  · rw [hx,(hom_deriv_zero _ hF).fderiv,hom_zero]; rfl
  let γ : ℝ → X := fun t => x + t • v
  have h0 : γ 0 = x := by simp [γ]
  have hp := len_pos hx
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hh : HasDerivAt (fun t => d (γ t)) (2*σ₀ x v) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (d v)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (2 * σ₀ x v))).add_const (d x)
    apply (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [d,σ₀,γ]; ring)).congr_deriv
    norm_num
  have hl : HasDerivAt (fun t => len (γ t)) (σ₀ (dir x) v) 0 := by
    apply (hh.sqrt (by rw [h0]; exact (d_pos hx).ne')).congr_deriv
    rw [h0,show √(d x) = len x from rfl]
    simp [dir,σ₀]; field_simp
  have hr : HasDerivAt (fun t => dir (γ t))
      ((len x)⁻¹ • (v - σ₀ (dir x) v • dir x)) 0 := by
    apply ((hl.inv (by rw [h0]; exact hp.ne')).fun_smul hγ).congr_deriv
    rw [h0]; funext i; simp [dir,h0]; field_simp; ring
  have hdf := (hF ⟨dir x,dir_unit hx⟩).differentiableAt (by simp)
  have hdf' : DifferentiableAt ℝ F (dir (γ 0)) := by rw [h0]; exact hdf
  have h₁ := (hl.fun_pow (n+1+2)).fun_mul (hdf'.hasFDerivAt.comp_hasDerivAt 0 hr)
  have h₂ := (hom_diff (n+1) hF (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have he := h₂.unique h₁
  simp only [h0,Function.comp_apply,map_smul,smul_eq_mul] at he
  rw [he,hom,nextHom]
  rw [show n+1+2-1 = n+2 by omega,show n+1+2 = n+2+1 by omega,pow_succ _ (n+2)]
  push_cast
  field_simp
  ring

theorem hom_smooth (n : ℕ) {F : X → ℝ} (hF : Angular F) : ContDiff ℝ n (hom n F) := by
  induction n generalizing F with
  | zero => simpa using (hom_diff 0 hF).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨hom_diff (n+1) hF,by simp,fun v => ?_⟩
    simp only [hom_deriv n hF v]
    exact ih (next_smooth n hF v)
end Twisted.Metric10
end


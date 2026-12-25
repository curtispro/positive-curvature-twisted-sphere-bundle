import FamRealMetricTrackCompact

/-! Compactness jointly in the point and normalized transverse vector,
then homogeneity to recover the lower bound on every vector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Schedule Spin Weighted
open ScaledBlocks (mass Vec)
open FamCollar (interiorBlocks)
variable {a κ C R : ℝ}

theorem sphere_lower {A : Quadratic}
    (h : ∀ v ∈ Metric.sphere (0 : Vec) 1, κ * mass 1 1 v < A v v) :
    ∀ v, κ * mass 1 1 v ≤ A v v := by
  intro v
  by_cases hz : v = 0
  · simp [hz,mass]
  have hv := norm_pos_iff.mpr hz
  have hn : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  have hs (b : ℝ) : mass 1 1 (b • v) = b^2 * mass 1 1 v := by
    simp only [mass,Pi.smul_apply,smul_eq_mul]
    ring
  have hh := h _ hn
  rw [hs,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hv))
  linarith only [hh]

theorem adjusted_cont : Continuous
    (fun z : Actual.Mat6 × Vec => Actual.adjusted z.1 z.2 z.2) := by
  simp only [Actual.adjusted_apply,Actual.pair]
  fun_prop

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0))
local notation "P" => (Actual.probe e he hr)

include hr₀ in
theorem lower (ha : 0 < a) (hk : 0 < κ)
    (hl : ∀ t, a ≤ t → a ≤ reflected t → ∀ v : Vec,
      κ * mass 1 1 v ≤ (interiorBlocks t).value v) :
    ∀ᶠ n in atTop, ∀ p ∈ region a, ∀ v,
      κ/2 * mass 1 1 v ≤ (P n (loc p)).B v v := by
  have h : ∀ᶠ n in atTop,
      ∀ z ∈ region a ×ˢ Metric.sphere (0 : Vec) 1,
      κ/2 * mass 1 1 z.2 < (P n (loc z.1)).B z.2 z.2 := by
    apply compact_eventually ((compact ha).prod (isCompact_sphere _ _))
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hn : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hu : p.1.val ≤ Real.pi - a := hp.1.2
    have ht := hl p.1.val hp.1.1 (by unfold reflected; linarith) v
    have hlt := (mul_lt_mul_of_pos_right (half_lt_self hk)
      (ScaledBlocks.mass_pos zero_lt_one zero_lt_one hn)).trans_le ht
    rw [← ref_adjusted p] at hlt
    have hp' : Tendsto (fun z : ℕ × Pt × Vec => (z.1,z.2.1))
        (atTop ×ˢ 𝓝 (p,v)) (atTop ×ˢ 𝓝 p) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto (p,v)).comp tendsto_snd)
    have hv' : Tendsto (fun z : ℕ × Pt × Vec => z.2.2)
        (atTop ×ˢ 𝓝 (p,v)) (𝓝 v) := (continuous_snd.tendsto (p,v)).comp tendsto_snd
    have hm : Continuous (mass 1 1) := by unfold mass; fun_prop
    have hi := ((hm.tendsto v).comp hv').const_mul (κ/2)
    have htend := ((six_data e he hr hr₀ p).1.comp hp').prodMk_nhds hv'
    have hx := hi.eventually_lt ((adjusted_cont.tendsto (refSix p 0,v)).comp htend) hlt
    simpa only [Function.comp_def,Actual.probe] using hx
  filter_upwards [h] with n hn p hp
  exact sphere_lower (A:=(P n (loc p)).B) fun v hv => hn (p,v) ⟨hp,hv⟩

include hr₀ in
theorem upper (ha : 0 < a) (h : ∀ p ∈ region a, ‖refH p‖ < C ∧ |refFixed p| < R) :
    ∀ᶠ n in atTop, ∀ p ∈ region a, ‖(P n (loc p)).H‖ < C ∧ |(P n (loc p)).fixed| < R := by
  apply compact_eventually (compact ha)
  intro p hp
  obtain ⟨_,hH,hf⟩ := six_data e he hr hr₀ p
  exact (hH.norm.eventually_lt_const (h _ hp).1).and (hf.abs.eventually_lt_const (h _ hp).2)

theorem rows {H : Weighted.Six → Weighted.Six → ℝ} (h : ‖H‖ < C)
    (hf : H 5 5 = 0) : Weighted.Rows C 1 1 H := by
  have ht (i j : Weighted.Six) : |H i j| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h.le)
  exact ⟨ht,fun i j _ _ => by simpa using ht i j,fun i j _ _ => by simpa using ht i j,hf⟩

end Twisted.Pass.Band
end

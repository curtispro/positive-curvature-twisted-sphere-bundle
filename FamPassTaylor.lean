import FamGap
import Mathlib.Analysis.Calculus.LHopital

/-! A convergent rescaled sectional curvature along a graph through a
flat has limit half the actual second derivative. This identification
does not demand a Taylor radius uniform in the graph or the metric. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Pass
open Filter Topology

theorem second_limit {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    Tendsto (fun s => f s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv f) 0 / 2)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hd : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hq := hasDerivAt_iff_tendsto_slope_zero.mp (hd.differentiableAt le_rfl).hasDerivAt
  simp only [zero_add,h₁,sub_zero,smul_eq_mul] at hq
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := deriv f) (g' := fun s => 2*s)
  · filter_upwards [(hf.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with s h
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  · exact Eventually.of_forall fun s => by simpa using (hasDerivAt_id' s).pow 2
  · filter_upwards [self_mem_nhdsWithin] with s hs using mul_ne_zero two_ne_zero hs
  · simpa only [h₀] using hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  · simpa using hs.pow 2
  · refine (hq.div_const (2:ℝ)).congr' (Eventually.of_forall fun s => ?_)
    change _ = deriv f s / (2*s)
    rw [div_mul_eq_div_div_swap,div_eq_inv_mul (deriv f s) s]

theorem second_eq {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    {a : ℝ} (h : Tendsto (fun s => f s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a)) :
    deriv (deriv f) 0 / 2 = a := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₀ : f 0 = 0 := by
    refine tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))) ?_
    have hh := h.mul (hs.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hne using div_mul_cancel₀ _ (pow_ne_zero _ hne)
  have h₁ : deriv f 0 = 0 := by
    apply HasDerivAt.deriv
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,h₀,sub_zero,smul_eq_mul]
    have hh := h.mul hs
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hne
    change s ≠ 0 at hne
    field_simp
  exact tendsto_nhds_unique (second_limit hf h₀ h₁) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem parameter_second {F : E × ℝ → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 F (x,0)) :
    ContinuousAt (fun y => deriv (deriv (fun s => F (y,s))) 0 / 2) x := by
  have h₁ := Atlas.final_deriv_contDiffAt (m:=1) (n:=2) hf le_rfl
  have h₂ := Atlas.final_deriv_contDiffAt (m:=0) (n:=1) h₁ le_rfl
  exact (h₂.continuousAt.comp (f:=fun y => (y,(0:ℝ)))
    (continuousAt_id.prodMk_nhds continuousAt_const)).div_const _

end Twisted.Pass
end

import StepMatched
import StepFactor

/-!
# First-order metric data on the shrinking collar

Extract the positive square roots after removing the vanishing factor.
The combination defining λ₃ is reduced to a continuous quotient before
estimating the five remainders on a common interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Factor9
open Gauge9 PolarCalculation Filter Topology
open scoped ContDiff

private theorem sqrt_factor {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ∃ r : ℝ → ℝ, ContDiffAt ℝ ∞ r 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sqrt (1+t^2*h t) = 1+t^2*r t := by
  have hc : ContDiffAt ℝ ∞ (fun t => 1+t^2*h t) 0 := by fun_prop
  have hs := hc.sqrt (by norm_num)
  refine ⟨fun t => h t / (Real.sqrt (1+t^2*h t)+1),
    hh.div (hs.add contDiffAt_const) (by norm_num),?_⟩
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t^2*h t :=
    hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
  have hn := Real.sqrt_nonneg (1+t^2*h t)
  field_simp
  nlinarith only [Real.sq_sqrt ht.le]

theorem f₁_factor : ∃ l : ℝ → ℝ, ContDiffAt ℝ ∞ l 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁ t = t*(1+t^2*l t) := by
  obtain ⟨L,hL,he⟩ := f₁sq_factor
  obtain ⟨l,hl,hf⟩ := sqrt_factor hL
  refine ⟨l,hl,?_⟩
  filter_upwards [near_regular,he,hf] with t ht he' hf'
  change Real.sqrt (f₁sq t) = _
  rw [he',show t^2 + t^4*L t = t^2*(1+t^2*L t) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.1.le,hf']

theorem f₂_factor : ∃ m : ℝ → ℝ, ContDiffAt ℝ ∞ m 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂ t = 1+t^2*m t := by
  obtain ⟨M,hM,he⟩ := f₂sq_factor
  obtain ⟨m,hm,hf⟩ := sqrt_factor
    (show ContDiffAt ℝ ∞ (fun t : ℝ => t^2*M t) 0 by fun_prop)
  refine ⟨m,hm,?_⟩
  filter_upwards [he,hf] with t he' hf'
  change Real.sqrt (f₂sq t) = _
  rw [he',show t^4*M t = t^2*(t^2*M t) by ring,hf']

private theorem diff_near {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt h (deriv h t) t := by
  have he := (hh.of_le (m:=1) (by norm_num)).eventually (by norm_num)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht using
    (ht.differentiableAt le_rfl).hasDerivAt

private theorem continuous_deriv {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ContinuousAt (deriv h) 0 := by
  exact ((hh.fderiv_right (m:=0) (by norm_num)).clm_apply
    (contDiffAt_const (c:=(1:ℝ)))).continuousAt

private theorem to_interior {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), p t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝 t, p u := by
  filter_upwards [near_regular,eventually_eventually_nhdsWithin.mpr hp] with t ht he
  rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht.1)] at he

theorem f₁_jet : ∃ l l' : ℝ → ℝ, ContDiffAt ℝ ∞ l 0 ∧ ContinuousAt l' 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁ t = t*(1+t^2*l t) ∧ deriv f₁ t = 1+t^2*l' t := by
  obtain ⟨l,hl,he⟩ := f₁_factor
  refine ⟨l,fun t => 3*l t + t*deriv l t,hl,?_,?_⟩
  · exact (continuousAt_const.mul hl.continuousAt).add
      (continuousAt_id.mul (continuous_deriv hl))
  filter_upwards [he,to_interior he,diff_near hl] with t ht hne hd
  refine ⟨ht,?_⟩
  have hi := hasDerivAt_id' t
  have h := hi.fun_mul ((((hi.fun_pow 2).fun_mul hd)).const_add 1)
  rw [(h.congr_of_eventuallyEq hne).deriv]
  ring

theorem f₂_jet : ∃ m m' : ℝ → ℝ, ContDiffAt ℝ ∞ m 0 ∧ ContinuousAt m' 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂ t = 1+t^2*m t ∧ deriv f₂ t = t*m' t := by
  obtain ⟨m,hm,he⟩ := f₂_factor
  refine ⟨m,fun t => 2*m t + t*deriv m t,hm,?_,?_⟩
  · exact (continuousAt_const.mul hm.continuousAt).add
      (continuousAt_id.mul (continuous_deriv hm))
  filter_upwards [he,to_interior he,diff_near hm] with t ht hne hd
  refine ⟨ht,?_⟩
  have hi := hasDerivAt_id' t
  have h := ((hi.fun_pow 2).fun_mul hd).const_add 1
  rw [(h.congr_of_eventuallyEq hne).deriv]
  ring


theorem lam₃_factor : ∃ n : ℝ → ℝ, ContDiffAt ℝ ∞ n 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), lam₃ t = t*n t := by
  obtain ⟨l,hl,h₁⟩ := f₁_factor
  obtain ⟨m,hm,h₂⟩ := f₂_factor
  refine ⟨fun t => ((1+t^2*l t)^2 + 2*m t + t^2*(m t)^2) /
    ((1+t^2*l t)*(1+t^2*m t)),?_,?_⟩
  · fun_prop (disch := norm_num)
  filter_upwards [near_regular,h₁,h₂] with t ht he₁ he₂
  have ht' := ht.1
  have h₁' : 0 < 1+t^2*l t := by
    have hpos := f₁_pos ht
    rw [he₁] at hpos
    exact pos_of_mul_pos_right hpos ht'.le
  have h₂' : 0 < 1+t^2*m t := he₂ ▸ f₂_pos ht
  unfold lam₃ d₁ d₂ d₃
  rw [he₁,he₂]
  field_simp
  ring

/-- A single bound for all five metric remainders on one punctured collar. -/
theorem metricJet : ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
    ∀ t, 0 < t → t < ε → PolarCalculation.MetricJet D t := by
  obtain ⟨l,l',hl,hl',h₁⟩ := f₁_jet
  obtain ⟨m,m',hm,hm',h₂⟩ := f₂_jet
  obtain ⟨n,hn,h₃⟩ := lam₃_factor
  let b := fun t => max |l t| (max |l' t| (max |m t| (max |m' t| |n t|)))
  have hc : ContinuousAt b 0 := hl.continuousAt.abs.max
    (hl'.abs.max (hm.continuousAt.abs.max (hm'.abs.max hn.continuousAt.abs)))
  let D := b 0 + 1
  have hd : b 0 < D := lt_add_one _
  have hpos : 0 < D := lt_of_le_of_lt ((abs_nonneg (l 0)).trans
    (le_max_left _ _)) hd
  have hbound := hc.eventually (gt_mem_nhds hd)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), MetricJet D t := by
    filter_upwards [h₁,h₂,h₃,hbound.filter_mono nhdsWithin_le_nhds]
      with t he₁ he₂ he₃ hb
    refine ⟨l t,l' t,m t,m' t,n t,he₁.1,he₁.2,he₂.1,he₂.2,he₃,?_⟩
    simpa only [b,max_le_iff] using hb.le
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨D,ε,hpos,hε,fun _ h₀ ht => h ⟨h₀,ht⟩⟩

end Twisted.Factor9
end

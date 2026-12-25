import FamMovingTaylor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Atlas Weighted Filter Topology

theorem moving_taylor {F : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (0,0)) :
    Tendsto (fun s => (F s s - F s 0 - deriv (F s) 0 * s) / s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv (F 0)) 0/2)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => deriv (deriv (F z.1)) z.2) (0,0) :=
    (final_deriv_contDiffAt (m:=0) (final_deriv_contDiffAt (m:=1) (n:=2) hf le_rfl) le_rfl).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := (hf.eventually (by simp)).and
    (hc.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ),
    self_mem_nhdsWithin] with s hs hn
  change s ≠ 0 at hn
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (s,t*s) ((0,0):ℝ×ℝ) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hs,?_⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt
      (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 2 (F s) (t*s) :=
    ((hδ' (hp t ht)).1).comp (f:=fun x => (s,x)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have hh := segment_two (L:=deriv (deriv (F 0)) 0) (half_pos hε) h (fun t ht => by
    have he := (hδ' (hp t ht)).2
    rw [Real.dist_eq] at he
    exact he.le)
  rw [Real.dist_eq,div_sub' (pow_ne_zero 2 hn),abs_div,abs_of_pos (sq_pos_of_ne_zero hn)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  simpa only [mul_comm (s^2)] using hh

theorem moving_limit {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (0,0))
    (h₀ : Tendsto (fun s => F s 0 / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a))
    (h₁ : Tendsto (fun s => deriv (F s) 0 / s) (𝓝[≠] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun s => F s s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv (F 0)) 0/2 + a + b)) := by
  apply (((moving_taylor hf).add h₀).add h₁).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  field_simp
  ring
end Twisted.Pass
end

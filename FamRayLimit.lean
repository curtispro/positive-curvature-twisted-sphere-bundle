import FamRayMatrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}

theorem cont_mat (i j : Fin 5) :
    Continuous (fun z : K × P × Angular => mat z.1 z.2.1 z.2.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp [mat,grid] <;> fun_prop

def difference (y : K × P × Angular) (i j : Fin 5) :=
  mat y.1 y.2.1 y.2.2 i j - mat y.1 base origin i j

theorem uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (0 : K) 2, ∀ p ∈ Metric.ball base δ,
      ∀ o ∈ Metric.ball origin δ, ∀ i j, |mat z p o i j - mat z base origin i j| ≤ 1/2560 := by
  have hc : Continuous difference := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (cont_mat i j).sub ((cont_mat i j).comp
      (continuous_fst.prodMk (continuous_const (y:=(base,origin)))))
  let S := {y : K × P × Angular | ‖difference y‖ < 1/2560}
  have ho : IsOpen S := isOpen_lt hc.norm continuous_const
  have hi : Metric.closedBall (0:K) 2 ×ˢ ({(base,origin)} : Set (P × Angular)) ⊆ S := by
    rintro ⟨z,p⟩ ⟨_,hp⟩
    change p = (base,origin) at hp
    subst p
    have hz : difference (z,base,origin) = 0 := by funext i j; simp [difference]
    simp [S,hz]
  obtain ⟨U,V,_,hV,h₁,h₂,hs⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton ho hi
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₂ (Set.mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz p hp o h' i j
  have hm : (p,o) ∈ Metric.ball (base,origin) δ := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hp h'
  have hu : ‖difference (z,p,o)‖ < 1/2560 :=
    hs (show (z,p,o) ∈ U ×ˢ V from ⟨h₁ hz,he hm⟩)
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (difference (z,p,o) i) j).trans
    ((norm_le_pi_norm (difference (z,p,o)) i).trans hu.le))

def scaled (x χ d e : ℝ) (o : Angular) (v : Vec) :=
  perturbation (mat (params χ d e) (FamCollar.inputs x χ) o) (scale x (W χ d e) v)

theorem stable : ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ x, 0 < x → x ≤ b →
    ∀ χ d e, Cutoff χ d e → 0 < W χ d e → ∀ o ∈ Metric.ball origin δ,
    (∀ κ, Weighted.Model κ x (W χ d e) (scaled x χ d e o)) ∧
    ∀ v, 1/104 * mass x (W χ d e) v ≤ scaled x χ d e o v := by
  obtain ⟨δ,hδ,h⟩ := uniform
  obtain ⟨b,hb,hb'⟩ := FamCollar.variables_uniform hδ
  refine ⟨b,δ,hb,hδ,?_⟩
  intro x hx hx' χ d e hχ hw o ho
  let E := mat (params χ d e) (FamCollar.inputs x χ) o - mat (params χ d e) base origin
  have he : ∀ i j, |E i j| ≤ 1/2560 :=
    h _ (variables_mem hχ hw) _ (hb' x hx hx' _ hχ.nonneg hχ.upper) _ ho
  have eqn (v : Vec) : scaled x χ d e o v = (TiltBound.reference x χ d e).value v +
      perturbation E (scale x (W χ d e) v) := by
    rw [← at_round hw]
    simp only [E,scaled,perturbation,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
    ring
  refine ⟨fun _ => .endRegion hx rfl (TiltBound.expansion hχ hx) (by norm_num) he eqn,fun v => ?_⟩
  have H := perturbation_bound E he (scale x (W χ d e) v)
  have h0 : 0 ≤ ∑ i, (scale x (W χ d e) v i)^2 := by positivity
  rw [mass_scale hw.le] at H h0
  rw [eqn]
  linarith only [h0,TiltBound.round_margin hχ x v,(abs_le.mp H).1]

end Twisted.Inward
end

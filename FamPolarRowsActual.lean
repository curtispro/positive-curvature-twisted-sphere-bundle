import FamPolarRowsError
/- First jet comparison for the actual background, uniform as the
flattening width shrinks. Only value and logarithmic first derivative
of the profile enter these estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open TiltBound (Valid)
open Schedule.Spin

lemma scalar_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label},
    SmoothInverse A → Ends A G → Strict G → Slow G → Valid ε → 0 < b →
    p ∈ Set.Icc (0:ℝ) 1 →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < 1/2 →
    ∀ i j, |metric G A ε b c x i j - conn a p c x i j| ≤ M * chartDepth c x ∧
    ∀ k, |dg (metric G A ε b) c x i j k - dg (conn a p) c x i j k| ≤ M * chartDepth c x := by
  obtain ⟨R,hR,hr⟩ := inputs_bound
  obtain ⟨L,hL,hl⟩ := error_bound ha
  have hL' := zero_le_one.trans hL
  have hR' := zero_le_one.trans hR
  refine ⟨max L (3*L*R),by positivity,?_⟩
  intro p ε b G A hi ht hg hs he hb hp c x hx hw hd i j
  let F := inputs G A ε b c
  let E := errorTerm a c i j
  have hs' := error_smooth ha c i j
  have hh := error_germ hi ht hg ε b hd i j
  have hu := (depth_reg c hw).1
  have hv : chartDepth c x ≤ 1 := by linarith
  obtain ⟨hf,hf'⟩ := hr hi ht hs he hb c x hx hw hv
  obtain ⟨h₀,h₁⟩ := hl c i j (F x) (inputs_ball he hb hs ht hp hx hw)
  constructor
  · rw [hh.eq_of_nhds,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_pow,abs_of_pos hu]
    exact (mul_le_mul (show chartDepth c x^2 ≤ chartDepth c x by nlinarith)
      (h₀.trans (le_max_left _ _)) (abs_nonneg _) hu.le).trans (mul_comm _ _).le
  intro k
  have hc : DifferentiableAt ℝ (fun y => conn a p c y i j) x :=
    ((CoreRow.conn_joint ha c i j).comp
      (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have he' : DifferentiableAt ℝ E (F x) := hs'.differentiable (by simp) _
  have hf'' : DifferentiableAt ℝ F x := hf
  have heF := he'.comp x hf''
  obtain ⟨hk,hq⟩ := hf' k
  have h₂ : chartDepth c x * |partialD k (E ∘ F) x| ≤ L*R := by
    rw [partialD,fderiv_comp x he' hf'',ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
    calc
      _ ≤ chartDepth c x * (L*‖fderiv ℝ F x (Atlas.e k)‖) :=
        mul_le_mul_of_nonneg_left (((fderiv ℝ E (F x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) hu.le
      _ = L * (chartDepth c x * ‖fderiv ℝ F x (Atlas.e k)‖) := by ring
      _ ≤ L*R := mul_le_mul_of_nonneg_left hq hL'
  let err := fun y => chartDepth c y^2 * (E ∘ F) y
  have hdr := depth_diff (c:=c) hw
  have herr : DifferentiableAt ℝ err x := (hdr.pow 2).mul heF
  have heq : dg (metric G A ε b) c x i j k - dg (conn a p) c x i j k = -partialD k err x := by
    change fderiv ℝ (fun y => metric G A ε b c y i j) x (Atlas.e k) - _ = _
    rw [hh.fderiv_eq]
    change fderiv ℝ (fun y => conn a p c y i j - err y) x (Atlas.e k) - _ = _
    rw [(hc.hasFDerivAt.fun_sub herr.hasFDerivAt).fderiv,
      ContinuousLinearMap.sub_apply]
    unfold dg partialD
    ring
  rw [heq,abs_neg]
  exact (pd_estimate hdr heF k hu hk h₀ h₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)

theorem actual_jet {u : ℝ} (hu : 0 < u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
      ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < 1/2 →
      ‖jet (e.background n ε b) c x - jet (conn (u^2) (amplitude n)) c x‖ ≤ M*chartDepth c x := by
  obtain ⟨M,hM,h⟩ := scalar_bound (sq_pos_of_pos hu)
  refine ⟨M,hM,?_⟩
  intro ρ B Q Y e
  filter_upwards [slow_eventually Y] with n hn ε b he hb c x hx hw hd
  have ht := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hm := h (e.diffeo n).2 ht (plan_strict (Y.x n) (Adaptive.Active.bound Y n))
    hn he hb (CoreRow.amplitude_unit n) c x hx hw hd
  have hp := mul_nonneg hM (depth_reg c hw).1.le
  rw [Prod.norm_def,max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hm i j).1
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun j => (pi_norm_le_iff_of_nonneg hp).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  exact (hm i j).2 k

end Twisted.Metric10.PolarRows
end

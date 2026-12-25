import FamPolarRowsEstimate
import FamEndIntervals
/- The shift and its ambient differential are small uniformly in the
spin label. Both estimates follow from the actual adaptive budget. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open Schedule.Spin

def Slow {a p : ℝ} (G : Gluing a p) := ∀ j (q : Label), |l G j q.val| ≤ 1 ∧
    ∀ v, |fderiv ℝ (l G j) q.val v| ≤ 1/8 * ‖v‖

theorem slow_eventually {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q) :
    ∀ᶠ n in atTop, Slow ((Y.x n).tiltData (Adaptive.Active.bound Y n)) := by
  filter_upwards [Y.converges 2 (show (0:ℝ) < 1/8 by norm_num)] with n hn
  intro j q
  have h (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (Pass.angles Y n) q.val‖ < 1/8 := by
    rw [((Pass.angles_germ Y n q).iteratedFDeriv ℝ k).self_of_nhds]
    exact hn.1 k hk q
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [← norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at h1
  let i : I4 := if j then 1 else 0
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I4 => ℝ) i
  have he : l ((Y.x n).tiltData (Adaptive.Active.bound Y n)) j = P ∘ Pass.angles Y n := by
    cases j <;> rfl
  rw [he]
  constructor
  · exact ((Real.norm_eq_abs _).symm.le.trans
      (norm_le_pi_norm (Pass.angles Y n q.val) i)).trans (by linarith)
  intro v
  rw [fderiv_comp _ P.differentiableAt ((Pass.angles_smooth Y n 1).differentiable le_rfl _),
    P.fderiv,ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (fderiv ℝ (Pass.angles Y n) q.val v) i).trans
    (((fderiv ℝ (Pass.angles Y n) q.val).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)))

lemma label_le (q : Label) : ‖q.val‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have h := Finset.single_le_sum (f:=fun j => q.val j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [q.property] at h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma generator_le (v : X) : ‖generatorI v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · simpa [generatorI] using norm_le_pi_norm v 1
  · simpa [generatorI] using norm_le_pi_norm v 0
  · simpa [generatorI] using norm_le_pi_norm v 3
  · simpa [generatorI] using norm_le_pi_norm v 2

lemma rotD_bound (θ k : ℝ) (q : Label) (v : X) :
    ‖rotD θ k q.val v‖ ≤ 2 * ‖v‖ + 2 * |k| := by
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  have h₁ : ‖Real.cos θ • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs];exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h₂ : ‖(-Real.sin θ * k) • q.val‖ ≤ |k| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (by positivity) (label_le q)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hs)
  have h₃ : ‖Real.sin θ • generatorI v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (generator_le v)
  have h₄ : ‖(Real.cos θ * k) • generatorI q.val‖ ≤ |k| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) ((generator_le _).trans (label_le q))).trans
      (mul_le_of_le_one_left (abs_nonneg _) hc)
  unfold rotD
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans
      (by linarith))

end Twisted.Metric10.PolarRows
end

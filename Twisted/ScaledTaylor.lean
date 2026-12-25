import Twisted.ScalarJet

/-!
# Taylor control along a rescaled line

F is the curvature on a normalized line in the metric and plane parameters.
The speed is s on a fixed plane or r+s on a graph. The differentiability
and third derivative bounds below concern F itself.
-/

set_option autoImplicit false
noncomputable section
namespace Twisted.Motion
open Filter Topology

private theorem deriv₂ {F : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 3 F x) :
    ContDiffAt ℝ 2 (deriv F) x :=
  (h.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

private theorem deriv₁ {F : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (deriv F) x :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

theorem scaledThirdOrder {F : ℝ → ℝ} {w a b c C : ℝ} (hw : 0 ≤ w)
    (h0 : F 0 = a) (h1 : deriv F 0 * w = b)
    (h2 : deriv (deriv F) 0 * w^2 = 2*c)
    (hd : ∀ x ∈ Set.Icc 0 w, ContDiffAt ℝ 3 F x)
    (hc : ∀ x ∈ Set.Icc 0 w, |deriv (deriv (deriv F)) x| ≤ C) :
    ThirdOrder (fun t => F (t*w) - a - t*b - t^2*c) (C*w^3) := by
  let R := fun t : ℝ => F (t*w) - a - t*b - t^2*c
  have nearby (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      ∀ᶠ u in 𝓝 t, ContDiffAt ℝ 3 F (u*w) :=
    (show ContinuousAt (fun u : ℝ => u*w) t by fun_prop).tendsto.eventually
      (ht.eventually (by simp))
  have D (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt R (deriv F (t*w)*w - b - 2*t*c) t := by
    have hi := hasDerivAt_id' t
    convert ((((ht.differentiableAt (by norm_num)).hasDerivAt.comp t (hi.mul_const w)).sub_const a).sub
      (hi.mul_const b)).sub ((hi.pow 2).mul_const c) using 1
    simp
  have D' (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt (deriv R) (deriv (deriv F) (t*w)*w^2 - 2*c) t := by
    have hi := hasDerivAt_id' t
    apply HasDerivAt.congr_of_eventuallyEq (f := fun u => deriv F (u*w)*w - b - 2*u*c)
    · have hf := ((deriv₂ ht).differentiableAt (by norm_num)).hasDerivAt
      convert (((hf.comp t (hi.mul_const w)).mul_const w).sub_const b).sub
        ((hi.const_mul 2).mul_const c) using 1
      ring
    · filter_upwards [nearby t ht] with u hu
      exact (D u hu).deriv
  have D'' (t : ℝ) (ht : ContDiffAt ℝ 3 F (t*w)) :
      HasDerivAt (deriv (deriv R)) (deriv (deriv (deriv F)) (t*w)*w^3) t := by
    have hi := hasDerivAt_id' t
    apply HasDerivAt.congr_of_eventuallyEq (f := fun u => deriv (deriv F) (u*w)*w^2 - 2*c)
    · have hf := ((deriv₁ (deriv₂ ht)).differentiableAt le_rfl).hasDerivAt
      convert ((hf.comp t (hi.mul_const w)).mul_const (w^2)).sub_const (2*c) using 1
      ring
    · filter_upwards [nearby t ht] with u hu
      exact (D' u hu).deriv
  have sub (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : t*w ∈ Set.Icc 0 w :=
    ⟨mul_nonneg ht.1 hw, mul_le_of_le_one_left hw ht.2⟩
  have hz : ContDiffAt ℝ 3 F (0*w) := hd _ (sub 0 ⟨le_rfl,zero_le_one⟩)
  change ThirdOrder R _
  refine ⟨by simp [R,h0], ?_, ?_, fun t ht => (D t (hd _ (sub t ht))).differentiableAt,
    fun t ht => (D' t (hd _ (sub t ht))).differentiableAt,
    fun t ht => (D'' t (hd _ (sub t ht))).differentiableAt, ?_⟩
  · rw [(D 0 hz).deriv]
    simp [h1]
  · rw [(D' 0 hz).deriv]
    simp [h2]
  · intro t ht
    rw [(D'' t (hd _ (sub t ht))).deriv, abs_mul, abs_of_nonneg (pow_nonneg hw 3)]
    exact mul_le_mul_of_nonneg_right (hc _ (sub t ht)) (pow_nonneg hw _)

/-- The actual curvature of the moving frame along the normalized line. -/
def graphLine {d : Data} {f : Atlas.Frame} (p : GraphPath d f)
    (K : ℝ → Atlas.Frame → ℝ) (s x : ℝ) : ℝ :=
  K (x / (p.r+s) * s) (p.frame (x / (p.r+s)))

/-- The third derivative bound is independent of the speed r+s.
The factor (r+s)³ comes from the chain rule. -/
theorem scalarGraph_of_line {d : Data} {f : Atlas.Frame} {p : GraphPath d f}
    {K : ℝ → Atlas.Frame → ℝ} {a g correction ρ B C : ℝ}
    (hmin : ∀ x : ℝ, d.Q p.t p.q ≤ p.r^2*x^2 + 2*g*x + a)
    (hB : 4 * (a - d.Q p.t p.q) ≤ B^2) (hr : 64 * C * p.r ≤ 1)
    (h0 : K 0 (p.frame 0) = 0)
    (h1 : ∀ s : ℝ, 0 < s → s < ρ → deriv (graphLine p K s) 0 = 0)
    (h2 : ∀ s : ℝ, 0 < s → s < ρ →
      deriv (deriv (graphLine p K s)) 0 * (p.r+s)^2 =
        2*(p.r^2 + 2*s*g + a*s^2 + s^2*correction))
    (hd : ∀ s : ℝ, 0 < s → s < ρ → ∀ x ∈ Set.Icc 0 (p.r+s),
      ContDiffAt ℝ 3 (graphLine p K s) x)
    (hc : ∀ s : ℝ, 0 < s → s < ρ → ∀ x ∈ Set.Icc 0 (p.r+s),
      |deriv (deriv (deriv (graphLine p K s))) x| ≤ C) :
    ScalarGraph p K a g correction ρ B C := by
  refine ⟨hmin,hB,hr,?_⟩
  intro s hs hsρ
  have hw : 0 < p.r+s := add_pos_of_nonneg_of_pos p.nonneg hs
  have hz : graphLine p K s 0 = 0 := by simp [graphLine,h0]
  have ht := scaledThirdOrder (b:=0) hw.le hz (by rw [h1 s hs hsρ, zero_mul])
    (h2 s hs hsρ) (hd s hs hsρ) (hc s hs hsρ)
  simpa only [graphLine, mul_div_cancel_right₀ _ hw.ne', sub_zero, mul_zero] using ht

theorem core_of_line {K : ℝ → ℝ} {ρ L C : ℝ}
    (h1 : (deriv K 0)^2 ≤ 4*L*K 0)
    (h2 : L+2 ≤ deriv (deriv K) 0 / 2)
    (hd : ∀ x ∈ Set.Ico 0 ρ, ContDiffAt ℝ 3 K x)
    (hc : ∀ x ∈ Set.Ico 0 ρ, |deriv (deriv (deriv K)) x| ≤ C) :
    Core K ρ L C := by
  refine ⟨deriv K 0, deriv (deriv K) 0 / 2, h1, h2, ?_⟩
  intro s hs hsρ
  have sub : Set.Icc 0 s ⊆ Set.Ico 0 ρ := fun _ h => ⟨h.1, h.2.trans_lt hsρ⟩
  have ht := scaledThirdOrder (F:=K) (a:=K 0) (b:=s*deriv K 0)
    (c:=s^2*(deriv (deriv K) 0/2)) hs.le rfl (mul_comm _ _) (by ring)
    (fun x hx => hd x (sub hx)) (fun x hx => hc x (sub hx))
  simpa only [mul_pow, mul_assoc] using ht

theorem far_of_line {K : ℝ → ℝ} {ρ δ C : ℝ} (h0 : δ ≤ K 0)
    (hd : ∀ x ∈ Set.Ico 0 ρ, DifferentiableAt ℝ K x)
    (hc : ∀ x ∈ Set.Ico 0 ρ, |deriv K x| ≤ C) :
    Far K ρ δ C := by
  refine ⟨h0,?_⟩
  intro s hs hsρ t ht
  have h : t*s ∈ Set.Ico 0 ρ := ⟨mul_nonneg ht.1 hs.le,
    (mul_le_of_le_one_left hs.le ht.2).trans_lt hsρ⟩
  have hh : HasDerivAt (fun u => K (u*s)) (deriv K (t*s)*s) t := by
    simpa only [one_mul] using (hd (t*s) h).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const s)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (hc (t*s) h) hs.le

end Twisted.Motion
end

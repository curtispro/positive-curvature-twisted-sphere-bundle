import StepPolar

/-!
# Uniform control of the Section 5 tilt cost up to both ends

All three entries of the first curvature block share a factor (1−x)²,
where x is the rational radial coordinate of Section 6. The reflected
block has the corresponding x² factor. Cancel these factors against the
two copies of each slope before estimating either inverse quadratic form.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.PolarCalculation
open Radial.Scaled Filter Topology

/-- The six scalar entries occur in their natural pairs B₁,B₂, then
E₁,G₂, then E₂,G₁. The second block uses the signed input −G₁. -/
def jetQ (t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) : ℝ :=
  B₁^2 + B₂^2 - cost (rad₁ t) (off₁ t) (ang₁ t) E₁ G₂ -
    cost (rad₂ t) (off₂ t) (ang₂ t) E₂ (-G₁)

theorem spinQ_jetQ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :
    spinQ u v σ t =
      jetQ t (spinB f₁ u σ t) (spinB f₂ v σ t)
        (deriv (spinB f₁ u σ) t) (spinG₂ u v σ t)
        (deriv (spinB f₂ v σ) t) (spinG₁ u v σ t) := rfl

/-- The entries left after division by (1−x)². -/
def scaledR (x : ℝ) := R x / (4 * (F x)^2 * (P x)^2)
def scaledA (x : ℝ) := 4 * (4*(1-x)^2 + 5*x^2) / (F x * G x)

def offNumerator (x : ℝ) :=
  let y := 1-x
  (-4)*s x*(x^2+2*y^2)*(x^2+3*y^2)*G x + 2*x^2*s x*(2*x^2+y^2)*F x

def scaledOff (x : ℝ) :=
  offNumerator x / (F x * G x * P x * Real.sqrt (F x * G x))

def scaledCost (x E D : ℝ) : ℝ :=
  cost (scaledR x) (scaledOff x) (scaledA x) E D

/-- The arguments e₁,g₂ have had a factor (1−x) removed, and e₂,g₁
have had a factor x removed. This expression has no singular denominators
on the closed radial interval. -/
def scaledQ (x B₁ B₂ e₁ g₂ e₂ g₁ : ℝ) :=
  B₁^2 + B₂^2 - scaledCost x e₁ g₂ - scaledCost (1-x) e₂ g₁

theorem c_factor (x : ℝ) : c x = x^2 * (1-x)^4 * offNumerator x := by
  have he : 3 * U x + P x - V x = 4*x^2*(x^2+3*(1-x)^2) := by
    unfold U V P F G s
    ring
  have hu : U x - P x = -(1-x)^4 := by
    unfold U F P s
    ring
  rw [c, he, hu]
  unfold offNumerator p q
  ring

theorem radial_factors_pos (x : ℝ) :
    0 < s x ∧ 0 < F x ∧ 0 < G x ∧ 0 < P x := by
  have hs : 0 < s x := by unfold s; nlinarith [sq_nonneg (2*x-1)]
  have hf : 0 < F x := by unfold F; unfold s at hs; nlinarith [sq_nonneg (1-x)]
  have hg : 0 < G x := by unfold G; unfold s at hs; nlinarith [sq_nonneg x]
  exact ⟨hs,hf,hg,by unfold P; positivity⟩

theorem scaledR_factor (x : ℝ) : R₁ x = (1-x)^2 * scaledR x := by
  unfold R₁ scaledR
  ring

theorem scaledA_factor (x : ℝ) : A₁ x = (1-x)^2 * scaledA x := by
  unfold A₁ scaledA
  ring

private theorem f_product {t : ℝ} (ht : regular t) :
    let x := radialMap t
    f₁ t * f₂ t = x * (1-x) * Real.sqrt (F x * G x) / P x := by
  let x := radialMap t
  have hx : x ∈ Set.Ioo (0:ℝ) 1 := radial_interior ht
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
  have hs : 0 < F x * G x := mul_pos hf hg
  have hr : 0 < x * (1-x) * Real.sqrt (F x * G x) / P x := by positivity
  have hl := mul_pos (f₁_pos ht) (f₂_pos ht)
  apply (sq_eq_sq₀ hl.le hr.le).mp
  rw [mul_pow, f₁_sq ht, f₂_sq ht]
  change a x * b x = (x * (1-x) * Real.sqrt (F x * G x) / P x)^2
  rw [a, b, U, V, div_pow, mul_pow, Real.sq_sqrt hs.le]
  ring

theorem off_factor {t : ℝ} (ht : regular t) :
    off₁ t = (1 - radialMap t)^2 * scaledOff (radialMap t) := by
  rw [off₁_eq ht, f_product ht, C, c_factor, scaledOff]
  have hx := radial_interior ht
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos (radialMap t)
  field_simp

set_option maxHeartbeats 1300000 in
theorem scaled_det (x : ℝ) :
    scaledR x * scaledA x - scaledOff x ^ 2 =
      s x * H x / ((F x)^2 * (G x)^3 * (P x)^2) := by
  obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
  rw [scaledR, scaledA, scaledOff, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos hf hg).le]
  field_simp
  unfold offNumerator R H F G s
  ring

theorem scaled_det_pos (x : ℝ) : 0 < scaledR x * scaledA x - scaledOff x ^ 2 := by
  obtain ⟨hs,hf,hg,hp⟩ := radial_factors_pos x
  have hh : 0 < H x := by
    by_cases hx : x = 0
    · norm_num [hx,H]
    · unfold H
      positivity
  rw [scaled_det]
  positivity

theorem cost_cancel {k : ℝ} (hk : k ≠ 0) (R c A e g : ℝ) :
    cost (k^2 * R) (k^2 * c) (k^2 * A) (k*e) (k*g) = cost R c A e g := by
  unfold cost
  rw [← mul_div_mul_left (A * e^2 - 2*c*e*g + R*g^2) (R*A-c^2) (pow_ne_zero 4 hk)]
  congr 1 <;> ring

theorem first_scaled {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₁ t) (off₁ t) (ang₁ t) ((1-radialMap t)*e) ((1-radialMap t)*g) =
      scaledCost (radialMap t) e g := by
  have hy := sub_pos.mpr (radial_interior ht).2
  rw [rad₁_eq ht, ang₁_eq ht, off_factor ht, scaledR_factor, scaledA_factor]
  exact cost_cancel hy.ne' _ _ _ _ _

theorem reflected_cost {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₂ t) (off₂ t) (ang₂ t) e (-g) =
      cost (rad₁ (reflected t)) (off₁ (reflected t)) (ang₁ (reflected t)) e g := by
  rw [rad₂_eq ht, ang₂_eq, off₂_eq ht]
  unfold cost
  rw [neg_sq, neg_sq]
  ring

theorem second_scaled {t : ℝ} (ht : regular t) (e g : ℝ) :
    cost (rad₂ t) (off₂ t) (ang₂ t) (radialMap t*e) (-(radialMap t*g)) =
      scaledCost (1-radialMap t) e g := by
  have hf := first_scaled (reflected_regular ht) e g
  have he : radialMap (reflected t) = 1 - radialMap t :=
    radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  rw [he, sub_sub_cancel] at hf
  rw [reflected_cost ht]
  exact hf

theorem jetQ_reflect {t : ℝ} (ht : regular t) (B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ E₁ G₂ E₂ G₁ = jetQ (reflected t) B₂ B₁ E₂ G₁ E₁ G₂ := by
  rw [jetQ, jetQ, reflected_cost ht, reflected_cost (reflected_regular ht), reflect_twice]
  ring

/-- Exact cancellation before any estimate. -/
theorem jetQ_factored {t : ℝ} (ht : regular t) (B₁ B₂ e₁ g₂ e₂ g₁ : ℝ) :
    jetQ t B₁ B₂ ((1-radialMap t)*e₁) ((1-radialMap t)*g₂)
      (radialMap t*e₂) (radialMap t*g₁) =
    scaledQ (radialMap t) B₁ B₂ e₁ g₂ e₂ g₁ := by
  rw [jetQ, first_scaled ht, second_scaled ht]
  rfl

theorem jetQ_scaled {t : ℝ} (ht : regular t) (B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ E₁ G₂ E₂ G₁ = scaledQ (radialMap t) B₁ B₂
      (E₁/(1-radialMap t)) (G₂/(1-radialMap t)) (E₂/radialMap t) (G₁/radialMap t) := by
  have hx := (radial_interior ht).1
  have hy := sub_pos.mpr (radial_interior ht).2
  rw [← jetQ_factored ht, mul_div_cancel₀ _ hy.ne', mul_div_cancel₀ _ hy.ne',
    mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne']

theorem continuous_scaledR : Continuous scaledR := by
  unfold scaledR
  apply Continuous.div
  · unfold R; fun_prop
  · unfold F P s; fun_prop
  · intro x
    obtain ⟨_,hf,_,hp⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledA : Continuous scaledA := by
  unfold scaledA
  apply Continuous.div
  · fun_prop
  · unfold F G; fun_prop
  · intro x
    obtain ⟨_,hf,hg,_⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledOff : Continuous scaledOff := by
  unfold scaledOff
  apply Continuous.div
  · unfold offNumerator F G s; fun_prop
  · unfold F G P s; fun_prop
  · intro x
    obtain ⟨_,hf,hg,hp⟩ := radial_factors_pos x
    positivity

theorem continuous_scaledCost {T : Type*} [TopologicalSpace T] {x e g : T → ℝ}
    (hx : Continuous x) (he : Continuous e) (hg : Continuous g) :
    Continuous (fun z => scaledCost (x z) (e z) (g z)) := by
  have hR := continuous_scaledR.comp hx
  have hA := continuous_scaledA.comp hx
  have hO := continuous_scaledOff.comp hx
  simp only [Function.comp_def] at hR hA hO
  unfold scaledCost cost
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => (scaled_det_pos (x z)).ne'

/-- Joint continuity of the scaled quadratic coefficient in x and
all six jet entries. This also applies at x = 0 and x = 1. -/
theorem continuous_scaledQ {T : Type*} [TopologicalSpace T]
    {x B₁ B₂ e₁ g₂ e₂ g₁ : T → ℝ}
    (hx : Continuous x) (hb₁ : Continuous B₁) (hb₂ : Continuous B₂)
    (he₁ : Continuous e₁) (hg₂ : Continuous g₂)
    (he₂ : Continuous e₂) (hg₁ : Continuous g₁) :
    Continuous (fun z => scaledQ (x z) (B₁ z) (B₂ z) (e₁ z) (g₂ z) (e₂ z) (g₁ z)) :=
  (((hb₁.pow 2).add (hb₂.pow 2)).sub (continuous_scaledCost hx he₁ hg₂)).sub
    (continuous_scaledCost (continuous_const.sub hx) he₂ hg₁)

/-- At the left end it suffices to extract x in the second pair only. -/
def leftQ (x B₁ B₂ E₁ G₂ e₂ g₁ : ℝ) :=
  scaledQ x B₁ B₂ (E₁/(1-x)) (G₂/(1-x)) e₂ g₁

theorem leftQ_exact {t : ℝ} (ht : regular t) (B₁ B₂ E₁ G₂ e₂ g₁ : ℝ) :
    jetQ t B₁ B₂ E₁ G₂ (radialMap t * e₂) (radialMap t * g₁) =
      leftQ (radialMap t) B₁ B₂ E₁ G₂ e₂ g₁ := by
  have hx := (radial_interior ht).1
  rw [jetQ_scaled ht, mul_div_cancel_left₀ _ hx.ne', mul_div_cancel_left₀ _ hx.ne']
  rfl

theorem continuousAt_scaledCost {T : Type*} [TopologicalSpace T]
    {z : T} {x e g : T → ℝ} (hx : ContinuousAt x z) (he : ContinuousAt e z)
    (hg : ContinuousAt g z) :
    ContinuousAt (fun w => scaledCost (x w) (e w) (g w)) z := by
  have hs : Continuous (fun t : ℝ × ℝ × ℝ => scaledCost t.1 t.2.1 t.2.2) :=
    continuous_scaledCost continuous_fst continuous_snd.fst continuous_snd.snd
  have hq : ContinuousAt (fun w => (x w,e w,g w)) z := hx.prodMk_nhds (he.prodMk_nhds hg)
  exact (hs.continuousAt (x := (x z,e z,g z))).comp (f := fun w => (x w,e w,g w)) hq

theorem continuousAt_leftQ {T : Type*} [TopologicalSpace T]
    {z : T} {x B₁ B₂ E₁ G₂ e₂ g₁ : T → ℝ}
    (hx : ContinuousAt x z) (hb₁ : ContinuousAt B₁ z) (hb₂ : ContinuousAt B₂ z)
    (he₁ : ContinuousAt E₁ z) (hg₂ : ContinuousAt G₂ z)
    (he₂ : ContinuousAt e₂ z) (hg₁ : ContinuousAt g₁ z) (hz : x z ≠ 1) :
    ContinuousAt (fun w => leftQ (x w) (B₁ w) (B₂ w) (E₁ w) (G₂ w) (e₂ w) (g₁ w)) z := by
  have hy : ContinuousAt (fun w => 1 - x w) z := continuousAt_const.sub hx
  have hn : 1 - x z ≠ 0 := sub_ne_zero.mpr hz.symm
  exact (((hb₁.pow 2).add (hb₂.pow 2)).sub
    (continuousAt_scaledCost hx (he₁.div hy hn) (hg₂.div hy hn))).sub
      (continuousAt_scaledCost hy he₂ hg₁)

/-- Endpoint values of the rescaled blocks. The order is R, C₃−Cᵢ, A.
The second block in scaledQ uses the reflected sign convention. -/
theorem scaled_values :
    (scaledR 0, scaledOff 0, scaledA 0) = (37/16, -3, 4) ∧
    (scaledR 1, scaledOff 1, scaledA 1) = (3/2, -3/2, 5) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [scaledR,scaledA,scaledOff,offNumerator,R,F,G,P,s,h4]

theorem uniform_cost (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x e g : ℝ, x ∈ Set.Icc (0:ℝ) 1 →
      |e| ≤ M → |g| ≤ M → |scaledCost x e g| ≤ C := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => scaledCost z.1 z.2.1 z.2.2) :=
    continuous_scaledCost continuous_fst continuous_snd.fst continuous_snd.snd
  have hD := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -M) (b := M)).prod (isCompact_Icc (a := -M) (b := M)))
  obtain ⟨C,hC⟩ := hD.bddAbove_image hc.abs.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x e g hx he hg
  exact (hC ⟨(x,e,g),⟨hx,abs_le.mp he,abs_le.mp hg⟩,rfl⟩).trans (le_max_right _ _)

theorem uniform_scaled (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x B₁ B₂ e₁ g₂ e₂ g₁ : ℝ, x ∈ Set.Icc (0:ℝ) 1 →
      |B₁| ≤ M → |B₂| ≤ M → |e₁| ≤ M → |g₂| ≤ M → |e₂| ≤ M → |g₁| ≤ M →
      |scaledQ x B₁ B₂ e₁ g₂ e₂ g₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_cost M
  refine ⟨2 * M^2 + 2*C, by positivity, ?_⟩
  intro x B₁ B₂ e₁ g₂ e₂ g₁ hx hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hy : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have h₁ : B₁^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb₁ 2
  have h₂ : B₂^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb₂ 2
  unfold scaledQ
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hc _ _ _ hx he₁ hg₂)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hc _ _ _ hy he₂ hg₁)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg B₁, sq_nonneg B₂]

theorem uniform (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      |E₁| ≤ M * (1-radialMap t) → |G₂| ≤ M * (1-radialMap t) →
      |E₂| ≤ M * radialMap t → |G₁| ≤ M * radialMap t →
      |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_scaled M
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hx := radial_interior ht
  have hy := sub_pos.mpr hx.2
  rw [jetQ_scaled ht]
  exact hc _ _ _ _ _ _ _ ⟨hx.1.le,hx.2.le⟩ hb₁ hb₂
    (by rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]; exact he₁)
    (by rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]; exact hg₂)
    (by rw [abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]; exact he₂)
    (by rw [abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]; exact hg₁)

theorem uniform_left (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t → radialMap t ≤ 1/2 →
      |B₁| ≤ M → |B₂| ≤ M → |E₁| ≤ M → |G₂| ≤ M →
      |E₂| ≤ M * radialMap t → |G₁| ≤ M * radialMap t →
      |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform (2*M)
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hx hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hm := (abs_nonneg _).trans hb₁
  have hm' : M ≤ 2*M := by linarith
  have hy : M ≤ 2*M*(1-radialMap t) := by linarith [mul_le_mul_of_nonneg_left hx hm]
  have hh := mul_le_mul_of_nonneg_right hm' (radial_interior ht).1.le
  exact hc _ _ _ _ _ _ _ ht (hb₁.trans hm') (hb₂.trans hm') (he₁.trans hy)
    (hg₂.trans hy) (he₂.trans hh) (hg₁.trans hh)

theorem uniform_right (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t → 1/2 ≤ radialMap t →
      |B₁| ≤ M → |B₂| ≤ M →
      |E₁| ≤ M * (1-radialMap t) → |G₂| ≤ M * (1-radialMap t) →
      |E₂| ≤ M → |G₁| ≤ M → |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_left M
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hx hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have he : radialMap (reflected t) = 1 - radialMap t :=
    radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  rw [jetQ_reflect ht]
  exact hc _ _ _ _ _ _ _ (reflected_regular ht) (by rw [he]; linarith)
    hb₂ hb₁ he₂ hg₁ (by rw [he]; exact he₁) (by rw [he]; exact hg₂)

/-- Comparison with the physical inward distance. The radial coordinate
has derivative (x²+(1−x)²)/2 between 1/4 and 1/2. -/
theorem radial_comparison {t : ℝ} (ht : regular t) :
    t ≤ 4 * radialMap t ∧ radialMap t ≤ t/2 := by
  have hsub : Set.Icc (0:ℝ) t ⊆ Set.uIcc (0:ℝ) Real.pi :=
    fun _ hy => Set.Icc_subset_uIcc ⟨hy.1,hy.2.trans ht.2.le⟩
  have hd : ∀ y ∈ Set.Ioo (0:ℝ) t,
      HasDerivAt radialMap (s (radialMap y)/2) y :=
    fun y hy => radial_deriv y (hsub ⟨hy.1.le,hy.2.le⟩)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope radialMap
    (fun y => s (radialMap y)/2) ht.1 (radial_cont.mono hsub) hd
  rw [radial_zero, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at he
  have hc := radial_closed (hsub ⟨hz.1.le,hz.2.le⟩)
  have h₁ : 1/2 ≤ s (radialMap z) := by
    unfold s
    nlinarith [sq_nonneg (2 * radialMap z - 1)]
  have h₂ : s (radialMap z) ≤ 1 := by
    unfold s
    nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right h₁ ht.1.le]
  · linarith only [he, mul_le_mul_of_nonneg_right h₂ ht.1.le]

/-- One constant for both ends when the input estimates use physical
inward distances t and π−t. -/
theorem uniform_time (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      |E₁| ≤ M * (Real.pi-t) → |G₂| ≤ M * (Real.pi-t) →
      |E₂| ≤ M * t → |G₁| ≤ M * t → |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform (4*M)
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ he₁ hg₂ he₂ hg₁
  have hm := (abs_nonneg _).trans hb₁
  have hm' : M ≤ 4*M := by linarith
  have hl : M*t ≤ 4*M*radialMap t := by
    linarith only [mul_le_mul_of_nonneg_left (radial_comparison ht).1 hm]
  have hr : M*(Real.pi-t) ≤ 4*M*(1-radialMap t) := by
    have ht' := (radial_comparison (reflected_regular ht)).1
    unfold reflected at ht'
    rw [radial_reflection (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)] at ht'
    linarith only [mul_le_mul_of_nonneg_left ht' hm]
  exact hc _ _ _ _ _ _ _ ht (hb₁.trans hm') (hb₂.trans hm') (he₁.trans hr)
    (hg₂.trans hr) (he₂.trans hl) (hg₁.trans hl)

/-- Physical collars of width at most one. Only the singular pair must
have linear decay on the respective collar. -/
theorem uniform_collars (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ, regular t →
      |B₁| ≤ M → |B₂| ≤ M →
      ((t ≤ 1 ∧ |E₁| ≤ M ∧ |G₂| ≤ M ∧ |E₂| ≤ M*t ∧ |G₁| ≤ M*t) ∨
       (Real.pi-t ≤ 1 ∧ |E₁| ≤ M*(Real.pi-t) ∧ |G₂| ≤ M*(Real.pi-t) ∧
         |E₂| ≤ M ∧ |G₁| ≤ M)) → |jetQ t B₁ B₂ E₁ G₂ E₂ G₁| ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_time M
  refine ⟨C,hC,?_⟩
  intro t B₁ B₂ E₁ G₂ E₂ G₁ ht hb₁ hb₂ h
  have hm := (abs_nonneg _).trans hb₁
  rcases h with ⟨hl,h₁,h₂,h₃,h₄⟩ | ⟨hr,h₁,h₂,h₃,h₄⟩
  · have hx : M ≤ M*(Real.pi-t) :=
      le_mul_of_one_le_right hm (by linarith [Real.pi_gt_three])
    exact hc _ _ _ _ _ _ _ ht hb₁ hb₂ (h₁.trans hx) (h₂.trans hx) h₃ h₄
  · have hx : M ≤ M*t := le_mul_of_one_le_right hm (by linarith [Real.pi_gt_three])
    exact hc _ _ _ _ _ _ _ ht hb₁ hb₂ h₁ h₂ (h₃.trans hx) (h₄.trans hx)


theorem leftQ_zero (B₁ B₂ E₁ G₂ e₂ g₁ : ℝ) :
    leftQ 0 B₁ B₂ E₁ G₂ e₂ g₁ =
      B₁^2 + B₂^2 - cost (37/16) (-3) 4 E₁ G₂ - cost (3/2) (-3/2) 5 e₂ g₁ := by
  obtain ⟨h₁,h₂⟩ := scaled_values
  simp only [Prod.mk.injEq] at h₁ h₂
  simp only [leftQ,scaledQ,scaledCost,sub_zero,div_one,
    h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]

private theorem trivar_limit {I : Type*} {l : Filter I} {x e g : I → ℝ} {x₀ e₀ g₀ : ℝ}
    (φ : ℝ → ℝ → ℝ → ℝ) (hs : Continuous (fun z : ℝ × ℝ × ℝ => φ z.1 z.2.1 z.2.2))
    (hx : Tendsto x l (𝓝 x₀)) (he : Tendsto e l (𝓝 e₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i => φ (x i) (e i) (g i)) l (𝓝 (φ x₀ e₀ g₀)) :=
  (hs.tendsto (x₀,e₀,g₀)).comp (hx.prodMk_nhds (he.prodMk_nhds hg))

private theorem cost_limit {I : Type*} {l : Filter I} {x e g : I → ℝ} {x₀ e₀ g₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (he : Tendsto e l (𝓝 e₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i => scaledCost (x i) (e i) (g i)) l (𝓝 (scaledCost x₀ e₀ g₀)) := by
  have hs : Continuous (fun z : ℝ × ℝ × ℝ => scaledCost z.1 z.2.1 z.2.2) :=
    continuous_scaledCost continuous_fst continuous_snd.fst continuous_snd.snd
  exact trivar_limit scaledCost hs hx he hg

/-- The actual limit, allowing the jets and the matching width to vary
along any filter. Only the two weighted slopes require rescaling. -/
theorem jetQ_left_limit {I : Type*} {l : Filter I}
    {t B₁ B₂ E₁ G₂ E₂ G₁ : I → ℝ} {a b c d e f : ℝ}
    (ht : ∀ᶠ i in l, regular (t i)) (hx : Tendsto (fun i => radialMap (t i)) l (𝓝 0))
    (h₁ : Tendsto B₁ l (𝓝 a)) (h₂ : Tendsto B₂ l (𝓝 b))
    (h₃ : Tendsto E₁ l (𝓝 c)) (h₄ : Tendsto G₂ l (𝓝 d))
    (h₅ : Tendsto (fun i => E₂ i / radialMap (t i)) l (𝓝 e))
    (h₆ : Tendsto (fun i => G₁ i / radialMap (t i)) l (𝓝 f)) :
    Tendsto (fun i => jetQ (t i) (B₁ i) (B₂ i) (E₁ i) (G₂ i) (E₂ i) (G₁ i)) l
      (𝓝 (leftQ 0 a b c d e f)) := by
  have hy := (tendsto_const_nhds (x := (1:ℝ))).sub hx
  have hd : (1:ℝ) - 0 ≠ 0 := by norm_num
  have hc := cost_limit hx (h₃.div hy hd) (h₄.div hy hd)
  have hf := cost_limit hy h₅ h₆
  refine ((((h₁.pow 2).add (h₂.pow 2)).sub hc).sub hf).congr' ?_
  filter_upwards [ht] with i hi using (jetQ_scaled hi _ _ _ _ _ _).symm

end Twisted.PolarCalculation
end

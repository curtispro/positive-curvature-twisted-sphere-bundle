import Twisted.SmoothAverage

/-!
# Ambient smoothness of the two correcting coefficients

Split the time kernel at its corner. For the triangular radial primitive,
write an integral from zero to a variable limit as an integral from zero
to one. This also proves smoothness at the zero limit.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

def SmoothField (v : FieldOnCylinder) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
    ∀ t (q : Label), F (t,q.val) = v t q

theorem SmoothTrimmed.potential {d : Data} (h : SmoothTrimmed d) {T : ℝ} (hT : 0 < T) :
    ∃ U : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (U i)) ∧
      ∀ i (q : Label), U i q.val = d.U T i q := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨Φ,hΦ,hp⟩ := d.b.smoothFlow
  let H (i : Side) (p : ℝ × Atlas.X) := V i (Φ p)
  let L (i : Side) (p : ℝ × Atlas.X) := (T + p.1) ^ 2 * H i p
  let R (i : Side) (p : ℝ × Atlas.X) := (T - p.1) ^ 2 * H i p
  have hH (i : Side) (n : ℕ) : ContDiff ℝ n (H i) := (hV i n).comp (hΦ n)
  have hL (i : Side) (n : ℕ) : ContDiff ℝ n (L i) :=
    ((contDiff_const.add contDiff_fst).pow 2).mul (hH i n)
  have hR (i : Side) (n : ℕ) : ContDiff ℝ n (R i) :=
    ((contDiff_const.sub contDiff_fst).pow 2).mul (hH i n)
  refine ⟨fun i x => -((∫ t in (-T)..(0 : ℝ), L i (t,x)) +
      (∫ t in (0 : ℝ)..T, R i (t,x))) / (4 * T),
    fun i n => ((smooth_label_integral (-T) 0 n (hL i)).add
      (smooth_label_integral 0 T n (hR i))).neg.div_const (4*T), ?_⟩
  intro i q
  let K (t : ℝ) := (T - |t|) ^ 2 * d.V i (d.b.φ t q)
  have hK : Continuous K := by
    have hk : Continuous (fun t : ℝ => (T - |t|) ^ 2 * H i (t,q.val)) :=
      ((continuous_const.sub continuous_id.abs).pow 2).mul
        ((hH i 0).continuous.comp (Continuous.prodMk_left q.val))
    simpa only [H, hp, he] using hk
  have hl : (∫ t in (-T)..(0 : ℝ), L i (t,q.val)) = ∫ t in (-T)..(0 : ℝ), K t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (neg_nonpos.mpr hT.le)] at ht
    simp only [L, H, K, hp, he, abs_of_nonpos ht.2, sub_neg_eq_add]
  have hr : (∫ t in (0 : ℝ)..T, R i (t,q.val)) = ∫ t in (0 : ℝ)..T, K t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [R, H, K, hp, he, abs_of_nonneg ht.1]
  dsimp only
  rw [hl, hr, intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable (μ := volume) (-T) 0) (hK.intervalIntegrable (μ := volume) 0 T)]
  rfl

theorem SmoothTrimmed.smoothTime {d : Data} (h : SmoothTrimmed d) {T : ℝ}
    (hT : 0 < T) (hβ : d.β = Fill.beta) : SmoothField (timeCorrection d T) := by
  obtain ⟨U,hU,he⟩ := h.potential hT
  let G (i : Side) (p : ℝ × Atlas.X) := Fill.beta i p.1 * U i p.2
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) :=
    ((Fill.beta_smooth i n).comp contDiff_fst).mul ((hU i n).comp contDiff_snd)
  refine ⟨fun p => 2 * (G .minus p + G .plus p),
    fun n => contDiff_const.mul ((hG .minus n).add (hG .plus n)), ?_⟩
  intro t q
  simp only [G, he, timeCorrection, hβ]

theorem SmoothTrimmed.smoothQ₃ {d : Data} (h : SmoothTrimmed d) (T : ℝ)
    (hβ : d.β = Fill.beta) : SmoothField (d.Q₃ T) := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨A,hA,ha⟩ := h.averages T
  obtain ⟨F,hF,hf⟩ := h
  let G (i : Side) (p : ℝ × Atlas.X) := Fill.beta i p.1 * (V i p.2 - A i p.2)
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) :=
    ((Fill.beta_smooth i n).comp contDiff_fst).mul
      (((hV i n).comp contDiff_snd).sub ((hA i n).comp contDiff_snd))
  refine ⟨fun p => F p - (G .minus p + G .plus p),
    fun n => (hF n).sub ((hG .minus n).add (hG .plus n)), ?_⟩
  intro t q
  simp only [G, hf, he, ha, Data.Q₃, hβ]

theorem scale_unit_integral (f : ℝ → ℝ) (t : ℝ) :
    t * (∫ r in (0 : ℝ)..1, f (t*r)) = ∫ y in (0 : ℝ)..t, f y := by
  by_cases ht : t = 0
  · simp [ht]
  rw [intervalIntegral.integral_comp_mul_left f ht, mul_zero, mul_one, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem SmoothTrimmed.smoothRadial {d : Data} (h : SmoothTrimmed d) {T : ℝ}
    (hβ : d.β = Fill.beta) (b : Filling d T) : SmoothField (d.radialPrimitive T b.B) := by
  obtain ⟨G,hG,hg⟩ := h.smoothQ₃ T hβ
  obtain ⟨B,hB,hb⟩ := b.smooth
  let Φ (p : ℝ × ℝ × Atlas.X) := (p.2.1 * p.1, p.2.2)
  let H (p : ℝ × ℝ × Atlas.X) := (p.2.1 - p.2.1 * p.1) * (G (Φ p) - B (Φ p))
  have hH (n : ℕ) : ContDiff ℝ n H := by
    have hx : ContDiff ℝ n (fun p : ℝ × ℝ × Atlas.X => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hΦ : ContDiff ℝ n Φ :=
      (hx.mul contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)
    exact (hx.sub (hx.mul contDiff_fst)).mul (((hG n).comp hΦ).sub ((hB n).comp hΦ))
  refine ⟨fun p => 2 * (p.1 * (∫ r in (0 : ℝ)..1, H (r,p))),
    fun n => contDiff_const.mul (contDiff_fst.mul (smooth_label_integral 0 1 n hH)), ?_⟩
  intro t q
  simp only [H, Φ, hg, hb, Data.radialPrimitive]
  exact congrArg (fun z : ℝ => 2 * z)
    (scale_unit_integral (fun y => (t-y) * (d.Q₃ T y q - b.B y q)) t)

end Twisted
end

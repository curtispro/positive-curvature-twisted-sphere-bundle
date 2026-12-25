import Twisted.Background
import Twisted.Gram

/-!
# Turning two moment bounds into sectional positivity

The remainder estimate is stated AFTER moving the test plane. In the interior
it must hold as a lower estimate for EVERY independent pair. This prevents the
weaker assertion on the old zero planes from being substituted by accident.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted
open MeasureTheory

/-- The two dual bumps of Section 13, and integrability at the radial ends. -/
structure DualBumps (d : Data) : Prop where
  trimmed : ∀ i q, IntervalIntegrable (fun t => weight i t * d.trimmed t q)
    volume 0 Real.pi
  bump : ∀ i j (r : ℝ), IntervalIntegrable (fun t => weight i t * d.β j t * r)
    volume 0 Real.pi
  dual : ∀ i j, (∫ t in (0 : ℝ)..Real.pi, weight i t * d.β j t) =
    if i = j then (1 : ℝ) else 0

/-- Integrating the two-bump correction gives exactly the finite-time means. -/
theorem corrected_moments {d : Data} (h : DualBumps d) (T : ℝ) (i : Side) (q : Label) :
    moment i (d.Q₃ T) q = d.avg T i q := by
  let x := d.V .minus q - d.avg T .minus q
  let y := d.V .plus q - d.avg T .plus q
  have hfun : (fun t => weight i t * d.Q₃ T t q) =
      (fun t => weight i t * d.trimmed t q -
        (weight i t * d.β .minus t * x + weight i t * d.β .plus t * y)) := by
    funext t
    dsimp only [Data.Q₃, x, y]
    ring
  have hm := h.bump i .minus x
  have hp := h.bump i .plus y
  unfold moment
  rw [hfun, intervalIntegral.integral_sub (h.trimmed i q) (hm.add hp),
      intervalIntegral.integral_add hm hp,
      intervalIntegral.integral_mul_const x, intervalIntegral.integral_mul_const y,
      h.dual i .minus, h.dual i .plus]
  change d.V i q - ((if i = Side.minus then (1 : ℝ) else 0) * x +
    (if i = Side.plus then (1 : ℝ) else 0) * y) = d.avg T i q
  cases i <;> simp [x, y]

/-- Section 13 uses these extension operators to write cylinder tensors in
the bundle charts. Their smoothness and curvature effects require proofs. -/
structure Lift where
  radial : (ℝ → ℝ) → Atlas.Tensor → Atlas.Tensor
  dtSq : FieldOnCylinder → Atlas.Tensor
  alphaSq : FieldOnCylinder → Atlas.Tensor

def timeCorrection (d : Data) (T : ℝ) : FieldOnCylinder :=
  fun t q => 2 * (d.β .minus t * d.U T .minus q + d.β .plus t * d.U T .plus q)

def second (d : Data) (l : Lift) (T : ℝ) (B : FieldOnCylinder) : Atlas.Tensor :=
  fun c p i j => d.scale * d.kBand c p i j + 2 * l.radial d.F d.g c p i j +
    l.dtSq (timeCorrection d T) c p i j + l.alphaSq (d.radialPrimitive T B) c p i j

/-- Desired positive bump and moment matching. -/
structure Filling (d : Data) (T : ℝ) where
  B : FieldOnCylinder
  floor : ℝ
  floor_pos : 0 < floor
  nonneg : ∀ t q, regular t → 0 ≤ B t q
  interior : ∀ t q, regular t → 1 / 2 ≤ d.cut t → floor ≤ B t q
  matchMoments : ∀ i q, moment i B q = moment i (d.Q₃ T) q
  interiorSupport : ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi - a < t → B t q = 0
  smooth : ∃ f : ℝ × Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧
    ∀ t (q : Label), f (t,q.val) = B t q

/-- Local sign information in the part removed by the cutoff. -/
structure Collar (d : Data) : Prop where
  cut_le : ∀ t, regular t → d.cut t ≤ 1
  good : ∀ t q, regular t → d.cut t < 1 → 1 ≤ d.Q₂ t q

/-- The actual linearization formula needed for the chosen extension.
Its right side splits the band, conformal, time and radial contributions. -/
def CorrectionIdentity (d : Data) (l : Lift) (T : ℝ) (B : FieldOnCylinder) : Prop :=
  ∀ t q, regular t →
    d.b.lin (second d l T B) t q =
      d.scale * d.band t q - deriv (deriv d.F) t -
      (d.β .minus t * (d.V .minus q - d.avg T .minus q) +
       d.β .plus t * (d.V .plus q - d.avg T .plus q)) -
      (d.Q₃ T t q - B t q)

/-- The integration by parts in time in Section 13. -/
def TimeEquation (d : Data) (T : ℝ) : Prop :=
  ∀ i q, along d.b.φ (along d.b.φ (d.U T i)) q = d.V i q - d.avg T i q

/-- The second derivative of the integral with triangular radial kernel. -/
def RadialEquation (d : Data) (T : ℝ) (B : FieldOnCylinder) : Prop :=
  ∀ t q, regular t → deriv (deriv (fun y => d.radialPrimitive T B y q)) t =
    2 * (d.Q₃ T t q - B t q)

/-- Evaluate the linearization on the four summands of the actual tensor. -/
def Linearization (d : Data) (l : Lift) (T : ℝ) (B : FieldOnCylinder) : Prop :=
  ∀ t q, regular t →
    d.b.lin (second d l T B) t q =
      d.scale * d.band t q - deriv (deriv d.F) t -
      (d.β .minus t * along d.b.φ (along d.b.φ (d.U T .minus)) q +
       d.β .plus t * along d.b.φ (along d.b.φ (d.U T .plus)) q) -
      deriv (deriv (fun y => d.radialPrimitive T B y q)) t / 2

theorem correction_identity {d : Data} {l : Lift} {T : ℝ} {B : FieldOnCylinder}
    (htime : TimeEquation d T) (hrad : RadialEquation d T B)
    (hlin : Linearization d l T B) : CorrectionIdentity d l T B := by
  intro t q ht
  rw [hlin t q ht, htime .minus q, htime .plus q, hrad t q ht]
  ring

def coefficient (d : Data) (k : Atlas.Tensor) : FieldOnCylinder :=
  fun t q => d.Q t q + d.b.lin k t q

theorem corrected_value {d : Data} {l : Lift} {T : ℝ} {B : FieldOnCylinder}
    (h : CorrectionIdentity d l T B) (t : ℝ) (q : Label) (ht : regular t) :
    coefficient d (second d l T B) t q = (1 - d.cut t) * d.Q₂ t q + B t q := by
  unfold coefficient
  rw [h t q ht]
  unfold Data.Q₃ Data.trimmed Data.Q₂ Data.Q₁
  ring

theorem coefficient_floor {d : Data} {l : Lift} {T : ℝ}
    (h : Collar d) (b : Filling d T) (hi : CorrectionIdentity d l T b.B)
    (t : ℝ) (q : Label) (ht : regular t) :
    min (1/2 : ℝ) b.floor ≤ coefficient d (second d l T b.B) t q := by
  rw [corrected_value hi t q ht]
  have hm := h.cut_le t ht
  rcases lt_or_ge (d.cut t) (1/2) with hc | hc
  · have hq := h.good t q ht (by linarith)
    have hx := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hq)
    refine le_trans (min_le_left _ _) ?_
    linarith only [hc, b.nonneg t q ht, hx]
  · have hz : 0 ≤ (1 - d.cut t) * d.Q₂ t q := by
      rcases lt_or_eq_of_le hm with hh | hh
      · exact mul_nonneg (sub_nonneg.mpr hm) (le_trans zero_le_one (h.good t q ht hh))
      · rw [hh, sub_self, zero_mul]
    refine le_trans (min_le_right _ _) ?_
    linarith only [hz, b.interior t q ht hc]


/-- On the interior one can take a basis that puts the positive tilt
Hessian in two blocks. The scalar term may also include the change of
gauge. Its identification with the actual expansion is an input. -/
structure TiltJet where
  constantTerm : ℝ
  first : Radial.Block
  second : Radial.Block

def TiltJet.eval (j : TiltJet) (ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  j.constantTerm + Radial.tilt 0 0 j.first j.second ξ₁ ξ₂ η₁ η₂

def TiltJet.minimum (j : TiltJet) : ℝ :=
  j.constantTerm + Radial.minimized 0 0 j.first j.second

theorem TiltJet.lower (j : TiltJet) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    j.minimum ≤ j.eval ξ₁ ξ₂ η₁ η₂ :=
  add_le_add (le_refl j.constantTerm)
    ((Radial.tilt_minimum 0 0 j.first j.second).1 ξ₁ ξ₂ η₁ η₂)

/-- Required uniform Taylor estimate and the separate estimate on the cores.
The second branch alone has no sign until coefficient_floor has been proved. -/
structure Remainder (d : Data) (k : Atlas.Tensor) where
  radius : ℝ
  radius_pos : 0 < radius
  C : ℝ
  C_nonneg : 0 ≤ C
  inv : ℝ → Atlas.Tensor
  metric : ∀ s, 0 < s → s < radius → Atlas.IsMetric (Atlas.family d.g d.h₁ k s) (inv s)
  jet : ℝ → Label → TiltJet
  identify : ∀ t q, regular t → d.Q t q = (jet t q).minimum
  moving : ∀ s, 0 < s → s < radius → ∀ f : Atlas.Frame,
    let K := Atlas.sec (Atlas.family d.g d.h₁ k s) (inv s) f
    s ^ 2 ≤ K ∨ ∃ t q ξ₁ ξ₂ η₁ η₂, regular t ∧
      Atlas.SamePoint (d.b.chart t q) (d.b.point t q) f.chart f.point ∧
      s ^ 2 * ((jet t q).eval ξ₁ ξ₂ η₁ η₂ + d.b.lin k t q) - C * s ^ 3 ≤ K

/-- A single pair of tensors, with a common bound for all small positive s. -/
def QuadraticEstimate (g h₁ h₂ : Atlas.Tensor) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, 0 < s → s < ρ →
    ∃ inv : Atlas.Tensor, Atlas.Positive (Atlas.family g h₁ h₂ s) inv ∧
      ∀ f : Atlas.Frame, c * s ^ 2 ≤ Atlas.sec (Atlas.family g h₁ h₂ s) inv f

theorem absorb_remainder {d : Data} {k : Atlas.Tensor} (e : Remainder d k)
    {m : ℝ} (hm : 0 < m)
    (hcoef : ∀ t q, regular t → m ≤ coefficient d k t q) :
    QuadraticEstimate d.g d.h₁ k := by
  have hden : 0 < 2 * (e.C + 1) := by linarith only [e.C_nonneg]
  let c := min 1 (m / 2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hm)
  refine ⟨c, min e.radius (m / (2 * (e.C + 1))), hc,
    lt_min e.radius_pos (div_pos hm hden), ?_⟩
  intro s hs hρ
  have hr := lt_of_lt_of_le hρ (min_le_left _ _)
  have hsmall := (lt_div_iff₀ hden).mp (lt_of_lt_of_le hρ (min_le_right _ _))
  have hfloor : ∀ f, c * s ^ 2 ≤ Atlas.sec (Atlas.family d.g d.h₁ k s) (e.inv s) f := by
    intro f
    rcases e.moving s hs hr f with h | ⟨t, q, ξ₁, ξ₂, η₁, η₂, ht, _hpoint, h⟩
    · have h1 : c ≤ 1 := min_le_left _ _
      exact le_trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1 (sq_nonneg s)) h
    · have hc' : c ≤ m / 2 := min_le_right _ _
      let v := (e.jet t q).eval ξ₁ ξ₂ η₁ η₂ + d.b.lin k t q
      have hmin : coefficient d k t q ≤ v := by
        unfold coefficient
        rw [e.identify t q ht]
        exact add_le_add ((e.jet t q).lower ξ₁ ξ₂ η₁ η₂) (le_refl _)
      have hh : c ≤ v - e.C * s := by
        linarith only [hc', hcoef t q ht, hmin, hsmall, hs]
      refine le_trans ?_ h
      calc
        c * s ^ 2 ≤ (v - e.C * s) * s ^ 2 :=
          mul_le_mul_of_nonneg_right hh (sq_nonneg s)
        _ = s ^ 2 * v - e.C * s ^ 3 := by ring
  refine ⟨e.inv s, ⟨e.metric s hs hr, ?_⟩, hfloor⟩
  intro f
  exact ⟨(e.metric s hs hr).gram_pos f, lt_of_lt_of_le (mul_pos hc (pow_pos hs 2)) (hfloor f)⟩

end Twisted
end

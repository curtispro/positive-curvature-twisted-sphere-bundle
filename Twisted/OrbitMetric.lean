import Twisted.Background
import Twisted.MetricOpen
import Twisted.HopfCoords

/-!
# Positivity of the interpolated background

On the regular cylinder both pulled-back orbit forms, augmented by the
radial square, are positive definite. The convex combination therefore
remains positive even where the mixing function is identically zero or
one. The overlap derivative transports this to every chart representative.
Only the two core sections require a separate positivity calculation.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Background
open Atlas

theorem fSquared_pos {x : ℝ} (hx : regular x) : 0 < fSquared x := by
  have hs := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hc : Real.cos (x/2) ^ 4 ≤ 1 := by
    have h := (sq_le_one_iff_abs_le_one (Real.cos (x/2))).mpr
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    rw [show 4 = (2:ℕ) * 2 by decide, pow_mul]
    exact pow_le_one₀ (sq_nonneg _) h
  unfold fSquared
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))

theorem fSquared_le_one (x : ℝ) : fSquared x ≤ 1 := by
  unfold fSquared
  exact sub_le_self _ (by positivity)

theorem flatten_interval {ψ : ℝ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (ε r x : ℝ) :
    0 < flatten ψ ε r x ∧ flatten ψ ε r x ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hψ _))⟩

theorem regular_reflected {x : ℝ} (hx : regular x) : regular (Real.pi - x) :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

theorem beta_coefficient_lower {ψ : ℝ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (ε r x : ℝ) :
    fSquared (Real.pi - x) ≤ 1 - defect x * flatten ψ ε r x := by
  have hd : 0 ≤ defect x := sub_nonneg.mpr (fSquared_le_one _)
  have h := mul_le_of_le_one_right hd (flatten_interval hψ ε r x).2
  unfold defect at h ⊢
  linarith

theorem beta_coefficient_pos {ψ : ℝ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (ε r : ℝ)
    {x : ℝ} (hx : regular x) : 0 < 1 - defect x * flatten ψ ε r x := by
  exact (fSquared_pos (regular_reflected hx)).trans_le (beta_coefficient_lower hψ ε r x)

/-- The coordinates of any nonzero vector in either coframe cannot all vanish. -/
def Components.separated (v : Components) : Prop :=
  (v.dt ≠ 0 ∨ v.α ≠ 0 ∨ v.βL ≠ 0 ∨ v.γL ≠ 0) ∧
  (v.dt ≠ 0 ∨ v.α ≠ 0 ∨ v.βR ≠ 0 ∨ v.γR ≠ 0)

theorem radial_orbit_pos {ψ : ℝ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (ε r : ℝ)
    {x a b c u : ℝ} (hx : regular x) (hv : u ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < u ^ 2 + orbit (flatten ψ ε r) x a b c := by
  have hb := beta_coefficient_pos hψ ε r hx
  have hc := fSquared_pos hx
  have hB := mul_nonneg hb.le (sq_nonneg b)
  have hC := mul_nonneg hc.le (sq_nonneg c)
  unfold orbit
  rcases hv with hu | ha | h | h
  · linarith only [sq_pos_of_ne_zero hu, sq_nonneg a, hB, hC]
  · linarith only [sq_nonneg u, sq_pos_of_ne_zero ha, hB, hC]
  · linarith only [sq_nonneg u, sq_nonneg a, mul_pos hb (sq_pos_of_ne_zero h), hC]
  · linarith only [sq_nonneg u, sq_nonneg a, hB, mul_pos hc (sq_pos_of_ne_zero h)]

theorem squared_pos {ψ mix : ℝ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (ε r : ℝ)
    {t : ℝ} (ht : regular t) (hm : 0 ≤ mix t ∧ mix t ≤ 1)
    {v : Components} (hv : v.separated) :
    0 < squared (flatten ψ ε r) mix t v := by
  have hl := radial_orbit_pos hψ ε r ht hv.1
  have hr := radial_orbit_pos hψ ε r (regular_reflected ht) hv.2
  unfold squared
  rcases hm.1.eq_or_lt with h0 | hpos
  · simpa only [← h0, sub_zero, one_mul, zero_mul, add_zero] using hl
  · linarith only [mul_nonneg (sub_nonneg.mpr hm.2) hl.le, mul_pos hpos hr]

/-- The component data do not assume invertibility or positivity of the tensor. -/
structure CoframeFormula (d : Data) where
  N : ℕ
  large : 2 ≤ N
  latitudeCut : ℝ → ℝ
  ψ : ℝ → ℝ
  ε : ℝ
  width : ℝ
  εpos : 0 < ε
  width_pos : 0 < width
  ψ_nonneg : ∀ y, 0 ≤ ψ y
  mix : ℝ → ℝ
  mixing : ∀ t, regular t → 0 ≤ mix t ∧ mix t ≤ 1
  component : ℝ → Label → Atlas.X → Components
  separates : ∀ t q v, regular t → v ≠ 0 → (component t q v).separated
  metricFormula : ∀ t q v, regular t →
    Atlas.eval d.g (d.b.chart t q) (d.b.point t q) v v =
      squared (flatten ψ ε width) mix t (component t q v)
  flatPair : ∀ t q (u v : ℝ), regular t →
    component t q (u • d.b.T t q + v • d.b.X t q) = ⟨u, v, 0, 0, 0, 0⟩

/-- Intrinsic regular coverage permits any choice of chart on the orbit. -/
def CoversRegular (b : Cylinder) : Prop :=
  ∀ c p, Atlas.w p ≠ 0 → ∃ t q, regular t ∧
    SamePoint c p (b.chart t q) (b.point t q)

def CorePositive (g : Tensor) : Prop :=
  ∀ c p, Atlas.w p = 0 → ∀ v, v ≠ 0 → 0 < eval g c p v v

/-- A change of chart relative to the Hopf parametrization is allowed. -/
def HopfPresentation (b : Cylinder) : Prop :=
  ∀ t q, regular t → SamePoint (b.chart t q) (b.point t q)
    (Hopf.chart q) (Hopf.point (Real.tan (t/2)) q)

theorem HopfPresentation.covers {b : Cylinder} (h : HopfPresentation b) : CoversRegular b := by
  intro c p hw
  have ht := Hopf.time_regular c hw
  exact ⟨Hopf.time c p, Hopf.label c p hw, ht,
    ((h _ _ ht).trans (Hopf.cover c hw)).symm⟩

theorem HopfPresentation.injective {b : Cylinder} (h : HopfPresentation b) :
    b.RegularInjective := by
  intro s t p q hs ht he
  have h' := ((h s p hs).symm.trans he).trans (h t q ht)
  have hw := Hopf.nonzero_of_samePoint hs h'
  obtain ⟨he₁,hp⟩ := Hopf.recover hs hw h'
  obtain ⟨he₂,hq⟩ := Hopf.recover ht hw (SamePoint.refl _ _)
  exact ⟨he₁.symm.trans he₂, hp.symm.trans hq⟩

namespace CoframeFormula
variable {d : Data}

theorem positive_regular (f : CoframeFormula d) {t : ℝ} (ht : regular t)
    (q : Label) (v : X) (hv : v ≠ 0) :
    0 < eval d.g (d.b.chart t q) (d.b.point t q) v v := by
  rw [f.metricFormula t q v ht]
  exact squared_pos f.ψ_nonneg f.ε f.width ht (f.mixing t ht) (f.separates t q v ht hv)

theorem positive (f : CoframeFormula d) (hg : Compatible d.g)
    (hcov : CoversRegular d.b) (hcore : CorePositive d.g) :
    ∀ c p v, v ≠ 0 → 0 < eval d.g c p v v := by
  intro c p v hv
  by_cases hw : Atlas.w p = 0
  · exact hcore c p hw v hv
  obtain ⟨t,q,ht,he⟩ := hcov c p hw
  obtain ⟨ho,hp⟩ := samePoint_iff_change.mp he
  rw [hg.on_overlap ho, hp]
  apply f.positive_regular ht
  exact fun hzero => hv ((chartChange_derivative_bijective ho).1
    (hzero.trans (map_zero _).symm))

/-- The inverse in the resulting model is the actual matrix inverse. -/
def model (f : CoframeFormula d) (hg : Variation d.g)
    (hcov : CoversRegular d.b) (hcore : CorePositive d.g) : Model d where
  inv := inverseField d.g
  initial := hg.toMetric (f.positive hg.transition hcov hcore)
  N := f.N
  large := f.large
  latitudeCut := f.latitudeCut
  ψ := f.ψ
  ε := f.ε
  width := f.width
  εpos := f.εpos
  width_pos := f.width_pos
  mix := f.mix
  component := f.component
  metricFormula := f.metricFormula
  flatPair := f.flatPair

def hopfModel (f : CoframeFormula d) (hg : Variation d.g)
    (h : HopfPresentation d.b) (hcore : CorePositive d.g) : Model d :=
  f.model hg h.covers hcore

end CoframeFormula


/-- At the two cores use the tangential coframe (dθ, sin θ dλ) away
from the poles, any orthonormal coframe of the unit sphere at the poles
where the cutoff vanishes, and the physical Cartesian normal coordinates. -/
def coreSquared (N : ℕ) (cut : ℝ → ℝ) (θ : ℝ) (u : X) : ℝ :=
  ((latitudeFactor N cut θ)^2 * u 0 ^ 2 + u 1 ^ 2) / 4 + u 2 ^ 2 + u 3 ^ 2

theorem coreSquared_polar (N : ℕ) (cut : ℝ → ℝ) (θ a b x y : ℝ) :
    coreSquared N cut θ ![a,Real.sin θ * b,x,y] =
      poleSquared N cut θ a b + x ^ 2 + y ^ 2 := by
  change ((latitudeFactor N cut θ)^2 * a^2 + (Real.sin θ * b)^2) / 4 + x^2 + y^2 = _
  rw [mul_pow, poleSquared]

theorem coreSquared_pos {N : ℕ} (hN : 2 ≤ N) {cut : ℝ → ℝ} {θ : ℝ}
    (hc : 0 ≤ cut θ) {u : X} (hu : u ≠ 0) : 0 < coreSquared N cut θ u := by
  have hN' : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < latitudeFactor N cut θ :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hc (by linarith))
  have hs := sq_pos_of_pos hl
  have h := mul_nonneg hs.le (sq_nonneg (u 0))
  have hn : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 ∨ u 3 ≠ 0 := by
    by_contra! hzero
    apply hu
    funext i
    fin_cases i
    · exact hzero.1
    · exact hzero.2.1
    · exact hzero.2.2.1
    · exact hzero.2.2.2
  unfold coreSquared
  rcases hn with h₀ | h₁ | h₂ | h₃
  · linarith only [mul_pos hs (sq_pos_of_ne_zero h₀), sq_nonneg (u 1),
      sq_nonneg (u 2), sq_nonneg (u 3)]
  · linarith only [h, sq_pos_of_ne_zero h₁, sq_nonneg (u 2), sq_nonneg (u 3)]
  · linarith only [h, sq_nonneg (u 1), sq_pos_of_ne_zero h₂, sq_nonneg (u 3)]
  · linarith only [h, sq_nonneg (u 1), sq_nonneg (u 2), sq_pos_of_ne_zero h₃]

/-- At the core the terms containing η or the normal radius disappear.
The only input is the resulting Cartesian component formula. -/
def CoframeFormula.CoreData {d : Data} (f : CoframeFormula d) : Prop :=
  ∀ c p, Atlas.w p = 0 → ∃ (θ : ℝ) (L : X ≃ₗ[ℝ] X), 0 ≤ f.latitudeCut θ ∧
    ∀ v, eval d.g c p v v = coreSquared f.N f.latitudeCut θ (L v)

theorem CoframeFormula.CoreData.positive {d : Data} {f : CoframeFormula d}
    (h : f.CoreData) : CorePositive d.g := by
  intro c p hw v hv
  obtain ⟨θ,L,hc,he⟩ := h c p hw
  rw [he]
  exact coreSquared_pos f.large hc fun hz => hv (L.injective (hz.trans (map_zero L).symm))

def CoframeFormula.fromCharts {d : Data} (f : CoframeFormula d)
    (hg : Variation d.g) (h : HopfPresentation d.b) (hc : f.CoreData) : Model d :=
  f.hopfModel hg h hc.positive

end Twisted.Background
end

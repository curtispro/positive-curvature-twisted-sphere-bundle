import Twisted.Assembly

/-!
# Quantitative control of moving planes in Sections 4 and 13

This reduction uses directional derivatives of the actual sectional-curvature
formula along segments.  The three classes of estimates are hypotheses on the
geometry.  In particular, establishing them for the proposed family is still
required.  All radii and constants in the estimates are independent of the
frame.  No sign assumption on the minimized coefficient is used here.
-/

set_option autoImplicit false
noncomputable section

namespace Twisted
namespace Motion

/-- On the unit interval, an upper bound on the absolute derivative
bounds the increment from the left endpoint. -/
theorem increment {F : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv F x| ≤ D)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |F x - F 0| ≤ D := by
  have h₁ : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F (deriv F y) (Set.Icc 0 1) y :=
    fun y hy => (hd y hy).hasDerivAt.hasDerivWithinAt
  have h₂ : ∀ y ∈ Set.Ico (0 : ℝ) 1, ‖deriv F y‖ ≤ D := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact hb y ⟨hy.1, hy.2.le⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' h₁ h₂ x hx
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right hD hx.2)

/-- The residual after subtracting the proposed Taylor polynomial has
zero derivatives through order two at zero.  Bound its third derivative
along the segment, before making any estimate of the residual itself. -/
structure ThirdOrder (F : ℝ → ℝ) (D : ℝ) : Prop where
  zero : F 0 = 0
  first : deriv F 0 = 0
  second : deriv (deriv F) 0 = 0
  d₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F x
  d₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv F) x
  d₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv F)) x
  bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv F)) x| ≤ D

theorem ThirdOrder.error {F : ℝ → ℝ} {D : ℝ} (h : ThirdOrder F D)
    (hD : 0 ≤ D) : |F 1| ≤ D := by
  have h₂ := increment hD h.d₂ h.bound
  simp only [h.second, sub_zero] at h₂
  have h₁ := increment hD h.d₁ h₂
  simp only [h.first, sub_zero] at h₁
  have h₀ := increment hD h.d₀ h₁ 1 ⟨zero_le_one, le_rfl⟩
  rwa [h.zero, sub_zero] at h₀

/-- Absorb the linear term using the squared derivative bound of (V).
The constant L in that bound can be chosen before the conformal correction. -/
theorem core_bound {K K₀ A B L C s : ℝ} (hL : 0 < L)
    (ha : A ^ 2 ≤ 4 * L * K₀) (hb : L + 2 ≤ B) (hc : C * s ≤ 1)
    (he : |K - K₀ - s * A - s ^ 2 * B| ≤ C * s ^ 3) : s ^ 2 ≤ K := by
  have h₀ : 0 ≤ K₀ + s * A + L * s ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * L by positivity)
    linarith only [ha, sq_nonneg (A + 2 * L * s)]
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg s)
  linarith only [h₀, h₁, h₂, (abs_le.mp he).1]

/-- Homogeneous Hessian block, before the first variation in s. -/
def quad (m : Radial.Block) (x y : ℝ) : ℝ :=
  m.R * x ^ 2 + 2 * m.c * x * y + m.A * y ^ 2

/-- The s-scaled linear term is included here. -/
def block (m : Radial.Block) (s x y : ℝ) : ℝ :=
  quad m x y + 2 * s * (m.u * x + m.v * y)

/-- A bound on determinant divided by trace gives a coercivity constant. -/
theorem coercive (m : Radial.Block) {μ : ℝ}
    (hp : μ * (m.R + m.A) ≤ m.det) (x y : ℝ) :
    μ * (x ^ 2 + y ^ 2) ≤ quad m x y := by
  have ha : 0 < m.A := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos m.Rpos.le (le_of_not_gt hn)
    linarith only [hz, sq_nonneg m.c, m.detPos]
  have hh := mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg x) (sq_nonneg y))
  refine le_of_mul_le_mul_left ?_ (add_pos m.Rpos ha)
  unfold Radial.Block.det at hh
  unfold quad
  linarith only [hh, sq_nonneg (m.R * x + m.c * y), sq_nonneg (m.c * x + m.A * y)]

/-- Complete the square for arbitrary s, without dividing the plane
coordinates by s. -/
theorem centered (m : Radial.Block) (s x y : ℝ) :
    block m s x y =
      quad m (x - s * m.argX) (y - s * m.argY) - s ^ 2 * m.loss := by
  have hx : m.R * m.argX + m.c * m.argY + m.u = 0 := by
    rw [mul_comm m.R m.argX]
    unfold Radial.Block.argX
    rw [div_mul_cancel₀ _ m.Rpos.ne']
    ring
  have ht : m.det * m.argY + m.R * m.v - m.c * m.u = 0 := by
    rw [mul_comm m.det m.argY]
    unfold Radial.Block.argY
    rw [div_mul_cancel₀ _ m.det_pos.ne']
    ring
  have hy : m.c * m.argX + m.A * m.argY + m.v = 0 := by
    apply mul_left_cancel₀ m.Rpos.ne'
    unfold Radial.Block.det at ht
    linear_combination m.c * hx + ht
  have hm := m.attained
  unfold Radial.Block.value at hm
  unfold block quad
  linear_combination (2 * s * (x - s * m.argX)) * hx +
    (2 * s * (y - s * m.argY)) * hy + (s ^ 2) * hm

/-- The order of the coordinates is (-η₁, ξ₂, -η₂, -ξ₁), as in Section 5. -/
structure Tilt where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def Tilt.sq (b : Tilt) : ℝ := b.x ^ 2 + b.y ^ 2 + b.u ^ 2 + b.v ^ 2

def center (j : TiltJet) : Tilt :=
  ⟨j.first.argX, j.first.argY, j.second.argX, j.second.argY⟩

def shift (j : TiltJet) (s : ℝ) (b : Tilt) : Tilt :=
  ⟨b.x - s * j.first.argX, b.y - s * j.first.argY,
   b.u - s * j.second.argX, b.v - s * j.second.argY⟩

def model (j : TiltJet) (s : ℝ) (b : Tilt) : ℝ :=
  j.constantTerm * s ^ 2 + block j.first s b.x b.y + block j.second s b.u b.v

theorem graph_coercive (j : TiltJet) {μ : ℝ}
    (h₁ : μ * (j.first.R + j.first.A) ≤ j.first.det)
    (h₂ : μ * (j.second.R + j.second.A) ≤ j.second.det) (s : ℝ) (b : Tilt) :
    s ^ 2 * j.minimum + μ * (shift j s b).sq ≤ model j s b := by
  unfold model
  rw [centered, centered]
  dsimp only [TiltJet.minimum, Radial.minimized, Tilt.sq, shift]
  linarith only [coercive j.first h₁ (b.x - s * j.first.argX) (b.y - s * j.first.argY),
    coercive j.second h₂ (b.u - s * j.second.argX) (b.v - s * j.second.argY)]

theorem shift_control (j : TiltJet) (s : ℝ) (b : Tilt) :
    b.sq ≤ 2 * (shift j s b).sq + 2 * s ^ 2 * (center j).sq := by
  dsimp only [Tilt.sq, shift, center]
  linarith only [sq_nonneg (b.x - 2 * s * j.first.argX),
    sq_nonneg (b.y - 2 * s * j.first.argY),
    sq_nonneg (b.u - 2 * s * j.second.argX),
    sq_nonneg (b.v - 2 * s * j.second.argY)]

/-- Split according to whether the graph size r is at most B s.
In the other region r² ≤ 4 |z|² and the positive quadratic term
absorbs the entire cubic error. -/
theorem graph_bound (j : TiltJet) (b : Tilt) {K L s r μ B C : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hr₂ : r ^ 2 = b.sq)
    (hμ : 0 < μ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h₁ : μ * (j.first.R + j.first.A) ≤ j.first.det)
    (h₂ : μ * (j.second.R + j.second.A) ≤ j.second.det)
    (hshift : 4 * (center j).sq ≤ B ^ 2)
    (hsmall : 32 * C * r ≤ μ)
    (he : |K - (model j s b + s ^ 2 * L)| ≤ C * (r + s) ^ 3) :
    s ^ 2 * (j.minimum + L) - C * (B + 1) ^ 3 * s ^ 3 ≤ K := by
  have hq := graph_coercive j h₁ h₂ s b
  have hz : 0 ≤ (shift j s b).sq := by unfold Tilt.sq; positivity
  have hl := (abs_le.mp he).1
  rcases le_total r (B * s) with h | h
  · have hd : r + s ≤ (B + 1) * s := by linarith only [h]
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hr hs.le) hd 3) hC
    rw [mul_pow] at hb
    linarith only [hq, hl, hb, mul_nonneg hμ.le hz]
  · have hsr : s ≤ r := by linarith only [h, mul_le_mul_of_nonneg_right hB hs.le]
    have hbs := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hB) hs.le) h 2
    rw [mul_pow] at hbs
    have hdist : r ^ 2 ≤ 4 * (shift j s b).sq := by
      linarith only [shift_control j s b, hr₂, hbs, mul_le_mul_of_nonneg_right hshift (sq_nonneg s)]
    have hcube : C * (r + s) ^ 3 ≤ μ * (shift j s b).sq := by
      calc
        C * (r+s) ^ 3 ≤ C * (2*r) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hr hs.le)
            (by linarith only [hsr]) 3) hC
        _ = (8 * C * r) * r ^ 2 := by ring
        _ ≤ (8 * C * r) * (4 * (shift j s b).sq) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 32 * C * r * (shift j s b).sq := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hz
    have hn : 0 ≤ C * (B + 1) ^ 3 * s ^ 3 := by
      have hp : 0 ≤ B := zero_le_one.trans hB
      positivity
    linarith only [hq, hl, hcube, hn]

/-- A line in a chart for the frame at the given point.  At τ = 1 this
is the exact test frame, regardless of the chosen graph basis. -/
def displace (u w : Atlas.X) (τ : ℝ) : Atlas.X := u + (τ - 1) • w

structure GraphPath (d : Data) (f : Atlas.Frame) where
  t : ℝ
  q : Label
  regularity : regular t
  point : Atlas.SamePoint (d.b.chart t q) (d.b.point t q) f.chart f.point
  du : Atlas.X
  dv : Atlas.X
  independent : ∀ τ : ℝ, ∃ i j : Atlas.I4,
    displace f.u du τ i * displace f.v dv τ j ≠ displace f.u du τ j * displace f.v dv τ i
  b : Tilt
  r : ℝ
  size : r ^ 2 = b.sq
  nonneg : 0 ≤ r

def GraphPath.frame {d : Data} {f : Atlas.Frame} (p : GraphPath d f) (τ : ℝ) :
    Atlas.Frame :=
  ⟨f.chart, f.point, displace f.u p.du τ, displace f.v p.dv τ, p.independent τ⟩

theorem GraphPath.endpoint {d : Data} {f : Atlas.Frame} (p : GraphPath d f) :
    p.frame 1 = f := by
  have h : ∀ g h : Atlas.Frame, g.chart = h.chart → g.point = h.point →
      g.u = h.u → g.v = h.v → g = h := by
    rintro ⟨c, x, u, v, hi⟩ ⟨c', x', u', v', hi'⟩
    change c = c' → x = x' → u = u' → v = v' → _
    rintro rfl rfl rfl rfl
    rfl
  exact h (p.frame 1) f rfl rfl (by simp [frame, displace]) (by simp [frame, displace])

/-- The off-graph estimate needs only a positive reference margin and a
first derivative bound. -/
def Far (K : ℝ → ℝ) (ρ δ C : ℝ) : Prop :=
  δ ≤ K 0 ∧ ∀ s : ℝ, 0 < s → s < ρ →
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun x => K (x * s)) τ ∧ |deriv (fun x => K (x * s)) τ| ≤ C * s

/-- The fixed-frame expansion near the cores uses the first variation
bound from Section 4 and the second variation gain of Section 13. -/
def Core (K : ℝ → ℝ) (ρ L C : ℝ) : Prop :=
  ∃ A B : ℝ, A ^ 2 ≤ 4 * L * K 0 ∧ L + 2 ≤ B ∧
    ∀ s : ℝ, 0 < s → s < ρ →
      ThirdOrder (fun τ => K (τ*s) - K 0 - (τ*s) * A - (τ*s) ^ 2 * B) (C * s ^ 3)

/-- The near-graph Taylor data. The paths start at the reference flat
and end at f, varying the metric and the plane simultaneously. -/
def OnGraph {d : Data} {f : Atlas.Frame} (p : GraphPath d f)
    (K : ℝ → Atlas.Frame → ℝ) (j : TiltJet) (correction ρ μ B C : ℝ) : Prop :=
  μ * (j.first.R + j.first.A) ≤ j.first.det ∧
  μ * (j.second.R + j.second.A) ≤ j.second.det ∧
  4 * (center j).sq ≤ B ^ 2 ∧ 32 * C * p.r ≤ μ ∧
  ∀ s : ℝ, 0 < s → s < ρ →
    ThirdOrder (fun τ => K (τ*s) (p.frame τ) -
      τ ^ 2 * (model j s p.b + s ^ 2 * correction)) (C * (p.r + s) ^ 3)

theorem Far.estimate {K : ℝ → ℝ} {ρ δ C s : ℝ} (h : Far K ρ δ C)
    (hC : 0 ≤ C) (hs : 0 < s) (hr : s < ρ) (hs₁ : s ≤ 1)
    (hd : s * (C + 1) ≤ δ) : s ^ 2 ≤ K s := by
  have ht := h.2 s hs hr
  have hb := increment (F := fun x => K (x * s)) (mul_nonneg hC hs.le)
    (fun x hx => (ht x hx).1) (fun x hx => (ht x hx).2) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_mul, zero_mul] at hb
  linarith only [h.1, (abs_le.mp hb).1, hd, mul_le_mul_of_nonneg_left hs₁ hs.le]

theorem Core.estimate {K : ℝ → ℝ} {ρ L C s : ℝ} (h : Core K ρ L C)
    (hL : 0 < L) (hC : 0 ≤ C) (hs : 0 < s) (hr : s < ρ)
    (hc : C * s ≤ 1) : s ^ 2 ≤ K s := by
  obtain ⟨A, B, ha, hb, hjet⟩ := h
  have he := (hjet s hs hr).error (by positivity)
  simp only [one_mul] at he
  exact core_bound hL ha hb hc he

theorem OnGraph.estimate {d : Data} {f : Atlas.Frame} {p : GraphPath d f}
    {K : ℝ → Atlas.Frame → ℝ} {j : TiltJet} {correction ρ μ B C s : ℝ}
    (h : OnGraph p K j correction ρ μ B C) (hμ : 0 < μ) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hs : 0 < s) (hr : s < ρ) :
    s ^ 2 * (j.minimum + correction) - C * (B + 1) ^ 3 * s ^ 3 ≤ K s f := by
  obtain ⟨h₁, h₂, hshift, hsmall, hjet⟩ := h
  have hnonneg := p.nonneg
  have he := (hjet s hs hr).error (by positivity)
  simp only [one_mul, one_pow, p.endpoint] at he
  exact graph_bound j p.b hs p.nonneg p.size hμ hB hC h₁ h₂ hshift hsmall he

end Motion

/-- Geometric derivative estimates for a fixed family, uniformly in the
tested frame. Membership in each class is chosen before s. -/
structure MovingJets (d : Data) (k : Atlas.Tensor) where
  ρ : ℝ
  δ : ℝ
  L : ℝ
  μ : ℝ
  B : ℝ
  C : ℝ
  radius_pos : 0 < ρ
  margin_pos : 0 < δ
  core_pos : 0 < L
  trace_pos : 0 < μ
  shift_bound : 1 ≤ B
  cubic_nonneg : 0 ≤ C
  inv : ℝ → Atlas.Tensor
  metric : ∀ s, 0 ≤ s → s < ρ → Atlas.IsMetric (Atlas.family d.g d.h₁ k s) (inv s)
  jet : ℝ → Label → TiltJet
  identify : ∀ t q, regular t → d.Q t q = (jet t q).minimum
  cover : ∀ f : Atlas.Frame,
    let K := fun s => Atlas.sec (Atlas.family d.g d.h₁ k s) (inv s)
    Motion.Far (fun s => K s f) ρ δ C ∨
    Motion.Core (fun s => K s f) ρ L C ∨
    ∃ p : Motion.GraphPath d f,
      Motion.OnGraph p K (jet p.t p.q) (d.b.lin k p.t p.q) ρ μ B C

/-- The uniform cubic estimate with the graph term evaluated at its
actual quadratic minimum. This is the exact type used by absorb_remainder. -/
def MovingJets.toRemainder {d : Data} {k : Atlas.Tensor}
    (e : MovingJets d k) : Remainder d k := by
  have hC : 0 ≤ e.C := e.cubic_nonneg
  have hB : 0 ≤ e.B := zero_le_one.trans e.shift_bound
  have hd : 0 < e.C + 1 := by positivity
  let r := min e.ρ (min 1 (min (e.δ / (e.C + 1)) (1 / (e.C + 1))))
  have hr : 0 < r :=
    lt_min e.radius_pos (lt_min zero_lt_one (lt_min (div_pos e.margin_pos hd) (div_pos zero_lt_one hd)))
  refine {
    radius := r
    radius_pos := hr
    C := e.C * (e.B + 1) ^ 3
    C_nonneg := by positivity
    inv := e.inv
    metric := fun s hs hs' => e.metric s hs.le (lt_of_lt_of_le hs' (min_le_left _ _))
    jet := e.jet
    identify := e.identify
    moving := ?_ }
  intro s hs hs' f
  have hr₀ : s < e.ρ := lt_of_lt_of_le hs' (min_le_left _ _)
  have hr₁ := lt_of_lt_of_le hs' (min_le_right _ _)
  have hr₂ := lt_of_lt_of_le hr₁ (min_le_right _ _)
  have h₁ : s ≤ 1 := (lt_of_lt_of_le hr₁ (min_le_left _ _)).le
  have hδ : s * (e.C + 1) ≤ e.δ :=
    ((lt_div_iff₀ hd).mp (lt_of_lt_of_le hr₂ (min_le_left _ _))).le
  have hc : s * (e.C + 1) ≤ 1 :=
    ((lt_div_iff₀ hd).mp (lt_of_lt_of_le hr₂ (min_le_right _ _))).le
  rcases e.cover f with hfar | hcore | ⟨p, hnear⟩
  · exact Or.inl (hfar.estimate hC hs hr₀ h₁ hδ)
  · exact Or.inl (hcore.estimate e.core_pos hC hs hr₀ (by linarith only [hc, hs]))
  · have h := hnear.estimate e.trace_pos e.shift_bound hC hs hr₀
    let j := e.jet p.t p.q
    obtain ⟨ξ₁, ξ₂, η₁, η₂, heq⟩ := (Radial.tilt_minimum 0 0 j.first j.second).2
    have hmin : j.eval ξ₁ ξ₂ η₁ η₂ = j.minimum := by
      unfold TiltJet.eval TiltJet.minimum
      rw [heq]
    refine Or.inr ⟨p.t, p.q, ξ₁, ξ₂, η₁, η₂, p.regularity, p.point, ?_⟩
    change s ^ 2 * (j.eval ξ₁ ξ₂ η₁ η₂ + d.b.lin k p.t p.q) -
      e.C * (e.B + 1) ^ 3 * s ^ 3 ≤ _
    rw [hmin]
    exact h

theorem remainder_of_movingJets {d : Data} {k : Atlas.Tensor}
    (h : Nonempty (MovingJets d k)) : Nonempty (Remainder d k) := by
  obtain ⟨e⟩ := h
  exact ⟨e.toRemainder⟩

end Twisted
end

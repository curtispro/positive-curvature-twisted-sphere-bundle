import Twisted.ScaledTaylor

/-!
# Uniform Taylor estimates for a cover by compact families of lines

The parameter spaces of fixed frames and normalized graph directions may
be different. The frame indices need no topology. Only the compact parameter
sets carry the joint continuity requirements. A representative may even
change from one point on a line to another if it agrees on a neighborhood.
-/

set_option autoImplicit false
noncomputable section
namespace Twisted.Motion
open Filter Topology

/-- Joint continuity is required only on the indicated compact product.
The real line derivatives at both endpoints are two-sided derivatives. -/
structure CompactLines (P : Type*) [TopologicalSpace P] (R : ℝ) where
  domain : Set P
  compact : IsCompact domain
  line : P → ℝ → ℝ
  smooth : ∀ p ∈ domain, ∀ x ∈ Set.Icc 0 R, ContDiffAt ℝ 3 (line p) x
  first : ContinuousOn (fun z : P × ℝ => deriv (line z.1) z.2)
    (domain ×ˢ Set.Icc 0 R)
  third : ContinuousOn (fun z : P × ℝ => deriv (deriv (deriv (line z.1))) z.2)
    (domain ×ˢ Set.Icc 0 R)

variable {P Y I : Type*} [TopologicalSpace P] [TopologicalSpace Y] {R : ℝ}

namespace CompactLines

def Represents (A : CompactLines P R) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 R, ∃ p ∈ A.domain, u =ᶠ[𝓝 x] A.line p

theorem represents_of_eq {A : CompactLines P R} {u : ℝ → ℝ} {p : P}
    (hp : p ∈ A.domain) (he : u = A.line p) : A.Represents u :=
  fun _ _ => ⟨p, hp, Filter.Eventually.of_forall (congrFun he)⟩

/-- This accommodates an arbitrary indexing type with no compactness
or measurability imposed on its map into the parameter space. -/
def Bounds (A : CompactLines P R) (C : ℝ) : Prop :=
  ∀ {u : ℝ → ℝ}, A.Represents u → ∀ x ∈ Set.Icc 0 R,
    ContDiffAt ℝ 3 u x ∧ |deriv u x| ≤ C ∧ |deriv (deriv (deriv u)) x| ≤ C

theorem Bounds.mono {A : CompactLines P R} {C D : ℝ} (h : A.Bounds C) (hle : C ≤ D) :
    A.Bounds D := by
  intro u hu x hx
  obtain ⟨hs,h₁,h₃⟩ := h hu x hx
  exact ⟨hs,h₁.trans hle,h₃.trans hle⟩

theorem uniform (A : CompactLines P R) : ∃ C : ℝ, 0 < C ∧ A.Bounds C := by
  have hK := A.compact.prod (isCompact_Icc (a:=(0:ℝ)) (b:=R))
  obtain ⟨b,hb⟩ := hK.bddAbove_image A.first.abs
  obtain ⟨c,hc⟩ := hK.bddAbove_image A.third.abs
  refine ⟨max 1 (max b c), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu x hx
  obtain ⟨p,hp,he⟩ := hu x hx
  refine ⟨(A.smooth p hp x hx).congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he.deriv_eq]
    exact le_trans (hb ⟨(p,x),⟨hp,hx⟩,rfl⟩)
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [he.deriv.deriv.deriv_eq]
    exact le_trans (hc ⟨(p,x),⟨hp,hx⟩,rfl⟩)
      ((le_max_right _ _).trans (le_max_right _ _))

theorem uniform_pair (A : CompactLines P R) (G : CompactLines Y R) :
    ∃ C : ℝ, 0 < C ∧ A.Bounds C ∧ G.Bounds C := by
  obtain ⟨b,hb,ha⟩ := A.uniform
  obtain ⟨c,_,hg⟩ := G.uniform
  exact ⟨max b c, hb.trans_le (le_max_left _ _), ha.mono (le_max_left _ _),
    hg.mono (le_max_right _ _)⟩

theorem Bounds.far {A : CompactLines P R} {C δ ρ : ℝ} {u : ℝ → ℝ}
    (h : A.Bounds C) (hu : A.Represents u) (hr : ρ ≤ R) (h₀ : δ ≤ u 0) :
    Far u ρ δ C := by
  have sub : Set.Ico 0 ρ ⊆ Set.Icc 0 R := fun _ hx => ⟨hx.1,hx.2.le.trans hr⟩
  exact far_of_line h₀
    (fun x hx => (h hu x (sub hx)).1.differentiableAt (by norm_num))
    (fun x hx => (h hu x (sub hx)).2.1)

theorem Bounds.core {A : CompactLines P R} {C L ρ : ℝ} {u : ℝ → ℝ}
    (h : A.Bounds C) (hu : A.Represents u) (hr : ρ ≤ R)
    (h₁ : (deriv u 0)^2 ≤ 4*L*u 0) (h₂ : L+2 ≤ deriv (deriv u) 0 / 2) :
    Core u ρ L C := by
  have sub : Set.Ico 0 ρ ⊆ Set.Icc 0 R := fun _ hx => ⟨hx.1,hx.2.le.trans hr⟩
  exact core_of_line h₁ h₂ (fun x hx => (h hu x (sub hx)).1)
    (fun x hx => (h hu x (sub hx)).2.2)

end CompactLines

/-- Both the graph radius and the metric parameter may use this bound.
The normalized line stays in the original closed segment because r+s ≤ R. -/
theorem chooseTaylorRadius {C : ℝ} (hR : 0 < R) (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R/2 ∧ 64*C*ρ ≤ 1 := by
  let ρ := min (R/2) (1/(64*C))
  have hd : 0 < 64*C := by positivity
  refine ⟨ρ, lt_min (half_pos hR) (one_div_pos.mpr hd), min_le_left _ _, ?_⟩
  rw [mul_comm (64*C)]
  exact (le_div_iff₀ hd).mp (min_le_right _ _)

/-- Coefficients at a graph origin, before bounding the remainder. -/
structure GraphCoefficients {d : Data} {f : Atlas.Frame} (p : GraphPath d f)
    (K : ℝ → Atlas.Frame → ℝ) (a g correction ρ B : ℝ) : Prop where
  minimum : ∀ x : ℝ, d.Q p.t p.q ≤ p.r^2*x^2 + 2*g*x + a
  shift : 4 * (a - d.Q p.t p.q) ≤ B^2
  zero : K 0 (p.frame 0) = 0
  first : ∀ s : ℝ, 0 < s → s < ρ → deriv (graphLine p K s) 0 = 0
  second : ∀ s : ℝ, 0 < s → s < ρ →
    deriv (deriv (graphLine p K s)) 0 * (p.r+s)^2 =
      2*(p.r^2 + 2*s*g + a*s^2 + s^2*correction)

theorem CompactLines.Bounds.graph {G : CompactLines Y R} {d : Data} {f : Atlas.Frame}
    {p : GraphPath d f} {K : ℝ → Atlas.Frame → ℝ} {a g correction ρ B C : ℝ}
    (h : G.Bounds C)
    (hu : ∀ s : ℝ, 0 < s → s < ρ → G.Represents (graphLine p K s))
    (hC : 0 ≤ C) (hρ : ρ ≤ R/2) (hsmall : 64*C*ρ ≤ 1) (hr : p.r ≤ ρ)
    (hj : GraphCoefficients p K a g correction ρ B) :
    ScalarGraph p K a g correction ρ B C := by
  have hrr := (mul_le_mul_of_nonneg_left hr (show 0 ≤ 64*C by positivity)).trans hsmall
  have sub (s : ℝ) (hs : s < ρ) : Set.Icc 0 (p.r+s) ⊆ Set.Icc 0 R :=
    fun _ hx => ⟨hx.1,hx.2.trans (by linarith only [hs,hr,hρ])⟩
  exact scalarGraph_of_line hj.minimum hj.shift hrr hj.zero hj.first hj.second
    (fun s hs hs' x hx => (h (hu s hs hs') x (sub s hs' hx)).1)
    (fun s hs hs' x hx => (h (hu s hs hs') x (sub s hs' hx)).2.2)

/-- A uniform shift bound follows from any continuous majorant for a−Q
on a compact parameter set. -/
theorem compactShiftBound {D : Set P} {loss : P → ℝ} (hD : IsCompact D)
    (hc : ContinuousOn loss D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ D, 4 * loss p ≤ B^2 := by
  obtain ⟨b,hb⟩ := hD.bddAbove_image hc
  refine ⟨max 1 (Real.sqrt (4*b)),le_max_left _ _,?_⟩
  intro p hp
  have hl : loss p ≤ b := hb ⟨p,hp,rfl⟩
  by_cases hs : 0 ≤ 4*b
  · have he : (Real.sqrt (4*b))^2 ≤ (max 1 (Real.sqrt (4*b)))^2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    rw [Real.sq_sqrt hs] at he
    linarith only [he,hl]
  · exact le_trans (by linarith only [hs,hl]) (sq_nonneg _)

/-- If the two near-flat alternatives hold in a neighborhood of every
nonpositive parameter, compactness gives a positive margin for all
remaining indices. The tag map can choose one of several charts. -/
theorem compactMargin {D : Set P} {value : P → ℝ} (hD : IsCompact D)
    (hc : ContinuousOn value D) (tag : I → P) (ht : ∀ i, tag i ∈ D)
    (good : I → Prop)
    (hnear : ∀ p ∈ D, value p ≤ 0 →
      ∀ᶠ y in 𝓝 p, ∀ i, tag i = y → good i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ value (tag i) ∨ good i := by
  let U := {p : P | ∀ᶠ y in 𝓝 p, ∀ i, tag i = y → good i}
  have ho : IsOpen U := isOpen_setOf_eventually_nhds
  have hk := hD.inter_right ho.isClosed_compl
  have pos (p : P) (hp : p ∈ D ∩ Uᶜ) : 0 < value p :=
    lt_of_not_ge fun h => hp.2 (hnear p hp.1 h)
  have inside (i : I) (hi : tag i ∈ U) : good i := by
    change ∀ᶠ y in 𝓝 (tag i), ∀ j, tag j = y → good j at hi
    exact hi.self_of_nhds i rfl
  by_cases hn : (D ∩ Uᶜ).Nonempty
  · obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn hn (hc.mono Set.inter_subset_left)
    refine ⟨value p,pos p hp,?_⟩
    intro i
    by_cases hi : tag i ∈ U
    · exact Or.inr (inside i hi)
    · exact Or.inl (hm (show tag i ∈ D ∩ Uᶜ from ⟨ht i,hi⟩))
  · refine ⟨1,zero_lt_one,fun i => Or.inr (inside i ?_)⟩
    exact by_contra fun hi => hn ⟨tag i,ht i,hi⟩

/-- The alternatives that require pointwise derivatives at a near-flat
frame. The graph hypothesis uses the normalized line and its coefficients
at the origin, with no Taylor remainder hypothesis. -/
def NearJets (G : CompactLines Y R) (d : Data) (f : Atlas.Frame)
    (K : ℝ → Atlas.Frame → ℝ) (a correction : FieldOnCylinder) (ρ L B : ℝ) : Prop :=
  let u := fun s => K s f
  ((deriv u 0)^2 ≤ 4*L*u 0 ∧ L+2 ≤ deriv (deriv u) 0 / 2) ∨
    ∃ (p : GraphPath d f) (g : ℝ), p.r ≤ ρ ∧
      GraphCoefficients p K (a p.t p.q) g (correction p.t p.q) ρ B ∧
      ∀ s : ℝ, 0 < s → s < ρ → G.Represents (graphLine p K s)

/-- Uniform estimates indexed by an arbitrary collection of frames.
The near-flat neighborhood may shrink before the far margin is chosen.
Both derivative bounds are obtained before that shrinking. -/
theorem compactTaylorCover (A : CompactLines P R) (G : CompactLines Y R)
    (hR : 0 < R) (d : Data) (frame : I → Atlas.Frame)
    (K : ℝ → Atlas.Frame → ℝ) (a correction : FieldOnCylinder) (L B : ℝ)
    (fixed : ∀ i, A.Represents (fun s => K s (frame i)))
    (localCover : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R/2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ K 0 (frame i) ∨
        NearJets G d (frame i) K a correction ρ L B) :
    ∃ ρ δ C : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < C ∧ ρ ≤ R/2 ∧ 64*C*ρ ≤ 1 ∧
      ∀ i, Far (fun s => K s (frame i)) ρ δ C ∨ Core (fun s => K s (frame i)) ρ L C ∨
      ∃ (p : GraphPath d (frame i)) (g : ℝ),
        ScalarGraph p K (a p.t p.q) g (correction p.t p.q) ρ B C := by
  obtain ⟨C,hC,ha,hg⟩ := A.uniform_pair G
  obtain ⟨ρ,hρ,hr,hs⟩ := chooseTaylorRadius hR hC
  obtain ⟨δ,hδ,hcov⟩ := localCover ρ hρ hr
  have hr' : ρ ≤ R := by linarith only [hr,hR]
  refine ⟨ρ,δ,C,hρ,hδ,hC,hr,hs,?_⟩
  intro i
  rcases hcov i with h | ⟨h₁,h₂⟩ | ⟨p,g,hp,hj,hu⟩
  · exact Or.inl (ha.far (fixed i) hr' h)
  · exact Or.inr (Or.inl (ha.core (fixed i) hr' h₁ h₂))
  · exact Or.inr (Or.inr ⟨p,g,hg.graph hu hC.le hr hs hp hj⟩)

/-- Sectional curvature in the atlas, with the inverse computed from
the proposed quadratic metric family. -/
def familySectional (d : Data) (k : Atlas.Tensor) (s : ℝ) : Atlas.Frame → ℝ :=
  Atlas.sec (Atlas.family d.g d.h₁ k s) (Atlas.inverseField (Atlas.family d.g d.h₁ k s))

/-- A surjective frame indexing and the two compact parameter families
supply the derivative data. Only the near-flat jets and the far margin
are left to check after the parameter families have been specified. -/
theorem derivativeData_of_compactCover {d : Data} {k : Atlas.Tensor}
    (A : CompactLines P R) (G : CompactLines Y R) (hR : 0 < R)
    (frame : I → Atlas.Frame) (hsurj : Function.Surjective frame)
    (a : FieldOnCylinder) (ha : ∀ t q, regular t → d.Q t q ≤ a t q)
    {L B : ℝ} (hL : 0 < L) (hB : 1 ≤ B)
    (first : Atlas.Variation d.h₁) (second : Atlas.Variation k)
    (fixed : ∀ i, A.Represents (fun s => familySectional d k s (frame i)))
    (localCover : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R/2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ familySectional d k 0 (frame i) ∨
        NearJets G d (frame i) (familySectional d k) a (d.b.lin k) ρ L B) :
    Nonempty (DerivativeData d k) := by
  obtain ⟨ρ,δ,C,hρ,hδ,hC,_,_,hcov⟩ := compactTaylorCover A G hR d frame
    (familySectional d k) a (d.b.lin k) L B fixed localCover
  refine ⟨ofScalarCover a ha hρ hδ hL hB hC.le first second ?_⟩
  intro f
  obtain ⟨i,rfl⟩ := hsurj f
  exact hcov i

/-- A stronger bridge when the fixed frame parameters record the initial
curvature continuously. Local jet data near every nonpositive parameter
suffice to produce the far margin after the radius has been chosen. -/
theorem derivativeData_of_localJets {d : Data} {k : Atlas.Tensor}
    (A : CompactLines P R) (G : CompactLines Y R) (hR : 0 < R)
    (frame : I → Atlas.Frame) (hsurj : Function.Surjective frame)
    (a : FieldOnCylinder) (ha : ∀ t q, regular t → d.Q t q ≤ a t q)
    {L B : ℝ} (hL : 0 < L) (hB : 1 ≤ B)
    (first : Atlas.Variation d.h₁) (second : Atlas.Variation k)
    (tag : I → P) (ht : ∀ i, tag i ∈ A.domain)
    (he : ∀ i, ∀ x ∈ Set.Icc 0 R,
      (fun s => familySectional d k s (frame i)) =ᶠ[𝓝 x] A.line (tag i))
    (hc : ContinuousOn (fun p => A.line p 0) A.domain)
    (hnear : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R/2 → ∀ p ∈ A.domain, A.line p 0 ≤ 0 →
      ∀ᶠ y in 𝓝 p, ∀ i, tag i = y →
        NearJets G d (frame i) (familySectional d k) a (d.b.lin k) ρ L B) :
    Nonempty (DerivativeData d k) := by
  refine derivativeData_of_compactCover A G hR frame hsurj a ha hL hB first second
    (fun i x hx => ⟨tag i,ht i,he i x hx⟩) ?_
  intro ρ hρ hr
  obtain ⟨δ,hδ,hcov⟩ := compactMargin A.compact hc tag ht
    (fun i => NearJets G d (frame i) (familySectional d k) a (d.b.lin k) ρ L B)
    (hnear ρ hρ hr)
  refine ⟨δ,hδ,?_⟩
  intro i
  have hz : familySectional d k 0 (frame i) = A.line (tag i) 0 :=
    (he i 0 ⟨le_rfl,hR.le⟩).eq_of_nhds
  rw [hz]
  exact hcov i

namespace CompactLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timeDeriv (F : E × ℝ → ℝ) (z : E × ℝ) :=
  deriv (fun x => F (z.1,x)) z.2

private theorem timeDeriv_smooth {m n : ℕ} {F : E × ℝ → ℝ} {z : E × ℝ}
    (hf : ContDiffAt ℝ n F z) (hmn : m+1 ≤ n) :
    ContDiffAt ℝ m (timeDeriv F) z := by
  have hh : ContDiffAt ℝ m (fun t => fderiv ℝ F t (0,1)) z :=
    (hf.fderiv_right (by exact_mod_cast hmn)).clm_apply contDiffAt_const
  apply hh.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with t ht
  have hn : 1 ≤ n := by omega
  have hd := (ht.differentiableAt (by exact_mod_cast hn)).hasFDerivAt
  exact (hd.comp_hasDerivAt t.2
    ((hasDerivAt_const t.2 t.1).prodMk (hasDerivAt_id' t.2))).deriv

/-- Joint C³ regularity at each point of the compact product suffices.
The chain rule identifies time derivatives with Fréchet derivatives on
the constant vector (0,1), yielding the two continuity fields. -/
def ofJoint {D : Set E} (hD : IsCompact D) (F : E × ℝ → ℝ)
    (hf : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 F z) : CompactLines E R where
  domain := D
  compact := hD
  line := fun p x => F (p,x)
  smooth := by
    intro p hp x hx
    have hp' : ContDiffAt ℝ 3 (fun t : ℝ => (p,t)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hf (p,x) ⟨hp,hx⟩).comp x hp'
  first := by
    intro z hz
    exact (timeDeriv_smooth (m:=2) (n:=3) (hf z hz) le_rfl).continuousAt.continuousWithinAt
  third := by
    intro z hz
    have h₁ := timeDeriv_smooth (m:=2) (n:=3) (hf z hz) le_rfl
    have h₂ := timeDeriv_smooth (m:=1) h₁ le_rfl
    exact (timeDeriv_smooth (m:=0) h₂ le_rfl).continuousAt.continuousWithinAt

end CompactLines

/-- Convert the actual graph derivatives at the origin to the normalized
coefficients. This requires no estimates on derivatives of a chart change. -/
private theorem scaledLineDerivatives {F : ℝ → ℝ} (h : ContDiffAt ℝ 3 F 0) (w : ℝ) :
    deriv (fun t => F (t*w)) 0 = deriv F 0 * w ∧
      deriv (deriv (fun t => F (t*w))) 0 = deriv (deriv F) 0 * w^2 := by
  have hh : ContDiffAt ℝ 3 F (0*w) := by simpa using h
  have he : deriv (fun t => F (t*w)) =ᶠ[𝓝 0] fun t => deriv F (t*w)*w := by
    have nearby : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 3 F (t*w) :=
      (show ContinuousAt (fun t : ℝ => t*w) 0 by fun_prop).tendsto.eventually
        (hh.eventually (by simp))
    filter_upwards [nearby] with t ht
    have hd := (ht.differentiableAt (by norm_num)).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const w)
    simpa only [one_mul] using hd.deriv
  refine ⟨by simpa using he.eq_of_nhds, ?_⟩
  rw [he.deriv_eq]
  have hd : ContDiffAt ℝ 2 (deriv F) (0*w) :=
    (hh.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  have hh' := ((hd.differentiableAt (by norm_num)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).mul_const w)).mul_const w
  simpa only [zero_mul, one_mul, sq, mul_assoc] using hh'.deriv

theorem GraphCoefficients.of_unscaled {d : Data} {f : Atlas.Frame} {p : GraphPath d f}
    {G : CompactLines Y R} {K : ℝ → Atlas.Frame → ℝ} {a g correction ρ B : ℝ}
    (hR : 0 < R) (hu : ∀ s : ℝ, 0 < s → s < ρ → G.Represents (graphLine p K s))
    (hmin : ∀ x : ℝ, d.Q p.t p.q ≤ p.r^2*x^2 + 2*g*x + a)
    (hB : 4 * (a - d.Q p.t p.q) ≤ B^2)
    (h₀ : K 0 (p.frame 0) = 0)
    (h₁ : ∀ s : ℝ, 0 < s → s < ρ → deriv (fun t => K (t*s) (p.frame t)) 0 = 0)
    (h₂ : ∀ s : ℝ, 0 < s → s < ρ →
      deriv (deriv (fun t => K (t*s) (p.frame t))) 0 =
        2*(p.r^2 + 2*s*g + a*s^2 + s^2*correction)) :
    GraphCoefficients p K a g correction ρ B := by
  have hd (s : ℝ) (hs : 0 < s) (hs' : s < ρ) :
      deriv (fun t => K (t*s) (p.frame t)) 0 = deriv (graphLine p K s) 0 * (p.r+s) ∧
      deriv (deriv (fun t => K (t*s) (p.frame t))) 0 =
        deriv (deriv (graphLine p K s)) 0 * (p.r+s)^2 := by
    obtain ⟨y,hy,he⟩ := hu s hs hs' 0 ⟨le_rfl,hR.le⟩
    have hf := (G.smooth y hy 0 ⟨le_rfl,hR.le⟩).congr_of_eventuallyEq he
    have hw : 0 < p.r+s := add_pos_of_nonneg_of_pos p.nonneg hs
    simpa only [graphLine, mul_div_cancel_right₀ _ hw.ne'] using
      scaledLineDerivatives hf (p.r+s)
  refine ⟨hmin,hB,h₀,?_,?_⟩
  · intro s hs hs'
    have he := (hd s hs hs').1.symm.trans (h₁ s hs hs')
    exact (mul_eq_zero.mp he).resolve_right (add_pos_of_nonneg_of_pos p.nonneg hs).ne'
  · intro s hs hs'
    exact (hd s hs hs').2.symm.trans (h₂ s hs hs')

end Twisted.Motion
end

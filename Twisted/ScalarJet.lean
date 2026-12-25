import Twisted.DerivativeData

/-!
# Scalar reduction for the general Hessian in Sections 4 and 13

The deformed metric need not preserve the two invariant blocks of the
round calculation. For each graph line only three coefficients matter.
A lower bound for the plane polynomial along every multiple of that line
allows us to encode these coefficients with two identity blocks. No
choice of eigenvectors or continuity of eigenvectors is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Twisted.Motion

def unitBlock (u : ℝ) : Radial.Block :=
  ⟨1, 0, 1, u, 0, by norm_num, by norm_num⟩

def scalarJet (a Q : ℝ) : TiltJet :=
  ⟨a, unitBlock (Real.sqrt (a-Q)), unitBlock 0⟩

theorem scalarJet_minimum {a Q : ℝ} (h : Q ≤ a) :
    (scalarJet a Q).minimum = Q := by
  simp [TiltJet.minimum, scalarJet, unitBlock, Radial.minimized, Radial.Block.loss,
    Radial.Block.det, Real.sq_sqrt (sub_nonneg.mpr h)]

theorem scalarJet_center {a Q : ℝ} (h : Q ≤ a) :
    (center (scalarJet a Q)).sq = a-Q := by
  simp [center, Tilt.sq, scalarJet, unitBlock, Radial.Block.argX, Radial.Block.argY,
    Radial.Block.det, Real.sq_sqrt (sub_nonneg.mpr h)]

theorem scalarTilt {a Q H g : ℝ} (hH : 0 ≤ H)
    (h : ∀ x : ℝ, Q ≤ H*x^2 + 2*g*x + a) :
    ∃ b : Tilt, b.sq = H ∧
      ∀ s : ℝ, model (scalarJet a Q) s b = H + 2*s*g + a*s^2 := by
  have hl : 0 ≤ a-Q := by linarith [h 0]
  have hd := discrim_le_zero (a:=H) (b:=2*g) (c:=a-Q)
    (fun x => by nlinarith only [h x])
  unfold discrim at hd
  have hc : g^2 ≤ H*(a-Q) := by linarith only [hd]
  let c := Real.sqrt (a-Q)
  have hcs : c^2 = a-Q := Real.sq_sqrt hl
  have hx : ∃ x : ℝ, c*x = g ∧ x^2 ≤ H := by
    by_cases hz : c = 0
    · rw [hz] at hcs
      rw [← hcs] at hc
      exact ⟨0, by nlinarith only [hc], by simpa⟩
    · refine ⟨g/c, mul_div_cancel₀ _ hz, ?_⟩
      rw [div_pow]
      apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).mpr
      rwa [hcs]
  obtain ⟨x,hx,hx'⟩ := hx
  let y := Real.sqrt (H-x^2)
  have hy : y^2 = H-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx')
  refine ⟨⟨x,y,0,0⟩, ?_, ?_⟩
  · dsimp [Tilt.sq]
    linarith only [hy]
  · intro s
    dsimp only [model, block, quad, scalarJet, unitBlock]
    rw [← hx, hy]
    unfold c
    ring

/-- The scalar plane coefficient is the squared path radius. With a
uniformly positive plane Hessian on a compact interior band, this
radius is equivalent to the norm of the graph vector. -/
def ScalarGraph {d : Data} {f : Atlas.Frame} (p : GraphPath d f)
    (K : ℝ → Atlas.Frame → ℝ) (a g correction ρ B C : ℝ) : Prop :=
  (∀ x : ℝ, d.Q p.t p.q ≤ p.r^2*x^2 + 2*g*x + a) ∧
  4 * (a - d.Q p.t p.q) ≤ B^2 ∧ 64 * C * p.r ≤ 1 ∧
  ∀ s : ℝ, 0 < s → s < ρ →
    ThirdOrder (fun τ => K (τ*s) (p.frame τ) -
      τ^2 * (p.r^2 + 2*s*g + a*s^2 + s^2*correction)) (C * (p.r + s)^3)

theorem ScalarGraph.onGraph {d : Data} {f : Atlas.Frame} {p : GraphPath d f}
    {K : ℝ → Atlas.Frame → ℝ} {a g correction ρ B C : ℝ}
    (h : ScalarGraph p K a g correction ρ B C) :
    ∃ p' : GraphPath d f, p'.t = p.t ∧ p'.q = p.q ∧
      OnGraph p' K (scalarJet a (d.Q p.t p.q)) correction ρ (1/2) B C := by
  obtain ⟨hmin,hB,hr,hTaylor⟩ := h
  obtain ⟨b,hb,hmodel⟩ := scalarTilt (sq_nonneg p.r) hmin
  refine ⟨{ p with b := b, size := hb.symm }, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [scalarJet, unitBlock, Radial.Block.det]
  · norm_num [scalarJet, unitBlock, Radial.Block.det]
  · rw [scalarJet_center (by linarith [hmin 0])]
    exact hB
  · change 32 * C * p.r ≤ 1/2
    linarith only [hr]
  · intro s hs hsρ
    change ThirdOrder (fun τ => K (τ*s) (p.frame τ) -
      τ^2 * (model (scalarJet a (d.Q p.t p.q)) s b + s^2*correction)) (C * (p.r+s)^3)
    simp only [hmodel]
    exact hTaylor s hs hsρ

/-- An alternative route to the full derivative data using scalar
directional coefficients, with no block decomposition of the Hessian. -/
def ofScalarCover {d : Data} {k : Atlas.Tensor} (a : FieldOnCylinder)
    (ha : ∀ t q, regular t → d.Q t q ≤ a t q)
    {ρ δ L B C : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 0 < L)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (first : Atlas.Variation d.h₁) (second : Atlas.Variation k)
    (cover : ∀ f : Atlas.Frame,
      let K := fun s => Atlas.sec (Atlas.family d.g d.h₁ k s)
        (Atlas.inverseField (Atlas.family d.g d.h₁ k s))
      Far (fun s => K s f) ρ δ C ∨ Core (fun s => K s f) ρ L C ∨
      ∃ (p : GraphPath d f) (g : ℝ),
        ScalarGraph p K (a p.t p.q) g (d.b.lin k p.t p.q) ρ B C) :
    DerivativeData d k where
  ρ := ρ
  δ := δ
  L := L
  μ := 1/2
  B := B
  C := C
  radius_pos := hρ
  margin_pos := hδ
  core_pos := hL
  trace_pos := by norm_num
  shift_bound := hB
  cubic_nonneg := hC
  first := first
  second := second
  jet := fun t q => scalarJet (a t q) (d.Q t q)
  identify := fun t q ht => (scalarJet_minimum (ha t q ht)).symm
  cover := by
    intro f
    rcases cover f with hf | hc | ⟨p,g,hp⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hc)
    · obtain ⟨p',ht,hq,hg⟩ := hp.onGraph
      refine Or.inr (Or.inr ⟨p',?_⟩)
      rw [ht, hq]
      exact hg

end Twisted.Motion
end

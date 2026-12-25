import FamReturnWeights

/-! Section 9. Combine the explicit longitude components first, then the
    normal angle, then the collar pullback. The angle and the pullback
    may mix arbitrarily many longitude weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Return7
open Level8 End8

structure Return (φ : SpinFlow) (τ δ : Label → ℝ) (d : ℝ) : Prop where
  start : ∀ q, φ 0 q = q
  flow : ∀ s t q, φ (s+t) q = φ s (φ t q)
  continuousFlow : Continuous (fun z : ℝ × Label => φ z.1 z.2)
  period : ∀ t q, τ (φ t q) = τ q
  defect : ∀ t q, δ (φ t q) = δ q
  bound : ∀ q, |δ q| ≤ 2*Real.pi/d
  large : 5 ≤ d
  equ : ∀ q, φ (τ q) q = L (Real.pi+δ q/2) q

variable {φ : SpinFlow} {τ δ : Label → ℝ} {d : ℝ} {ℓ : ℕ} {G : Label → ℂ}
variable {f g : Label → ℝ}

theorem Return.law (h : Return φ τ δ d) (hℓ : ℓ ≤ 3) :
    Law φ τ (fun q => multiplier ℓ (δ q)) :=
  ⟨h.start,h.flow,h.period,fun t q => congrArg _ (h.defect t q),
    fun q => low_ne hℓ h.large (h.bound q)⟩

theorem Return.mode (h : Return φ τ δ d) (hℓ : Odd ℓ) (hG : Weight ℓ G) :
    Mode φ τ (fun q => multiplier ℓ (δ q)) G := by
  intro q
  rw [h.equ,hG,phase_odd ℓ hℓ]

def Return.solve (h : Return φ τ δ d) (hℓ : ℓ = 3 ∨ ℓ = 1)
    (hG : Weight ℓ G) (hc : Continuous G) : Solution φ (fun q => (G q).re) :=
  (h.mode (by rcases hℓ with rfl|rfl <;> norm_num : Odd ℓ) hG).solve
    (h.law (by omega)) (fun q => hc.comp (h.continuousFlow.comp (Continuous.prodMk_left q)))

def Solution.rewrite (A : Solution φ f) (h : ∀ q, f q = g q) : Solution φ g where
  u := A.u
  v := A.v
  du := A.du
  dv q s := by rw [← h]; exact A.dv q s

def Solution.linear (A : Solution φ f) (B : Solution φ g) (a b : ℝ) :
    Solution φ (fun q => a * f q + b * g q) :=
  A.combine B (fun _ => a) (fun _ => b) (fun _ _ => rfl) (fun _ _ => rfl)

def Return.minusAt (h : Return φ τ δ d)
    (P : Label → Label) (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) :
    Solution φ (fun q => minus (P q)) := by
  have hw (j : ℕ) (hj : j = 3 ∨ j = 1) : Weight j (fun q => F j (P q)) := by
    intro u q
    dsimp only
    rw [← he,F_weight hj]
  let A := h.solve (Or.inl rfl) (hw 3 (Or.inl rfl)) ((F_continuous 3).comp hp)
  let B := h.solve (Or.inr rfl) (hw 1 (Or.inr rfl)) ((F_continuous 1).comp hp)
  exact (A.linear B 1 1).rewrite (fun q => by simp [minus])

def Return.plusAt (h : Return φ τ δ d)
    (P : Label → Label) (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) :
    Solution φ (fun q => plus (P q)) := by
  let A := h.minusAt (fun q => Hopf.spin (Real.pi/2) (P q))
    (Hopf.spin_continuous.comp (f := fun q => (Real.pi/2,P q)) (continuous_const.prodMk hp))
    (fun u q => by dsimp only; rw [L_spin,he])
  let B := h.minusAt P hp he
  exact (A.linear B (1 / Real.sqrt 2) (-1 / Real.sqrt 2)).rewrite
    (fun q => by unfold plus; ring)

def Return.minusSolution (h : Return φ τ δ d) : Solution φ minus :=
  h.minusAt id continuous_id (fun _ _ => rfl)

def Return.plusSolution (h : Return φ τ δ d) : Solution φ plus :=
  h.plusAt id continuous_id (fun _ _ => rfl)

def tilted (α : Label → ℝ) (f : Label → ℝ) (q : Label) : ℝ :=
  Real.cos (α q) * f q - Real.sin (α q) * f (spinI (Real.pi/2) q)

def tilt {α : Label → ℝ} (hα : ∀ t q, α (φ t q) = α q)
    (A : Solution φ f) (B : Solution φ (fun q => f (spinI (Real.pi/2) q))) :
    Solution φ (tilted α f) :=
  (A.combine B (fun q => Real.cos (α q)) (fun q => -Real.sin (α q))
    (fun t q => by simp only [hα]) (fun t q => by simp only [hα])).rewrite
      (fun q => by simp [tilted,sub_eq_add_neg])

def Return.leftSolution (h : Return φ τ δ d) {α : Label → ℝ}
    (hα : ∀ t q, α (φ t q) = α q) : Solution φ (tilted α minus) :=
  tilt hα h.minusSolution (h.minusAt (spinI (Real.pi/2))
    (spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q)) (continuous_const.prodMk continuous_id))
    (fun u q => L_spinI u _ q))

def Return.rightSolution (h : Return φ τ δ d) {β : Label → ℝ}
    (hβ : ∀ t q, β (φ t q) = β q) (P : Label → Label)
    (hP : ∀ t q, P (φ t q) = φ t (P q)) :
    Solution φ (fun q => tilted β plus (P q)) :=
  (tilt hβ h.plusSolution (h.plusAt (spinI (Real.pi/2))
    (spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q)) (continuous_const.prodMk continuous_id))
    (fun u q => L_spinI u _ q))).pull P hP

end Twisted.Return7

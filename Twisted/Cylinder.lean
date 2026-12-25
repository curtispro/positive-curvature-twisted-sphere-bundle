import Twisted.Geometry

/-!
# The regular cylinder and the correction in Section 13

All maps live on the same sphere of labels. For convenience, functions of
the radial variable have values on the whole real line. The integrals use
[0,π], and radial differentiations in the proof are used only on (0,π).
-/

noncomputable section
set_option autoImplicit false

namespace Twisted

open MeasureTheory
open scoped BigOperators

abbrev Label := { q : Atlas.X // (∑ i : Fin 4, q i ^ 2) = 1 }
abbrev FieldOnCylinder := ℝ → Label → ℝ
abbrev SpinFlow := ℝ → Label → Label

inductive Side where
  | minus
  | plus
  deriving DecidableEq

def regular (t : ℝ) : Prop := 0 < t ∧ t < Real.pi

def weight : Side → ℝ → ℝ
  | .minus, t => 1 - t / Real.pi
  | .plus, t => t / Real.pi

theorem weight_sum (t : ℝ) : weight .minus t + weight .plus t = 1 := by
  simp only [weight]
  ring

def moment (i : Side) (F : FieldOnCylinder) (q : Label) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, weight i t * F t q

def timeMean (φ : SpinFlow) (T : ℝ) (v : Label → ℝ) (q : Label) : ℝ :=
  (∫ τ in (-T)..T, v (φ τ q)) / (2 * T)

def kernelPotential (φ : SpinFlow) (T : ℝ) (v : Label → ℝ) (q : Label) : ℝ :=
  -(∫ τ in (-T)..T, (T - |τ|) ^ 2 * v (φ τ q)) / (4 * T)

def along (φ : SpinFlow) (v : Label → ℝ) (q : Label) : ℝ :=
  deriv (fun s : ℝ => v (φ s q)) 0

/-- Data to pull the three flat components of a chart tensor to the cylinder.
Smooth consistency of these coordinate choices is part of the geometric work. -/
structure Cylinder where
  φ : SpinFlow
  chart : ℝ → Label → Atlas.Chart
  point : ℝ → Label → Atlas.X
  T : ℝ → Label → Atlas.X
  X : ℝ → Label → Atlas.X
  clairaut : Label → ℝ
  start : ∀ q, φ 0 q = q
  flow : ∀ s t q, φ (s + t) q = φ s (φ t q)
  conserved : ∀ t q, clairaut (φ t q) = clairaut q
  continuousFlow : Continuous (fun p : ℝ × Label => φ p.1 p.2)
  smoothFlow : ∃ Φ : ℝ × Atlas.X → Atlas.X,
    (∀ n : ℕ, ContDiff ℝ n Φ) ∧ ∀ t (q : Label), Φ (t,q.val) = (φ t q).val
  independent : ∀ t q, regular t → ∃ i j : Fin 4, T t q i * X t q j ≠ T t q j * X t q i

namespace Cylinder

def pull (b : Cylinder) (k : Atlas.Tensor) (u v : ℝ → Label → Atlas.X) :
    FieldOnCylinder :=
  fun t q => Atlas.eval k (b.chart t q) (b.point t q) (u t q) (v t q)

/-- The linear differential operator in equation (1). -/
def lin (b : Cylinder) (k : Atlas.Tensor) : FieldOnCylinder :=
  fun t q =>
    deriv (fun r => along b.φ (b.pull k b.T b.X r) q) t -
    deriv (fun y => deriv (fun r => b.pull k b.X b.X r q) y) t / 2 -
    along b.φ (along b.φ (b.pull k b.T b.T t)) q / 2

end Cylinder

/-- The scalar input of the moment argument. The metric and the tensors
here are chart fields on the odd bundle, with no regularity assumed by
the type. The separate evidence records below state the needed estimates. -/
structure Data where
  b : Cylinder
  g : Atlas.Tensor
  h₁ : Atlas.Tensor
  kBand : Atlas.Tensor
  Q : FieldOnCylinder
  scale : ℝ
  F : ℝ → ℝ
  cut : ℝ → ℝ
  β : Side → ℝ → ℝ
  δ : ℝ
  δpos : 0 < δ
  δsmall : δ < 1 / 4

namespace Data

def middle (d : Data) (q : Label) : Prop :=
  d.δ ≤ |d.b.clairaut q| ∧ |d.b.clairaut q| ≤ 1 - d.δ

def band (d : Data) : FieldOnCylinder := d.b.lin d.kBand

def Q₁ (d : Data) : FieldOnCylinder :=
  fun t q => d.Q t q + d.scale * d.band t q

def Q₂ (d : Data) : FieldOnCylinder :=
  fun t q => d.Q₁ t q - deriv (deriv d.F) t

def trimmed (d : Data) : FieldOnCylinder := fun t q => d.cut t * d.Q₂ t q

def V (d : Data) (i : Side) : Label → ℝ := moment i d.trimmed

def avg (d : Data) (T : ℝ) (i : Side) : Label → ℝ := timeMean d.b.φ T (d.V i)
def U (d : Data) (T : ℝ) (i : Side) : Label → ℝ := kernelPotential d.b.φ T (d.V i)

def Q₃ (d : Data) (T : ℝ) : FieldOnCylinder :=
  fun t q => d.trimmed t q -
    (d.β .minus t * (d.V .minus q - d.avg T .minus q) +
     d.β .plus t * (d.V .plus q - d.avg T .plus q))

def radialPrimitive (d : Data) (T : ℝ) (B : FieldOnCylinder) : FieldOnCylinder :=
  fun t q => 2 * (∫ r in (0 : ℝ)..t, (t-r) * (d.Q₃ T r q - B r q))

end Data

/-- The two moment identities from (2), with kᵢ the tangential values
and fᵢ the inward jets. The integration by parts on a smooth polar
extension is one of the geometric inputs. -/
def endMoment (D kL kR fL fR : ℝ) : Side → ℝ
  | .minus => (fL - (kR - kL) / D) / 2
  | .plus => (fR + (kR - kL) / D) / 2

theorem endMoment_sum (D kL kR fL fR : ℝ) :
    endMoment D kL kR fL fR .minus + endMoment D kL kR fL fR .plus =
      (fL + fR) / 2 := by
  simp only [endMoment]
  ring

end Twisted
end

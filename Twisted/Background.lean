import Twisted.Cylinder
import Twisted.Radial

/-!
# The orbit metric and the pointwise curvature calculation

The two coframes below are evaluated on the same tangent vector, after
pulling back the second by the gluing. The fourth component is ω/2 + du.
The coframes and the geometric identification are inputs. These formulas
specify the metric they must realize.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted.Background

def fSquared (x : ℝ) : ℝ :=
  1 - Real.cos (x / 2) ^ 4 / (1 + Real.sin x ^ 2 / 2)

def defect (x : ℝ) : ℝ := 1 - fSquared (Real.pi - x)

def flatten (ψ : ℝ → ℝ) (ε r x : ℝ) : ℝ :=
  Real.exp (-ψ (ε * Real.log (r / x)))

def latitudeFactor (N : ℕ) (cut : ℝ → ℝ) (θ : ℝ) : ℝ :=
  1 + cut θ / (2 * (N : ℝ) - 1)

def poleSquared (N : ℕ) (cut : ℝ → ℝ) (θ dθ dlon : ℝ) : ℝ :=
  ((latitudeFactor N cut θ) ^ 2 * dθ ^ 2 + Real.sin θ ^ 2 * dlon ^ 2) / 4

def frequency (N : ℕ) : ℝ := (N : ℝ) - 1 / 2
def ratio (N : ℕ) : ℝ := 2 * (N : ℝ) / (2 * (N : ℝ) - 1)

theorem resonance (N : ℕ) (hN : 1 ≤ N) :
    frequency N * ratio N = (N : ℝ) := by
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
  unfold frequency ratio
  rw [← mul_div_assoc]
  apply (div_eq_iff hd).2
  ring

/-- A common tangent vector in the two pulled-back coframes. -/
structure Components where
  dt : ℝ
  α : ℝ
  βL : ℝ
  γL : ℝ
  βR : ℝ
  γR : ℝ

def orbit (χ : ℝ → ℝ) (x α β γ : ℝ) : ℝ :=
  α ^ 2 + (1 - defect x * χ x) * β ^ 2 + fSquared x * γ ^ 2

def squared (χ mix : ℝ → ℝ) (t : ℝ) (v : Components) : ℝ :=
  v.dt ^ 2 +
  (1 - mix t) * orbit χ t v.α v.βL v.γL +
  mix t * orbit χ (Real.pi - t) v.α v.βR v.γR

theorem flat_restriction (χ mix : ℝ → ℝ) (t u v : ℝ) :
    squared χ mix t ⟨u, v, 0, 0, 0, 0⟩ = u ^ 2 + v ^ 2 := by
  dsimp only [squared, orbit]
  ring

/-- Reference curvature block in z = tan(t/2)^2. -/
def determinant (z : ℝ) : ℝ :=
  (1 + z) * (4 + 146*z + 958*z^2 + 2258*z^3 + 2266*z^4 + 1232*z^5 + 336*z^6) /
  ((z + 4)^2 * (4*z + 1)^3 * (z^2 + 4*z + 1)^2)

theorem determinant_pos {z : ℝ} (hz : 0 < z) : 0 < determinant z := by
  unfold determinant
  positivity

/-- The reciprocal radial coordinates at opposite ends. -/
theorem both_determinants {z : ℝ} (hz : 0 < z) :
    0 < determinant z ∧ 0 < determinant (1/z) :=
  ⟨determinant_pos hz, determinant_pos (one_div_pos.mpr hz)⟩

/-- The square completed in the scaled collar estimate. -/
theorem collar_square {x u A K s : ℝ}
    (hk : x ^ 2 ≤ K) (ha : -2 * u * x ≤ A) :
    -(u ^ 2 * s ^ 2) ≤ K + |s| * A := by
  have h := mul_le_mul_of_nonneg_left ha (abs_nonneg s)
  have hsq := sq_nonneg (x - u * |s|)
  rw [sub_sq, mul_pow, sq_abs] at hsq
  linarith only [hk, h, hsq]

/-- The regular chart fields must actually realize the cylinder formula,
including its distinguished orthonormal pair. -/
structure Model (d : Data) where
  inv : Atlas.Tensor
  initial : Atlas.IsMetric d.g inv
  N : ℕ
  large : 2 ≤ N
  latitudeCut : ℝ → ℝ
  ψ : ℝ → ℝ
  ε : ℝ
  width : ℝ
  εpos : 0 < ε
  width_pos : 0 < width
  mix : ℝ → ℝ
  component : ℝ → Label → Atlas.X → Components
  metricFormula : ∀ t q w, regular t →
    Atlas.eval d.g (d.b.chart t q) (d.b.point t q) w w =
      squared (flatten ψ ε width) mix t (component t q w)
  flatPair : ∀ t q (u v : ℝ), regular t →
    component t q (u • d.b.T t q + v • d.b.X t q) = ⟨u, v, 0, 0, 0, 0⟩

theorem model_flat_pair {d : Data} (g : Model d) (t : ℝ) (q : Label)
    (u v : ℝ) (ht : regular t) :
    let w := u • d.b.T t q + v • d.b.X t q
    Atlas.eval d.g (d.b.chart t q) (d.b.point t q) w w = u ^ 2 + v ^ 2 := by
  let w := u • d.b.T t q + v • d.b.X t q
  change Atlas.eval d.g (d.b.chart t q) (d.b.point t q) w w = _
  unfold w
  rw [g.metricFormula _ _ _ ht, g.flatPair _ _ _ _ ht, flat_restriction]

end Twisted.Background
end

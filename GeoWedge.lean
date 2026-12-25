import GeoGram
import GeoKoszulJets
import GeoKoszulBack
import GeoSymmetry

/-!
# Sectional curvature in graph coordinates

Use the six oriented pairs 01, 02, 03, 21, 31, 23 in the frame T,K,I,J.
Both copies of the bivector are evaluated against the curvature tensor.
The minor in slot 23 starts at order two and contributes a mixed term.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

abbrev Components := Idx → Idx → Idx → Idx → ℝ

def minor (x y : Idx → ℝ) (i j : Idx) := x i * y j - x j * y i

/-- Evaluate a two-form on the exterior product x ∧ y. -/
def wedgeEval (x y : Idx → ℝ) (A : Idx → Idx → ℝ) : ℝ :=
  minor x y 0 1 * A 0 1 + minor x y 0 2 * A 0 2 +
  minor x y 0 3 * A 0 3 + minor x y 2 1 * A 2 1 +
  minor x y 3 1 * A 3 1 + minor x y 2 3 * A 2 3

def wedgeSquare (x y : Idx → ℝ) (A : Components) : ℝ :=
  wedgeEval x y fun i j => wedgeEval x y (A i j)

private def detTilt (t ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  ξ₁/f₁ t * (η₂/f₂ t) - ξ₂/f₂ t * (η₁/f₁ t)

private def tailEval (t s ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Idx → Idx → ℝ) : ℝ :=
  η₁/f₁ t * A 0 2 + η₂/f₂ t * A 0 3 + ξ₁/f₁ t * A 2 1 +
    ξ₂/f₂ t * A 3 1 + s * detTilt t ξ₁ ξ₂ η₁ η₂ * A 2 3

private def scaled (t s H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Components) : ℝ :=
  H + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) +
    (A 0 1 2 3 + A 2 3 0 1) * detTilt t ξ₁ ξ₂ η₁ η₂ +
    tailEval t s ξ₁ ξ₂ η₁ η₂ (fun i j => tailEval t s ξ₁ ξ₂ η₁ η₂ (A i j))

private theorem wedge_scaled (t s ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Components)
    (hs : s ≠ 0) (h₁ : A 0 2 0 1 = A 0 1 0 2) (h₂ : A 0 3 0 1 = A 0 1 0 3)
    (h₃ : A 2 1 0 1 = A 0 1 2 1) (h₄ : A 3 1 0 1 = A 0 1 3 1)
    (h₅ : A 0 1 0 2 = -A 0 1 2 0) (h₆ : A 0 1 0 3 = -A 0 1 3 0) :
    wedgeSquare (planeX t s ξ₁ ξ₂) (planeY t s η₁ η₂) A / s ^ 2 =
      scaled t s (A 0 1 0 1 / s ^ 2)
        (A 0 1 2 0 / f₁ t / s) (A 0 1 3 0 / f₂ t / s)
        (A 0 1 2 1 / f₁ t / s) (A 0 1 3 1 / f₂ t / s) ξ₁ ξ₂ η₁ η₂ A := by
  simp [wedgeSquare,wedgeEval,minor,planeX,planeY,scaled,tailEval,detTilt,
    h₁,h₂,h₃,h₄,h₅,h₆]
  field_simp
  ring

private theorem tail_limit (t ξ₁ ξ₂ η₁ η₂ : ℝ)
    {A : ℝ → Idx → Idx → ℝ} {A₀ : Idx → Idx → ℝ}
    (hA : ∀ i j, Tendsto (fun s => A s i j) (𝓝[≠] 0) (𝓝 (A₀ i j))) :
    Tendsto (fun s => tailEval t s ξ₁ ξ₂ η₁ η₂ (A s)) (𝓝[≠] 0)
      (𝓝 (tailEval t 0 ξ₁ ξ₂ η₁ η₂ A₀)) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (((((hA 0 2).const_mul _).add ((hA 0 3).const_mul _)).add
    ((hA 2 1).const_mul _)).add ((hA 3 1).const_mul _)).add
      ((h.mul_const _).mul (hA 2 3))

private theorem scaled_limit (t ξ₁ ξ₂ η₁ η₂ : ℝ)
    {H e₁ e₂ g₁ g₂ : ℝ → ℝ} {H₀ x₁ x₂ y₁ y₂ : ℝ} {A : ℝ → Components} {A₀ : Components}
    (hH : Tendsto H (𝓝[≠] 0) (𝓝 H₀)) (he₁ : Tendsto e₁ (𝓝[≠] 0) (𝓝 x₁))
    (he₂ : Tendsto e₂ (𝓝[≠] 0) (𝓝 x₂)) (hg₁ : Tendsto g₁ (𝓝[≠] 0) (𝓝 y₁))
    (hg₂ : Tendsto g₂ (𝓝[≠] 0) (𝓝 y₂))
    (hA : ∀ i j k l, Tendsto (fun s => A s i j k l) (𝓝[≠] 0) (𝓝 (A₀ i j k l))) :
    Tendsto (fun s => scaled t s (H s) (e₁ s) (e₂ s) (g₁ s) (g₂ s) ξ₁ ξ₂ η₁ η₂ (A s))
      (𝓝[≠] 0) (𝓝 (scaled t 0 H₀ x₁ x₂ y₁ y₂ ξ₁ ξ₂ η₁ η₂ A₀)) := by
  have h := (((hg₁.mul_const ξ₁).add (hg₂.mul_const ξ₂)).sub (he₁.mul_const η₁)).sub
    (he₂.mul_const η₂)
  have h' := ((hA 0 1 2 3).add (hA 2 3 0 1)).mul_const (detTilt t ξ₁ ξ₂ η₁ η₂)
  refine ((hH.add (h.const_mul 2)).add h').add ?_
  exact tail_limit t ξ₁ ξ₂ η₁ η₂
    (A:=fun s i j => tailEval t s ξ₁ ξ₂ η₁ η₂ (A s i j))
    (A₀:=fun i j => tailEval t 0 ξ₁ ξ₂ η₁ η₂ (A₀ i j))
    (fun i j => tail_limit t ξ₁ ξ₂ η₁ η₂ (A:=fun s => A s i j) (hA i j))

variable {t : ℝ} (ht : regular t) (q : Label)

def graphNumerator (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  wedgeSquare (planeX t s ξ₁ ξ₂) (planeY t s η₁ η₂) (curvature ht q g)

def graphSection (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  graphNumerator ht q g s ξ₁ ξ₂ η₁ η₂ / graphGram ht q g s ξ₁ ξ₂ η₁ η₂

private theorem scaled_back (H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) :
    scaled t 0 H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ (curvature ht q back) =
      graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  simp only [scaled,tailEval,detTilt,graphJet,zero_mul,add_zero,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,mul_zero,zero_add]
  field_simp
  ring

/-- Quadratic coefficient of the undivided curvature numerator. -/
theorem numerator_limit (δ : ℝ) (n : Fin 3 → R) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ =>
      graphNumerator ht q (family (variation (physical δ) n) s) s ξ₁ ξ₂ η₁ η₂ / s ^ 2)
      (𝓝[≠] 0) (𝓝 (graphJet t (areaTerm ht q (physical δ))
        (E1 ht q (physical δ)) (E2 ht q (physical δ))
        (G1 ht q (physical δ)) (G2 ht q (physical δ)) ξ₁ ξ₂ η₁ η₂)) := by
  let v := variation (physical δ) n
  have hC (i j k l : Idx) :
      Tendsto (fun s => curvature ht q (family v s) i j k l)
        (𝓝[≠] 0) (𝓝 (curvature ht q back i j k l)) := by
    simpa only [family_zero] using (curvature_cont ht q v i j k l).tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [← scaled_back ht q]
  refine (scaled_limit t ξ₁ ξ₂ η₁ η₂
    (A:=fun s => curvature ht q (family v s)) (A₀:=curvature ht q back)
    (flat_limit ht q δ n) (E1_limit ht q (physical δ) n) (E2_limit ht q (physical δ) n)
    (G1_limit ht q (physical δ) n) (G2_limit ht q (physical δ) n) hC).congr' ?_
  filter_upwards [det_eventually ht q v, self_mem_nhdsWithin] with s hd hs
  have ex (k l : Idx) := exchange_tk ht q (physical δ) n s k l hd
  exact (wedge_scaled t s ξ₁ ξ₂ η₁ η₂ (curvature ht q (family v s)) hs
    (ex 0 2) (ex 0 3) (ex 2 1) (ex 3 1)
    (tk_skew ht q (physical δ) n s 2 0) (tk_skew ht q (physical δ) n s 3 0)).symm

/-- The reference Gram determinant is one, so dividing by the squared
area preserves the quadratic coefficient. -/
theorem graph_limit (δ : ℝ) (n : Fin 3 → R) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ =>
      graphSection ht q (family (variation (physical δ) n) s) s ξ₁ ξ₂ η₁ η₂ / s ^ 2)
      (𝓝[≠] 0) (𝓝 (graphJet t (areaTerm ht q (physical δ))
        (E1 ht q (physical δ)) (E2 ht q (physical δ))
        (G1 ht q (physical δ)) (G2 ht q (physical δ)) ξ₁ ξ₂ η₁ η₂)) := by
  have h := (numerator_limit ht q δ n ξ₁ ξ₂ η₁ η₂).div
    (gram_limit ht q (variation (physical δ) n) ξ₁ ξ₂ η₁ η₂) one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun s => div_right_comm _ _ _)

end Twisted.Geo.Koszul
end

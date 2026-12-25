import Twisted.CompactFrames
import Twisted.CurvatureJet

/-!
# Invariance of sectional curvature under changes of frame

The point and chart are fixed. We use the same two linear combinations of
the original vectors for every metric in the varying family.
-/

set_option autoImplicit false
noncomputable section
namespace Twisted.Atlas
open scoped Matrix

def frameMix (u v : X) (a b : ℝ) : X := fun i => a * u i + b * v i

theorem inverseField_symm_at {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (i j : I4) :
    inverseField g c p i j = inverseField g c p j i := by
  have ht : (matrixAt g c p)ᵀ = matrixAt g c p := by
    ext a b
    exact hs b a
  have hh : ((matrixAt g c p)⁻¹)ᵀ = (matrixAt g c p)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,ht]
  exact congrArg (fun M : Matrix I4 I4 ℝ => M j i) hh

theorem contract_interchange (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (i j k l : I4) :
    contract g h c p i j k l = contract g h c p k l i j := by
  unfold contract
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [hs b a]
  ring

theorem curvature_swap_first (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (i j k l : I4) :
    curvature g h c p j i k l = - curvature g h c p i j k l := by
  unfold curvature
  rw [contract_interchange g hs j l i k, contract_interchange g hs j k i l]
  ring

theorem curvature_swap_last (g h : Tensor) (c : Chart) (p : X) (i j k l : I4) :
    curvature g h c p i j l k = - curvature g h c p i j k l := by
  unfold curvature
  ring

private def pairValue (M : I4 → I4 → ℝ) (u v : X) :=
  ∑ i : I4, ∑ j : I4, M i j * u i * v j

private theorem pairValue_mix (M : I4 → I4 → ℝ) (u v : X) (a b d e : ℝ) :
    pairValue M (frameMix u v a b) (frameMix u v d e) =
      (a*d) * pairValue M u u + (a*e) * pairValue M u v +
      (b*d) * pairValue M v u + (b*e) * pairValue M v v := by
  simp only [pairValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold frameMix
  ring

private theorem pairValue_scale (M : I4 → I4 → ℝ) (u v : X) (a : ℝ) :
    pairValue (fun i j => a*M i j) u v = a * pairValue M u v := by
  simp only [pairValue, Finset.mul_sum, mul_assoc]

private theorem pairValue_skew (M : I4 → I4 → ℝ)
    (h : ∀ i j, M j i = -M i j) (u v : X) (a b d e : ℝ) :
    pairValue M (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d) * pairValue M u v := by
  have he (x y : X) : pairValue M y x = -pairValue M x y := by
    unfold pairValue
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h i j]
    ring
  have hz (x : X) : pairValue M x x = 0 := by linarith only [he x x]
  rw [pairValue_mix,hz,hz,he u v]
  ring

private def pairedCurvature (g h : Tensor) (c : Chart) (p u v : X) :=
  pairValue (fun i j => pairValue (curvature g h c p i j) u v) u v

private theorem pairedCurvature_eq (g h : Tensor) (c : Chart) (p u v : X) :
    pairedCurvature g h c p u v =
    ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      curvature g h c p i j k l * u i * v j * u k * v l := by
  simp only [pairedCurvature, pairValue, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

private theorem pairedCurvature_mix (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (u v : X) (a b d e : ℝ) :
    pairedCurvature g h c p (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d)^2 * pairedCurvature g h c p u v := by
  have hleft (x y : X) (i j : I4) :
      pairValue (curvature g h c p j i) x y = -pairValue (curvature g h c p i j) x y := by
    unfold pairValue
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [curvature_swap_first g hs i j k l]
    ring
  have hr (i j : I4) := pairValue_skew _ (curvature_swap_last g h c p i j) u v a b d e
  unfold pairedCurvature
  rw [pairValue_skew _ (hleft _ _),sq,mul_assoc]
  simp only [hr,pairValue_scale]

theorem eval_frameMix (g : Tensor) (c : Chart) (p u v : X) (a b d e : ℝ) :
    eval g c p (frameMix u v a b) (frameMix u v d e) =
      (a*d)*eval g c p u u + (a*e)*eval g c p u v +
      (b*d)*eval g c p v u + (b*e)*eval g c p v v :=
  pairValue_mix (g c p) u v a b d e

theorem eval_symm_at {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (u v : X) :
    eval g c p v u = eval g c p u v := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hs j i]
  ring

theorem areaSquared_frameMix {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (u v : X) (a b d e : ℝ) :
    areaSquared g c p (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d)^2 * areaSquared g c p u v := by
  simp only [areaSquared,eval_frameMix,eval_symm_at hs u v]
  ring

/-- A GL(2) change acts on the curvature numerator and squared area by
the common factor det². The identities also apply when the new metric
is indefinite or singular, with Lean's total division operation. -/
theorem sectionalAt_frameMix {g h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (hi : ∀ i j, h c p i j = h c p j i)
    (u v : X) {a b d e : ℝ} (hdet : a*e-b*d ≠ 0) :
    sectionalAt g h c p (frameMix u v a b) (frameMix u v d e) =
      sectionalAt g h c p u v := by
  unfold sectionalAt
  rw [← pairedCurvature_eq, ← pairedCurvature_eq, pairedCurvature_mix g hi,
    areaSquared_frameMix hs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hdet)

theorem sectionalAt_inverse_frameMix {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i)
    (u v : X) {a b d e : ℝ} (hdet : a*e-b*d ≠ 0) :
    sectionalAt g (inverseField g) c p (frameMix u v a b) (frameMix u v d e) =
      sectionalAt g (inverseField g) c p u v :=
  sectionalAt_frameMix hs (inverseField_symm_at hs) u v hdet

/-- Gram-Schmidt in coefficients. The second vector is proportional to
A v − B u where A = g(u,u) and B = g(u,v). -/
private theorem gramSchmidt_coefficients {A B D : ℝ} (hA : 0 < A)
    (hG : 0 < A*D-B^2) :
    ∃ a b d e : ℝ, a*e-b*d ≠ 0 ∧
      (a*a)*A + (a*b)*B + (b*a)*B + (b*b)*D = 1 ∧
      (d*d)*A + (d*e)*B + (e*d)*B + (e*e)*D = 1 ∧
      (a*d)*A + (a*e)*B + (b*d)*B + (b*e)*D = 0 := by
  let x := Real.sqrt A
  let y := Real.sqrt (A*(A*D-B^2))
  have hx : 0 < x := Real.sqrt_pos.mpr hA
  have hy : 0 < y := Real.sqrt_pos.mpr (mul_pos hA hG)
  have hx₂ : x^2 = A := Real.sq_sqrt hA.le
  have hy₂ : y^2 = A*(A*D-B^2) := Real.sq_sqrt (mul_pos hA hG).le
  refine ⟨x⁻¹, 0, -B/y, A/y, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul,sub_zero]
    positivity
  · simp only [zero_mul,mul_zero,add_zero]
    rw [← mul_inv,← sq,hx₂,inv_mul_cancel₀ hA.ne']
  · field_simp
    nlinarith only [hy₂]
  · field_simp
    ring

/-- The change of basis depends only on g at the original frame. -/
theorem IsMetric.frameMix_orthonormal {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) :
    ∃ a b d e : ℝ, a*e-b*d ≠ 0 ∧
      eval g f.chart f.point (frameMix f.u f.v a b) (frameMix f.u f.v a b) = 1 ∧
      eval g f.chart f.point (frameMix f.u f.v d e) (frameMix f.u f.v d e) = 1 ∧
      eval g f.chart f.point (frameMix f.u f.v a b) (frameMix f.u f.v d e) = 0 := by
  have hu : f.u ≠ 0 := by
    intro hz
    obtain ⟨i,j,hij⟩ := f.independent
    exact hij (by simp [hz])
  have hA := hg.definite f.chart f.point f.u hu
  have hG := hg.gram_pos f
  unfold gram at hG
  obtain ⟨a,b,d,e,hdet,h₁,h₂,h₃⟩ := gramSchmidt_coefficients hA hG
  refine ⟨a,b,d,e,hdet,?_⟩
  simp only [eval_frameMix,hg.eval_symm f.chart f.point f.v f.u]
  exact ⟨h₁,h₂,h₃⟩

/-- Choose one orthonormal frame in the same chart and at the same point.
It gives the identical sectional value for every symmetric tensor and its
computed inverse. No positivity interval for a perturbed family is needed. -/
theorem IsMetric.normalize_frame_symm {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ m : Tensor, (∀ i j, m f.chart f.point i j = m f.chart f.point j i) →
        sectionalAt m (inverseField m) f.chart f.point f.u f.v =
        sectionalAt m (inverseField m) f.chart x.1 x.2.1 x.2.2 := by
  obtain ⟨a,b,d,e,hd,h₁,h₂,h₃⟩ := hg.frameMix_orthonormal f
  refine ⟨(f.point,frameMix f.u f.v a b,frameMix f.u f.v d e),
    ⟨hp,h₁,h₂,h₃⟩,rfl,?_⟩
  intro m hm
  exact (sectionalAt_inverse_frameMix hm f.u f.v hd).symm

/-- This version accepts an arbitrary certified inverse. -/
theorem IsMetric.normalize_frame {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ m h : Tensor, IsMetric m h →
        sectionalAt m h f.chart f.point f.u f.v =
        sectionalAt m h f.chart x.1 x.2.1 x.2.2 := by
  obtain ⟨x,hx,he,hm⟩ := hg.normalize_frame_symm f hp
  refine ⟨x,hx,he,?_⟩
  intro m h hmet
  rw [← hmet.inverse_eq]
  exact hm m (hmet.symmetry f.chart f.point)

/-- Equality of the entire lines permits taking derivatives without
differentiating the normalization map. The frame x is chosen before
both variations and the real parameter. -/
theorem IsMetric.normalize_frame_family {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x : Triple, ∃ hx : x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ h k : Tensor, Variation h → Variation k →
        sectionalFamily g h k f = sectionalFamily g h k (unitFrame g f.chart x hx) := by
  obtain ⟨x,hx,he,hm⟩ := hg.normalize_frame_symm f hp
  refine ⟨x,hx,he,?_⟩
  intro h k hh hk
  funext s
  exact hm (family g h k s) ((hg.variation.family_tensor hh hk s).symmetry f.chart f.point)

end Twisted.Atlas
end

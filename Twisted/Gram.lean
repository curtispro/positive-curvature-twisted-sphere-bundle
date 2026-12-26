import Twisted.Cylinder
import Twisted.Radial
import Twisted.Standard

noncomputable section
set_option autoImplicit false

/-!
# Positivity of the Gram determinant

The only metric properties used are symmetry and positive definiteness.
The nonzero minor in the frame supplies independence.
-/

namespace Twisted.Atlas

theorem IsMetric.eval_symm {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) : eval g c p u v = eval g c p v u := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hg.symmetry c p j i]
  ring

private theorem eval_combination (g : Tensor) (c : Chart) (p u v : X) (A B : ℝ) :
    eval g c p (fun k => A * v k - B * u k) (fun k => A * v k - B * u k) =
      A ^ 2 * eval g c p v v - A * B * eval g c p v u -
        A * B * eval g c p u v + B ^ 2 * eval g c p u u := by
  unfold eval
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  poly_close

/-- With A = g(u,u) and B = g(u,v), the nonzero vector A v − B u
has squared length equal to A times the Gram determinant. -/
theorem IsMetric.gram_pos {g h : Tensor} (hg : IsMetric g h) (f : Frame) :
    0 < gram g f := by
  obtain ⟨i, j, hij⟩ := f.independent
  have hu : f.u ≠ 0 := by
    intro hz
    apply hij
    simp [hz]
  let A := eval g f.chart f.point f.u f.u
  let B := eval g f.chart f.point f.u f.v
  let w : X := fun k => A * f.v k - B * f.u k
  have hA : 0 < A := hg.definite f.chart f.point f.u hu
  have hw : w ≠ 0 := by
    intro hz
    have hi : A * f.v i = B * f.u i := by
      apply sub_eq_zero.mp
      exact congrFun hz i
    have hj : A * f.v j = B * f.u j := by
      apply sub_eq_zero.mp
      exact congrFun hz j
    apply hij
    apply mul_left_cancel₀ hA.ne'
    calc
      A * (f.u i * f.v j) = f.u i * (A * f.v j) := by poly_close
      _ = f.u i * (B * f.u j) := by rw [hj]
      _ = f.u j * (B * f.u i) := by poly_close
      _ = f.u j * (A * f.v i) := by rw [hi]
      _ = A * (f.u j * f.v i) := by poly_close
  have hgram : eval g f.chart f.point w w = A * gram g f := by
    dsimp only [w]
    rw [eval_combination g f.chart f.point f.u f.v A B,
      hg.eval_symm f.chart f.point f.v f.u]
    dsimp only [A, B, gram]
    poly_close
  have hpos := hg.definite f.chart f.point w hw
  rw [hgram] at hpos
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt hn))) hpos

/-!
# From compatible coefficients to a smooth Riemannian metric

The preferred chart at a point gives a concrete representation of its tangent
space in Mathlib. The change of representation in the tangent bundle is the
derivative of a chart change, so the two generator identities suffice for
smoothness of the corresponding section of the bundle of bilinear forms.
-/

open Set Topology Filter Bundle
open scoped ContDiff Manifold
attribute [local instance] surface_smooth

def coordinateForm (g : Tensor) (c : Chart) (p : X) : X →L[ℝ] X →L[ℝ] ℝ :=
  ∑ i : I4, ∑ j : I4, g c p i j •
    ((ContinuousLinearMap.proj i : X →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj j : X →L[ℝ] ℝ))

theorem coordinateForm_eval (g : Tensor) (c : Chart) (p u v : X) :
    coordinateForm g c p u v = eval g c p u v := by
  simp [coordinateForm, eval, ContinuousLinearMap.sum_apply, mul_assoc]

theorem IsMetric.coordinateForm_smooth {g h : Tensor} (hg : IsMetric g h) (c : Chart) :
    ContDiff ℝ ∞ (coordinateForm g c) := by
  unfold coordinateForm
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_infty.mpr (hg.smooth c i j)).smul contDiff_const

/-- Positivity gives a lower bound on the unit sphere of the model norm.
The resulting boundedness is required by Mathlib for the topology on each fiber. -/
theorem bounded_inner_unit (B : X →L[ℝ] X →L[ℝ] ℝ)
    (h : ∀ x, x ≠ 0 → 0 < B x x) :
    Bornology.IsVonNBounded ℝ {x : X | B x x < 1} := by
  have hn : (Metric.sphere (0 : X) 1).Nonempty := by
    exact ⟨1, by simp⟩
  have hc : Continuous (fun x : X => B x x) := B.continuous.clm_apply continuous_id
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hn hc.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hp := h u hu0
  rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall (0 : X)]
  refine ⟨Real.sqrt (1 / B u u), ?_⟩
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
  by_cases h0 : v = 0
  · subst v
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hn' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hvs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hn'
  have hm : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hvs
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hm
  rw [le_div_iff₀ hp]
  calc
    _ ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = B v v := by field_simp
    _ ≤ 1 := le_of_lt hv

abbrev Tang := TangentSpace (M := Surface) 𝓘(ℝ,X)

def chosenInner (g : Tensor) (x : Surface) : Tang x →L[ℝ] Tang x →L[ℝ] ℝ :=
  coordinateForm g x.out.1 x.out.2

theorem chart_symmL (a x : Surface) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt X Tang a).symmL ℝ x =
      (fderiv ℝ (chartChange a.out.1 x.out.1) (patch a.out.1 x) : X →L[ℝ] X) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (patch x.out.1 ∘ (patch a.out.1).symm)
    (range (id : X → X)) (patch a.out.1 x) = _
  rw [range_id, fderivWithin_univ, patch_symm]
  have he : param a.out.1 (patch a.out.1 x) = x := by
    rw [← patch_symm]
    exact (patch a.out.1).left_inv hx
  have ho : overlap a.out.1 x.out.1 (patch a.out.1 x) :=
    (patch_overlap _ _ _).mp (by rw [he]; exact mem_chart_source X x)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(overlap_isOpen _ _).mem_nhds ho] with p hp
  exact patch_change hp

theorem Compatible.chart_inner {g : Tensor} (hg : Compatible g)
    (a x : Surface) (hx : x ∈ (chartAt X a).source) (v w : X) :
    chosenInner g x ((trivializationAt X Tang a).symmL ℝ x v)
        ((trivializationAt X Tang a).symmL ℝ x w) =
      coordinateForm g a.out.1 (patch a.out.1 x) v w := by
  have he : param a.out.1 (patch a.out.1 x) = x := by
    rw [← patch_symm]
    exact (patch a.out.1).left_inv hx
  have hp : param x.out.1 x.out.2 = x := x.out_eq
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (param_eq.mp (he.trans hp.symm))
  unfold chosenInner
  erw [chart_symmL a x hx, coordinateForm_eval, coordinateForm_eval, hg.on_overlap ho, hc]
  rfl

abbrev Forms := fun x : Surface => Tang x →L[ℝ] Tang x →L[ℝ] ℝ
abbrev ModelForms := X →L[ℝ] X →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
theorem Compatible.chart_section {g : Tensor} (hg : Compatible g)
    (a x : Surface) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt ModelForms Forms a (TotalSpace.mk' ModelForms (E := Forms) x
      (chosenInner g x))).2 = coordinateForm g a.out.1 (patch a.out.1 x) := by
  have hb : x ∈ (trivializationAt X Tang a).baseSet := hx
  ext v w
  change ContinuousLinearMap.inCoordinates X Tang (X →L[ℝ] ℝ)
    (fun x => Tang x →L[ℝ] Bundle.Trivial Surface ℝ x) a x a x (chosenInner g x) v w = _
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simpa using hg.chart_inner a x hx v w

set_option maxHeartbeats 800000 in
theorem IsMetric.chosenInner_smooth {g h : Tensor} (hg : IsMetric g h) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ, ModelForms)) ∞
      (fun x => TotalSpace.mk' ModelForms (E := Forms) x (chosenInner g x)) := by
  intro a
  rw [contMDiffAt_section]
  have hchart : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch a.out.1) a :=
    contMDiffAt_extChartAt
  have hlocal := (hg.coordinateForm_smooth a.out.1).contMDiff.contMDiffAt.comp a hchart
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt X a).open_source.mem_nhds (mem_chart_source X a)] with x hx
  exact hg.transition.chart_section a x hx

/-- A metric in coordinates yields an actual Mathlib smooth Riemannian metric
on the tangent bundle of the quotient. -/
def IsMetric.smoothMetric {g h : Tensor} (hg : IsMetric g h) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X Tang where
  inner := chosenInner g
  symm x v w := by
    unfold chosenInner
    erw [coordinateForm_eval, coordinateForm_eval, hg.eval_symm]
  pos x v hv := by
    unfold chosenInner
    erw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  isVonNBounded x := by
    apply bounded_inner_unit (coordinateForm g x.out.1 x.out.2)
    intro v hv
    rw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  contMDiff := hg.chosenInner_smooth

theorem param_contMDiff (c : Chart) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (param c) := by
  intro p
  rw [← patch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)
  · change p ∈ ((param_embedding c).toOpenPartialHomeomorph (param c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem param_derivative (c : Chart) (p : X) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p =
      (fderiv ℝ (chartChange c (param c p).out.1) p : X →L[ℝ] X) := by
  have hd : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p :=
    (param_contMDiff c p).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd]
  change fderivWithin ℝ (patch (param c p).out.1 ∘ param c)
    (range (id : X → X)) p = _
  rw [range_id, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have h : overlap c (param c p).out.1 p :=
    (patch_overlap _ _ _).mp (mem_chart_source X (param c p))
  filter_upwards [(overlap_isOpen _ _).mem_nhds h] with q hq
  exact patch_change hq

/-- Pullback of the intrinsic metric by every chart parameterization gives
exactly the original tensor evaluated on arbitrary real tangent vectors. -/
theorem IsMetric.smoothMetric_pullback {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) :
    hg.smoothMetric.inner (param c p)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p u)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p v) = eval g c p u v := by
  have hp : param (param c p).out.1 (param c p).out.2 = param c p := (param c p).out_eq
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (param_eq.mp hp.symm)
  unfold IsMetric.smoothMetric chosenInner
  dsimp only
  erw [param_derivative, coordinateForm_eval, hg.transition.on_overlap ho, hc]
  rfl

theorem metric_of_standard_coefficients {g : Tensor}
    (hs : ∀ c i j, ContDiff ℝ ∞ (fun p : X => g c p i j))
    (hc : Compatible g) (hp : ∀ c p, (matrixAt g c p).PosDef) :
    IsMetric g (inverseField g) := by
  refine ⟨fun c i j => contDiff_infty.mp (hs c i j), ?_, ?_, hc, ?_⟩
  · intro c p i j
    have he := (hp c p).isHermitian.apply j i
    rw [star_trivial] at he
    exact he
  · intro c p u hu
    have he : dotProduct (star u) (Matrix.mulVec (matrixAt g c p) u) =
        eval g c p u u := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      unfold eval
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      change u i * (g c p i j * u j) = g c p i j * u i * u j
      ring
    rw [← he]
    exact (hp c p).2 u hu
  · intro c p i j
    have hi := Matrix.mul_nonsing_inv (matrixAt g c p)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hp c p).isUnit)
    have hij := congrArg (fun A : Matrix I4 I4 ℝ => A i j) hi
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    exact hij

abbrev SmoothMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X Tang

/-- Read the tensor back by differentiating the parameterizations, without a
choice of representative of a tangent vector. -/
def metricCoeffs (G : SmoothMetric) : Tensor :=
  fun c p i j => G.inner (param c p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p (e i))
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (param c) p (e j))

theorem IsMetric.coeffs_eq {g h : Tensor} (hg : IsMetric g h) :
    metricCoeffs hg.smoothMetric = g := by
  funext c p i j
  rw [metricCoeffs, hg.smoothMetric_pullback]
  simp [eval, e, mul_ite]

/-- The target gives an intrinsic smooth metric. The positivity conclusion
still uses the coordinate curvature formula, now on the coefficients
recovered from that very metric. -/
theorem StandardTarget.intrinsic (ht : StandardTarget) :
    ∃ G : SmoothMetric, ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u,v] →
      0 < areaSquared (metricCoeffs G) c p u v ∧
      0 < sectionalAt (metricCoeffs G) (inverseField (metricCoeffs G)) c p u v := by
  obtain ⟨g,hs,hc,hp,hpos⟩ := ht
  have hg := metric_of_standard_coefficients hs hc hp
  refine ⟨hg.smoothMetric, ?_⟩
  rw [hg.coeffs_eq]
  exact hpos

end Twisted.Atlas

/-!
# The orbit metric and the pointwise curvature calculation

The two coframes below are evaluated on the same tangent vector, after
pulling back the second by the gluing. The fourth component is ω/2 + du.
The coframes and the geometric identification are inputs. These formulas
specify the metric they must realize.
-/

namespace Twisted.Background

def fSquared (x : ℝ) : ℝ :=
  1 - Real.cos (x / 2) ^ 4 / (1 + Real.sin x ^ 2 / 2)

def defect (x : ℝ) : ℝ := 1 - fSquared (Real.pi - x)

def flatten (ψ : ℝ → ℝ) (ε r x : ℝ) : ℝ :=
  Real.exp (-ψ (ε * Real.log (r / x)))

def frequency (N : ℕ) : ℝ := (N : ℝ) - 1 / 2
def ratio (N : ℕ) : ℝ := 2 * (N : ℝ) / (2 * (N : ℝ) - 1)

theorem resonance (N : ℕ) (hN : 1 ≤ N) :
    frequency N * ratio N = (N : ℝ) := by
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
  unfold frequency ratio
  rw [← mul_div_assoc]
  apply (div_eq_iff hd).2
  poly_close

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

/-!
# Turning two moment bounds into sectional positivity

The remainder estimate is stated AFTER moving the test plane. In the interior
it must hold as a lower estimate for EVERY independent pair. This prevents the
weaker assertion on the old zero planes from being substituted by accident.
-/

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
    poly_close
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
  poly_close

def coefficient (d : Data) (k : Atlas.Tensor) : FieldOnCylinder :=
  fun t q => d.Q t q + d.b.lin k t q

theorem corrected_value {d : Data} {l : Lift} {T : ℝ} {B : FieldOnCylinder}
    (h : CorrectionIdentity d l T B) (t : ℝ) (q : Label) (ht : regular t) :
    coefficient d (second d l T B) t q = (1 - d.cut t) * d.Q₂ t q + B t q := by
  unfold coefficient
  rw [h t q ht]
  unfold Data.Q₃ Data.trimmed Data.Q₂ Data.Q₁
  poly_close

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

/-- A single pair of tensors, with a common bound for all small positive s. -/
def QuadraticEstimate (g h₁ h₂ : Atlas.Tensor) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, 0 < s → s < ρ →
    ∃ inv : Atlas.Tensor, Atlas.Positive (Atlas.family g h₁ h₂ s) inv ∧
      ∀ f : Atlas.Frame, c * s ^ 2 ≤ Atlas.sec (Atlas.family g h₁ h₂ s) inv f

/-!
# Section 13. Two integrations of the radial discrepancy

After the cutoffs, the source and both dual bumps can be extended by
zero to continuous functions on the real line. For each fixed label
the triangular kernel splits into two ordinary interval integrals.
-/

theorem Filling.radial_continuous {d : Data} {T : ℝ} (b : Filling d T) (q : Label) :
    Continuous (fun t => b.B t q) := by
  obtain ⟨f, hf, he⟩ := b.smooth
  have h : (fun t => b.B t q) = (fun t => f (t, q.val)) := by
    funext t
    exact (he t q).symm
  rw [h]
  exact (hf 0).continuous.comp (Continuous.prodMk_left q.val)

theorem corrected_radial_continuous {d : Data}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (T : ℝ) (q : Label) :
    Continuous (fun t => d.Q₃ T t q) := by
  unfold Data.Q₃
  exact (htrim q).sub
    (((hβ .minus).mul (continuous_const (y := d.V .minus q - d.avg T .minus q))).add
      ((hβ .plus).mul (continuous_const (y := d.V .plus q - d.avg T .plus q))))

/-- Integral of the affine kernel as a difference of ordinary primitives. -/
theorem triangular_split {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, (t-r) * f r) =
      t * (∫ r in (0 : ℝ)..t, f r) - (∫ r in (0 : ℝ)..t, r * f r) := by
  have ha : Continuous (fun r => t * f r) := continuous_const.mul hf
  have hb : Continuous (fun r => r * f r) := continuous_id.mul hf
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable (μ := volume) 0 t) (hb.intervalIntegrable (μ := volume) 0 t),
    intervalIntegral.integral_const_mul]

/-- The two endpoint terms cancel in the first derivative. -/
theorem triangular_deriv {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (fun t => 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r)) =
      (fun t => 2 * (∫ r in (0 : ℝ)..t, f r)) := by
  have hb : Continuous (fun r => r * f r) := continuous_id.mul hf
  have hs : (fun t => 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r)) =
      (fun t => 2 * (t * (∫ r in (0 : ℝ)..t, f r) - (∫ r in (0 : ℝ)..t, r * f r))) := by
    funext t
    rw [triangular_split hf t]
  rw [hs]
  funext t
  have h₀ := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h₁ := (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := (((hasDerivAt_id' t).fun_mul h₀).fun_sub h₁).const_mul 2
  exact h.deriv.trans (by ring)

theorem triangular_second_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    deriv (deriv (fun y => 2 * (∫ r in (0 : ℝ)..y, (y-r) * f r))) t =
      2 * f t := by
  rw [triangular_deriv hf]
  exact ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 2).deriv

theorem radialEquation_of_continuous {d : Data} {T : ℝ}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (b : Filling d T) :
    RadialEquation d T b.B := by
  intro t q _
  have hf : Continuous (fun r => d.Q₃ T r q - b.B r q) :=
    (corrected_radial_continuous htrim hβ T q).sub (b.radial_continuous q)
  exact triangular_second_deriv hf t

/-- Continuity supplies the integrability fields of DualBumps. -/
theorem radial_weight_continuous (i : Side) : Continuous (weight i) := by
  cases i with
  | minus =>
    change Continuous (fun t : ℝ => 1 - t / Real.pi)
    exact continuous_const.sub (continuous_id.div_const Real.pi)
  | plus =>
    change Continuous (fun t : ℝ => t / Real.pi)
    exact continuous_id.div_const Real.pi

theorem dualBumps_of_continuous {d : Data}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i))
    (hdual : ∀ i j, (∫ t in (0 : ℝ)..Real.pi, weight i t * d.β j t) =
      if i = j then (1 : ℝ) else 0) : DualBumps d := by
  refine ⟨?_, ?_, hdual⟩
  · intro i q
    exact ((radial_weight_continuous i).mul (htrim q)).intervalIntegrable 0 Real.pi
  · intro i j r
    exact (((radial_weight_continuous i).mul (hβ j)).mul
      (continuous_const (y := r))).intervalIntegrable 0 Real.pi

/-- The two affine weights span the full kernel r ↦ t-r for each t. -/
theorem triangular_full_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0)
    (t : ℝ) : (∫ r in (0 : ℝ)..Real.pi, (t-r) * f r) = 0 := by
  have ha : Continuous (fun r => t * (weight .minus r * f r)) :=
    continuous_const.mul ((radial_weight_continuous .minus).mul hf)
  have hb : Continuous (fun r => (t-Real.pi) * (weight .plus r * f r)) :=
    continuous_const.mul ((radial_weight_continuous .plus).mul hf)
  have he : (fun r => (t-r) * f r) =
      (fun r => t * (weight .minus r * f r) +
        (t-Real.pi) * (weight .plus r * f r)) := by
    funext r
    simp only [weight]
    field_simp [Real.pi_ne_zero]
    poly_close
  rw [he, intervalIntegral.integral_add
    (ha.intervalIntegrable (μ := volume) 0 Real.pi)
    (hb.intervalIntegrable (μ := volume) 0 Real.pi),
    intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t-Real.pi),
    hm .minus, hm .plus]
  poly_close

/-- Two vanishing moments ensure that the primitive vanishes near the
right core as well as the left. The formulas hold also outside [0,π]. -/
theorem triangular_support {f : ℝ → ℝ} (hf : Continuous f)
    (hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0)
    {a : ℝ} (ha : 0 < a)
    (hs : ∀ r : ℝ, r < a ∨ Real.pi - a < r → f r = 0)
    {t : ℝ} (ht : t < a ∨ Real.pi - a < t) :
    (∫ r in (0 : ℝ)..t, (t-r) * f r) = 0 := by
  rcases ht with hl | hr
  · calc
      _ = (∫ _r in (0 : ℝ)..t, (0 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro r h
        change (t-r) * f r = 0
        have hle : r ≤ max 0 t := h.2
        rw [hs r (Or.inl (lt_of_le_of_lt hle (max_lt ha hl))), mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  · have he : (∫ r in t..Real.pi, (t-r) * f r) = 0 := by
      calc
        _ = (∫ _r in t..Real.pi, (0 : ℝ)) := by
          apply intervalIntegral.integral_congr
          intro r h
          change (t-r) * f r = 0
          have hle : min t Real.pi ≤ r := h.1
          have ha' : Real.pi - a < Real.pi := by linarith only [ha]
          rw [hs r (Or.inr (lt_of_lt_of_le (lt_min hr ha') hle)), mul_zero]
        _ = 0 := intervalIntegral.integral_zero
    have hc : Continuous (fun r => (t-r) * f r) :=
      (continuous_const.sub continuous_id).mul hf
    have hj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t)
      (hc.intervalIntegrable (μ := volume) t Real.pi)
    rw [he, add_zero, triangular_full_zero hf hm t] at hj
    exact hj

/-- The same collar width works for every label once the cutoff sources
and both bumps vanish in fixed end collars. -/
theorem radialPrimitive_support {d : Data} {T : ℝ}
    (htrim : ∀ q : Label, Continuous (fun t => d.trimmed t q))
    (hβ : ∀ i : Side, Continuous (d.β i)) (b : Filling d T)
    (hs : ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi - a < t →
      d.trimmed t q = 0 ∧ ∀ i : Side, d.β i t = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t q, t < a ∨ Real.pi - a < t →
      d.radialPrimitive T b.B t q = 0 := by
  obtain ⟨a, ha, hsource⟩ := hs
  obtain ⟨c, hc, hfill⟩ := b.interiorSupport
  refine ⟨min a c, lt_min ha hc, ?_⟩
  intro t q ht
  let f : ℝ → ℝ := fun r => d.Q₃ T r q - b.B r q
  have hQ := corrected_radial_continuous htrim hβ T q
  have hB := b.radial_continuous q
  have hf : Continuous f := hQ.sub hB
  have hm : ∀ i : Side, (∫ r in (0 : ℝ)..Real.pi, weight i r * f r) = 0 := by
    intro i
    have hw := radial_weight_continuous i
    have hmatch := b.matchMoments i q
    unfold moment at hmatch
    dsimp only [f]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      ((hw.mul hQ).intervalIntegrable (μ := volume) 0 Real.pi)
      ((hw.mul hB).intervalIntegrable (μ := volume) 0 Real.pi), hmatch, sub_self]
  have hz : ∀ r : ℝ, r < min a c ∨ Real.pi - min a c < r → f r = 0 := by
    intro r hr
    have hand : (r < a ∨ Real.pi - a < r) ∧ (r < c ∨ Real.pi - c < r) := by
      rcases hr with h | h
      · exact ⟨Or.inl (lt_of_lt_of_le h (min_le_left _ _)),
          Or.inl (lt_of_lt_of_le h (min_le_right _ _))⟩
      · exact ⟨Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_left a c) Real.pi) h),
          Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_right a c) Real.pi) h)⟩
    obtain ⟨htr, hb⟩ := hsource r q hand.1
    simp only [f, Data.Q₃, htr, hb, hfill r q hand.2, zero_mul, add_zero, sub_zero]
  change 2 * (∫ r in (0 : ℝ)..t, (t-r) * f r) = 0
  rw [triangular_support hf hm (lt_min ha hc) hz ht, mul_zero]

end Twisted

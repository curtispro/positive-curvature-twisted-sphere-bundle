import TangentCoordinates
set_option synthInstance.maxHeartbeats 250000

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# A smooth metric on the projective incidence submanifold
Use the actual Mathlib tangent bundle for the projective ratio charts.
-/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.Metric
open Twisted.Atlas Set Topology Filter Bundle
open scoped ContDiff Manifold
attribute [local instance] blowUp_smooth

def pref (x : BlowUp) : Chart := (affine_cover x).choose

def pos (x : BlowUp) : X := projectivePatch (pref x) x

theorem present (x : BlowUp) : affine (pref x) (pos x) = x := by
  unfold pos
  rw [← projectivePatch_symm]
  exact (projectivePatch (pref x)).left_inv (mem_chart_source X x)

theorem incoming {c : Chart} {p : X} {x : BlowUp} (he : affine c p = x) :
    overlap c (pref x) p := by
  apply domain_overlap
  rw [he, ← projectivePatch_source]
  exact mem_chart_source X x

theorem outgoing {c : Chart} {p : X} {x : BlowUp} (he : affine c p = x) :
    chartChange c (pref x) p = pos x := by
  rw [← projectivePatch_change (incoming he),he]
  rfl

abbrev PTang := TangentSpace (M := BlowUp) 𝓘(ℝ,X)

def PchosenInner (g : Tensor) (x : BlowUp) : PTang x →L[ℝ] PTang x →L[ℝ] ℝ :=
  coordinateForm g (pref x) (pos x)

theorem chart_symmL (a x : BlowUp) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt X PTang a).symmL ℝ x =
      (fderiv ℝ (chartChange (pref a) (pref x)) (projectivePatch (pref a) x) : X →L[ℝ] X) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (projectivePatch (pref x) ∘ (projectivePatch (pref a)).symm)
    (range (id : X → X)) (projectivePatch (pref a) x) = _
  rw [range_id, fderivWithin_univ, projectivePatch_symm]
  have he : affine (pref a) (projectivePatch (pref a) x) = x := by
    rw [← projectivePatch_symm]
    exact (projectivePatch (pref a)).left_inv hx
  have ho := incoming he
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(overlap_isOpen _ _).mem_nhds ho] with p hp
  exact projectivePatch_change hp

theorem chart_inner {g : Tensor} (hg : Compatible g)
    (a x : BlowUp) (hx : x ∈ (chartAt X a).source) (v w : X) :
    PchosenInner g x ((trivializationAt X PTang a).symmL ℝ x v)
        ((trivializationAt X PTang a).symmL ℝ x w) =
      coordinateForm g (pref a) (projectivePatch (pref a) x) v w := by
  have he : affine (pref a) (projectivePatch (pref a) x) = x := by
    rw [← projectivePatch_symm]
    exact (projectivePatch (pref a)).left_inv hx
  unfold PchosenInner
  erw [chart_symmL a x hx, coordinateForm_eval, coordinateForm_eval,
    hg.on_overlap (incoming he), outgoing he]
  rfl

abbrev PForms := fun x : BlowUp => PTang x →L[ℝ] PTang x →L[ℝ] ℝ
abbrev PModelForms := X →L[ℝ] X →L[ℝ] ℝ

set_option maxHeartbeats 800000 in
theorem chart_section {g : Tensor} (hg : Compatible g)
    (a x : BlowUp) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt PModelForms PForms a (TotalSpace.mk' PModelForms (E := PForms) x
      (PchosenInner g x))).2 = coordinateForm g (pref a) (projectivePatch (pref a) x) := by
  have hb : x ∈ (trivializationAt X PTang a).baseSet := hx
  ext v w
  change ContinuousLinearMap.inCoordinates X PTang (X →L[ℝ] ℝ)
    (fun x => PTang x →L[ℝ] Bundle.Trivial BlowUp ℝ x) a x a x (PchosenInner g x) v w = _
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simpa using chart_inner hg a x hx v w

set_option maxHeartbeats 800000 in
theorem chosenInner_smooth {g h : Tensor} (hg : IsMetric g h) :
    ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ, PModelForms)) ∞
      (fun x => TotalSpace.mk' PModelForms (E := PForms) x (PchosenInner g x)) := by
  intro a
  rw [contMDiffAt_section]
  have hchart : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (projectivePatch (pref a)) a :=
    contMDiffAt_extChartAt
  have hlocal := (hg.coordinateForm_smooth (pref a)).contMDiff.contMDiffAt.comp a hchart
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt X a).open_source.mem_nhds (mem_chart_source X a)] with x hx
  exact chart_section hg.transition a x hx

/-- A metric in coordinates yields an actual Mathlib smooth Riemannian metric
on the tangent bundle of the quotient. -/
def smoothMetric {g h : Tensor} (hg : IsMetric g h) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X PTang where
  inner := PchosenInner g
  symm x v w := by
    unfold PchosenInner
    erw [coordinateForm_eval, coordinateForm_eval, hg.eval_symm]
  pos x v hv := by
    unfold PchosenInner
    erw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  isVonNBounded x := by
    apply Twisted.Atlas.bounded_inner_unit (coordinateForm g (pref x) (pos x))
    intro v hv
    rw [coordinateForm_eval]
    exact hg.definite _ _ v hv
  contMDiff := chosenInner_smooth hg

theorem affine_derivative (c : Chart) (p : X) :
    mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p =
      (fderiv ℝ (chartChange c (pref (affine c p))) p : X →L[ℝ] X) := by
  have hd : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p :=
    (affine_smooth c p).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd]
  change fderivWithin ℝ (projectivePatch (pref (affine c p)) ∘ affine c)
    (range (id : X → X)) p = _
  rw [range_id, fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  have h := incoming (c:=c) (p:=p) (x:=affine c p) rfl
  filter_upwards [(overlap_isOpen _ _).mem_nhds h] with q hq
  exact projectivePatch_change hq

/-- Pullback of the intrinsic metric by every chart parameterization gives
exactly the original tensor evaluated on arbitrary real tangent vectors. -/
theorem smoothMetric_pullback {g h : Tensor} (hg : IsMetric g h)
    (c : Chart) (p u v : X) :
    (smoothMetric hg).inner (affine c p)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p u)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p v) = eval g c p u v := by
  have he : affine c p = affine c p := rfl
  unfold smoothMetric PchosenInner
  dsimp only
  erw [affine_derivative, coordinateForm_eval, hg.transition.on_overlap (incoming he),
    outgoing he]
  rfl

abbrev PSmoothMetric := Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X PTang

/-- Read the tensor back by differentiating the parameterizations, without a
choice of representative of a tangent vector. -/
def PmetricCoeffs (G : PSmoothMetric) : Tensor :=
  fun c p i j => G.inner (affine c p)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p (e i))
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (affine c) p (e j))

theorem coeffs_eq {g h : Tensor} (hg : IsMetric g h) :
    PmetricCoeffs (smoothMetric hg) = g := by
  funext c p i j
  rw [PmetricCoeffs, smoothMetric_pullback hg]
  simp [eval, e, mul_ite]

end Twisted.Incidence.Metric
end

/-! # The closed sectional-curvature theorem on the quotient
The same metric works at every point. In every applicable chart the
sectional curvature of a tangent plane is the normalized commutator
of iterated covariant derivatives for its unique Levi-Civita symbols.
-/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

theorem positiveSectionalCurvature_leviCivita :
    ∃ G : SmoothMetric,
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (metricCoeffs G) c A) ∧
      ∀ (x : Surface) (u v : Tang x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧ 0 < tangentSectional G x u v ∧
        ∀ (c : Chart) (hx : x ∈ (patch c).source) (A : LC.Symbols),
          LC.LeviCivita (metricCoeffs G) c A →
          tangentSectional G x u v =
            LC.sectional (metricCoeffs G) c A (patch c x)
              (tangentCoordinates hx u) (tangentCoordinates hx v) := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  refine ⟨G, fun c => ⟨_, LC.canonical hg c, fun _ ha => LC.unique hg ha⟩, ?_⟩
  intro x u v huv
  obtain ⟨harea,_,hsec⟩ := h x u v huv
  refine ⟨harea,hsec,?_⟩
  intro c hx A ha
  rw [tangentSectional_in_chart G hg hx, LC.section_eq hg ha]

end Twisted
end

/-!
# Positive sectional curvature on the projective blow-up
This statement uses the tangent spaces and smooth metric of the projective
incidence submanifold. The commutator uses the actual derivatives of the
coefficients recovered from that very metric.
-/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.Metric
open Twisted.Atlas
open scoped ContDiff Manifold
attribute [local instance] blowUp_smooth surface_smooth

/-- Mathlib models a tangent vector by its coordinates in the preferred chart. -/
def riemann (G : PSmoothMetric) (x : BlowUp) (u v w : PTang x) : PTang x :=
  let g := PmetricCoeffs G
  LC.commutator (gammaVec g (inverseField g) (pref x)) (pos x) u v w

theorem in_preferred {g h : Tensor} (hg : IsMetric g h)
    (x : BlowUp) (u v : PTang x) :
    let G := smoothMetric hg
    G.inner x u (riemann G x u v v) /
      (G.inner x u u * G.inner x v v - (G.inner x u v)^2) =
      sectionalAt g h (pref x) (pos x) u v := by
  dsimp only [riemann]
  rw [coeffs_eq, hg.inverse_eq, ← LC.section_eq hg (LC.canonical hg (pref x))]
  unfold LC.sectional areaSquared
  dsimp only [smoothMetric,PchosenInner]
  erw [coordinateForm_eval, coordinateForm_eval, coordinateForm_eval, coordinateForm_eval]

theorem uniform_coefficients :
    ∃ (g : Tensor) (m : ℝ), 0 < m ∧ IsMetric g (inverseField g) ∧
      ∀ (c : Chart) (p u v : X), LinearIndependent ℝ ![u,v] →
        0 < areaSquared g c p u v ∧ m ≤ sectionalAt g (inverseField g) c p u v := by
  obtain ⟨G,hg,h⟩ := Twisted.positiveSectionalCurvature.tangent
  obtain ⟨m,hm⟩ := (tangentValues_compact G hg).exists_isLeast (tangentValues_nonempty G hg)
  have hp : 0 < m := by
    obtain ⟨x,u,v,hi,he⟩ := hm.1
    exact (h x u v hi).2.2.trans_eq he
  refine ⟨metricCoeffs G,m,hp,hg,?_⟩
  intro c p u v hi
  let hf : Frame := ⟨c,p,u,v,minor_of_independent u v hi⟩
  refine ⟨?_,hm.2 (coordinate_mem_tangentValues G hg c p u v hi)⟩
  exact hg.gram_pos hf

theorem positiveSectionalCurvature :
    ∃ (G : PSmoothMetric) (m : ℝ), 0 < m ∧
      IsMetric (PmetricCoeffs G) (inverseField (PmetricCoeffs G)) ∧
      (∀ c : Chart, ∃! A : LC.Symbols, LC.LeviCivita (PmetricCoeffs G) c A) ∧
      ∀ (x : BlowUp) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < G.inner x u u * G.inner x v v - (G.inner x u v)^2 ∧
        0 < G.inner x u (riemann G x u v v) ∧
        m ≤ G.inner x u (riemann G x u v v) /
          (G.inner x u u * G.inner x v v - (G.inner x u v)^2) := by
  obtain ⟨g,m,hm,hg,h⟩ := uniform_coefficients
  refine ⟨smoothMetric hg,m,hm,?_,?_,?_⟩
  · rw [coeffs_eq]
    exact hg
  · rw [coeffs_eq]
    exact fun c => ⟨_, LC.canonical hg c, fun _ ha => LC.unique hg ha⟩
  intro x u v hi
  have H := h (pref x) (pos x) u v hi
  have ha : 0 < (smoothMetric hg).inner x u u * (smoothMetric hg).inner x v v -
      ((smoothMetric hg).inner x u v)^2 := by
    dsimp only [smoothMetric, PchosenInner]
    erw [coordinateForm_eval, coordinateForm_eval, coordinateForm_eval]
    exact H.1
  have hs := H.2.trans_eq (in_preferred hg x u v).symm
  refine ⟨ha,?_,hs⟩
  exact (zero_mul _).symm.trans_lt ((lt_div_iff₀ ha).mp (hm.trans_le hs))

end Twisted.Incidence.Metric
end

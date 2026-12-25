import BlowUpMetric
import TangentConnection
import PositiveSurface

/-!
# Positive sectional curvature on the projective blow-up
This statement uses the tangent spaces and smooth metric of the projective
incidence submanifold. The commutator uses the actual derivatives of the
coefficients recovered from that very metric.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

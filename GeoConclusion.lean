import GeoRadius
import GeoCovariant

/-! Full comparison using the unique metric, torsion-free connection and
actual derivatives of its raised coefficients along the four frame paths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Geo
open Koszul Filter Topology First9

variable {t : ℝ} (ht : regular t) (q : Label)

def nablaTwice (g : Form) (i j l : Idx) : PointVec :=
  deriv (raisedPath t q g i j l) 0 + ∑ m, raised ht q g j l m • raised ht q g i m

def riemann (g : Form) : Components := fun i j k l =>
  lower ht q g (nablaTwice ht q g i j l - nablaTwice ht q g j i l -
    ∑ m, structureCoeff i j m • raised ht q g m l) k

def sectionalValues (g : Form) : Set ℝ :=
  {r | ∃ x y, minors x y ≠ 0 ∧
    r = wedgeSquare x y (riemann ht q g) / area ht q g x y}

theorem riemann_eq (g : Form) (hs : ∀ i j, g i j = g j i) (hg : (atMat ht q g).PosDef) :
    riemann ht q g = curvature ht q g := by
  have he (i j l : Idx) : nablaTwice ht q g i j l = nested ht q g i j l := by
    rw [nablaTwice,(raisedDir_framePath_vec ht q hg.det_pos.ne' i j l).deriv]
    rfl
  funext i j k l
  rw [riemann,he,he]
  exact lower_curvature ht q hs hg.det_pos.ne' i j k l

theorem minimum_geometric (δ : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), let g := roundLine δ s
      (atMat ht q g).PosDef ∧
      (∀ C, IsLeviCivita ht q g C ↔ C = raised ht q g) ∧
      (∀ x y, minors x y ≠ 0 → 0 < area ht q g x y) ∧
      IsLeast (sectionalValues ht q g) (fiberMin ht q g) := by
  filter_upwards [minimum_attained δ ht q,physical_connection ht q δ] with s ha hc
  have hp := ha.1
  have hs (i j : Idx) : roundLine δ s i j = roundLine δ s j i := by
    rw [roundLine_eq]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hp,by rw [roundLine_eq]; exact hc.2.1,
    fun x y => (area_pos_iff ht q _ hp x y).2,?_⟩
  have he : sectionalValues ht q (roundLine δ s) = values ht q (roundLine δ s) := by
    simp only [sectionalValues,riemann_eq ht q _ hs hp,values,area_pos_iff ht q _ hp]
  rw [he,← sectionValues_eq ht q _ hp]
  exact ha.2

theorem geometric_limit (δ : ℝ) :
    Tendsto (fun s => sInf (sectionalValues ht q (roundLine δ s)) / s^2)
      (𝓝[≠] 0) (𝓝 (coefficient δ t q)) := by
  apply (coefficient_limit δ ht q).congr'
  filter_upwards [(minimum_geometric ht q δ).filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs.2.2.2.csInf_eq]
  rfl

/-- Read only the metric, the differentiated connection and the plane infimum. -/
def geometricQ (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun r p => if h : regular r then limUnder (𝓝[≠] (0 : ℝ))
    (fun s => sInf (sectionalValues h p (roundLine δ s)) / s^2) else 0

theorem geometricQ_eq (δ : ℝ) : geometricQ δ = coefficient δ := by
  funext r p
  by_cases h : regular r
  · rw [geometricQ,dif_pos h]
    exact (geometric_limit h p δ).limUnder_eq
  · simp only [geometricQ,coefficient,dif_neg h]

def geometricMean (δ : ℝ) (i : Side) (p : Label) :=
  (∫ a in (0:ℝ)..(2 * Real.pi), moment i (geometricQ δ) (Hopf.spin a p)) / (2 * Real.pi)

theorem geometric_identity {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (p : Label) (i : Side) :
    geometricMean δ i p = gaugeMoment (h₁ δ) p i := by
  rw [geometricMean,geometricQ_eq,← period_identity hδ hd]
  rfl

theorem round_moments :
    Atlas.Variation (h₁ width) ∧
    (∀ t p, regular t → Relabel.cylinder.lin (h₁ width) t p = 0) ∧
    (∀ t (h : regular t) (p : Label),
      Tendsto (fun s => sInf (sectionalValues h p (roundLine width s)) / s^2)
        (𝓝[≠] 0) (𝓝 (geometricQ width t p))) ∧
    (∃ C, OpenRadial (geometricQ width) C) ∧
    (∀ p i, geometricMean width i p = gaugeMoment (h₁ width) p i) ∧
    (∀ p, special p → 1/2 < geometricMean width .minus p ∧ 1/2 < geometricMean width .plus p) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ p,
      (|roundClairaut p| ≤ 2*r ∨ 1-2*r ≤ |roundClairaut p|) →
        ∀ i, 1/2 < geometricMean width i p := by
  refine ⟨first_variation,first_kernel,?_,?_,geometric_identity width_spec.1 width_spec.2.1,?_,?_⟩
  · rw [geometricQ_eq]
    exact fun _ h p => geometric_limit h p width
  · rw [geometricQ_eq]
    exact base_bound
  · simp only [geometricMean,geometricQ_eq]
    exact both_means
  · simp only [geometricMean,geometricQ_eq]
    exact open_levels

end Twisted.Geo
end

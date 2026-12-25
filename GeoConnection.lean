import GeoKoszulGamma
import GeoDefinite

/-!
# The Levi-Civita connection of the regular cylinder metric

The two Koszul identities use only skew symmetry of the bracket.
For the spin frame we raise the covectors using the actual inverse
metric and recover the first-kind curvature from metric compatibility.
No differentiation of a pointwise inverse across a singularity is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Geo.Koszul
open Filter Topology

/-- Twice the lower connection, allowing any skew bracket pairing. -/
def symbols (B : Vec → Form) (g : Form) (i j : Idx) : Vec := fun k =>
  dir i (g j k) + dir j (g i k) - dir k (g i j) -
  B (g i) j k + B (g j) k i + B (g k) i j

theorem symbols_metric {B : Vec → Form} (hB : ∀ v i j, B v i j = -B v j i)
    {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    symbols B g i j k + symbols B g i k j = 2 * dir i (g j k) := by
  unfold symbols
  rw [hg k j,hB (g i) k j,hB (g j) k i,hB (g k) j i,two_mul]
  abel

theorem symbols_torsion {B : Vec → Form} (hB : ∀ v i j, B v i j = -B v j i)
    {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    symbols B g i j k - symbols B g j i k = 2 * B (g k) i j := by
  unfold symbols
  rw [hg j i,hB (g i) j k,hB (g j) k i,hB (g k) j i,two_mul]
  abel

theorem bracket_skew (u : Vec) (i j : Idx) : bracket u i j = -bracket u j i := by
  fin_cases i <;> fin_cases j <;> simp [bracket]

theorem gamma_metric_compat {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    gamma g i j k + gamma g i k j = 2 * dir i (g j k) :=
  symbols_metric bracket_skew hg i j k

theorem gamma_torsion_free {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    gamma g i j k - gamma g j i k = 2 * bracket (g k) i j :=
  symbols_torsion bracket_skew hg i j k

abbrev PointVec := Idx → ℝ

/-- Structure coefficients of the unnormalized T,K,I,J frame. -/
def structureCoeff : Idx → Idx → PointVec :=
  ![![0,0,0,0],![0,0,![0,0,0,2],![0,0,-2,0]],
    ![0,![0,0,0,-2],0,![0,2,0,0]],![0,![0,0,2,0],![0,-2,0,0],0]]

variable {t : ℝ} (ht : regular t) (q : Label)

theorem bracket_eval (u : Vec) (i j : Idx) :
    atR ht q (bracket u i j) = ∑ m, atR ht q (u m) * structureCoeff i j m := by
  fin_cases i <;> fin_cases j <;> simp [bracket,structureCoeff,Fin.sum_univ_four,mul_comm]

/-- The lower symbols as regular scalar fields. -/
def first (g : Form) (i j : Idx) : Vec := fun k => scalar (1/2) * gamma g i j k

/-- Components in the moving frame of the covariant derivative of eⱼ in direction eᵢ. -/
def raised (g : Form) (i j : Idx) : PointVec :=
  (atMat ht q g)⁻¹.mulVec (fun k => atR ht q (first g i j k))

def lower (g : Form) (v : PointVec) := (atMat ht q g).mulVec v

def metricPair (g : Form) (u v : PointVec) := dotProduct (lower ht q g u) v

theorem first_at (g : Form) (i j k : Idx) :
    atR ht q (first g i j k) = atR ht q (gamma g i j k) / 2 := by
  rw [first,map_mul,scalar_at]
  ring

theorem lower_raised {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k : Idx) :
    lower ht q g (raised ht q g i j) k = atR ht q (first g i j k) := by
  unfold lower raised
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]


theorem lower_injective {g : Form} (hd : (atMat ht q g).det ≠ 0) :
    Function.Injective (lower ht q g) := by
  intro x y h
  have he := congrArg (fun v => ((atMat ht q g)⁻¹).mulVec v) h
  simpa only [lower,Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec] using he

theorem raised_metric {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j k : Idx) :
    lower ht q g (raised ht q g i j) k + lower ht q g (raised ht q g i k) j =
      atR ht q (dir i (g j k)) := by
  rw [lower_raised ht q hd,lower_raised ht q hd,first_at,first_at,
    ← add_div,← map_add,gamma_metric_compat hg,map_mul,at_two]
  ring

theorem raised_torsion {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j : Idx) :
    raised ht q g i j - raised ht q g j i = structureCoeff i j := by
  apply lower_injective ht q hd
  rw [show lower ht q g (raised ht q g i j - raised ht q g j i) =
      lower ht q g (raised ht q g i j) - lower ht q g (raised ht q g j i)
      from Matrix.mulVec_sub _ _ _]
  funext k
  rw [Pi.sub_apply,lower_raised ht q hd,lower_raised ht q hd,first_at,first_at,
    ← sub_div,← map_sub,gamma_torsion_free hg,map_mul,at_two,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),bracket_eval]
  rfl


theorem raised_pair {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    metricPair ht q g (raised ht q g i j) (raised ht q g k l) =
      pair ht q g (gamma g i j) (gamma g k l) / 4 := by
  unfold metricPair dotProduct pair
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [lower_raised ht q hd, first_at]
  simp only [raised,Matrix.mulVec,dotProduct,first_at,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem first_deriv (g : Form) (i j l k : Idx) :
    atR ht q (dir i (first g j l k)) = atR ht q (dir i (gamma g j l k)) / 2 := by
  fin_cases i <;> simp [dir,first] <;> ring

theorem bracket_first {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    (∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k) =
      atR ht q (bracket (fun m => gamma g m l k) i j) / 2 := by
  rw [bracket_eval,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [lower_raised ht q hd, first_at]
  ring

/-- The first-kind curvature formula. Differentiating a lowered connection
    coefficient costs the pairing with the derivative of the last basis vector. -/
def firstCurvature (g : Form) (i j k l : Idx) : ℝ :=
  atR ht q (dir i (first g j l k)) - atR ht q (dir j (first g i l k)) -
    (∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k) -
    metricPair ht q g (raised ht q g j l) (raised ht q g i k) +
    metricPair ht q g (raised ht q g i l) (raised ht q g j k)

theorem firstCurvature_eq {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    firstCurvature ht q g i j k l = curvature ht q g i j k l := by
  rw [firstCurvature,first_deriv,first_deriv,bracket_first ht q hd,
    raised_pair ht q hd,raised_pair ht q hd,curvature,linear,map_sub,map_sub]
  ring


end Twisted.Geo.Koszul
end

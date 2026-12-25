import FamPassSamples

/-! Column convergence from the coframe, in cylinder coordinates. The coframe
has ordered components dt, f₁·i, f₂·j, k. The component array is transposed
when used as a matrix on coordinate columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Pass
open Weighted Geo Geo.Koszul PolarCalculation Filter Topology

def roundCoframe (t : ℝ) (i : Idx) : PointVec :=
  ![(unitFrame i).dt, f₁ t * (unitFrame i).i, f₂ t * (unitFrame i).j, (unitFrame i).k]

def coMatrix (C : Idx → PointVec) : Matrix Idx Idx ℝ := Matrix.of fun j i => C i j

def invColumn (C : Idx → PointVec) (v : PointVec) : PointVec :=
  ((coMatrix C)⁻¹).mulVec v

def slopeCols (C : Idx → PointVec) (v : schurSpace) : Columns :=
  ((invColumn C ![1,0,0,0],invColumn C ![0,0,0,1]),
   (invColumn C ![0,-v.val 2,v.val 1,0],invColumn C ![0,v.val 0,v.val 4,0]))

def roundInverse (t : ℝ) : Matrix Idx Idx ℝ :=
  !![1,0,0,0; 0,0,0,1; 0,(f₁ t)⁻¹,0,0; 0,0,(f₂ t)⁻¹,0]

variable {t : ℝ} (ht : regular t)

include ht in
theorem round_product : coMatrix (roundCoframe t) * roundInverse t = 1 := by
  have h := (f₁_pos ht).ne'
  have g := (f₂_pos ht).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,coMatrix,roundInverse,roundCoframe,
      unitFrame,h,g]

include ht in
theorem round_det : (coMatrix (roundCoframe t)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (round_product ht)

include ht in
theorem inv_round (v : PointVec) :
    invColumn (roundCoframe t) v = ![v 0,v 3,v 1 / f₁ t,v 2 / f₂ t] := by
  have he : (coMatrix (roundCoframe t))⁻¹ = roundInverse t := by
    have h := Matrix.nonsing_inv_mul (coMatrix (roundCoframe t)) (isUnit_iff_ne_zero.mpr (round_det ht))
    calc
      _ = (coMatrix (roundCoframe t))⁻¹ * (coMatrix (roundCoframe t) * roundInverse t) :=
        by rw [round_product ht,mul_one]
      _ = _ := by rw [← mul_assoc,h,one_mul]
  rw [invColumn,he]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,roundInverse,div_eq_mul_inv,mul_comm]

include ht in
theorem cols_round (v : schurSpace) :
    slopeCols (roundCoframe t) v = refCols t v := by
  simp [slopeCols,refCols,inv_round ht]

theorem column_spec {C : Idx → PointVec} (hd : (coMatrix C).det ≠ 0) (v : PointVec) :
    (coMatrix C).mulVec (invColumn C v) = v := by
  rw [invColumn,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

variable {I : Type*} {l : Filter I} {C : I → Idx → PointVec}
    (hc : ∀ i, Tendsto (fun z => C z i) l (𝓝 (roundCoframe t i)))

include ht hc in
theorem column_limit (v : PointVec) :
    Tendsto (fun z => invColumn (C z) v) l (𝓝 (invColumn (roundCoframe t) v)) := by
  have h : Tendsto C l (𝓝 (roundCoframe t)) := tendsto_pi_nhds.mpr hc
  have hg (i j : Idx) : ContDiffAt ℝ 0 (fun c => coMatrix c i j) (roundCoframe t) := by
    simp only [coMatrix,Matrix.of_apply]
    fun_prop
  apply tendsto_pi_nhds.mpr
  intro i
  unfold invColumn Matrix.mulVec dotProduct
  apply tendsto_finset_sum
  intro j _
  have ha := (Atlas.inverse_contDiffAt (M:=coMatrix) hg (round_det ht) i j).continuousAt
  exact (ha.tendsto.comp h).mul_const _

include ht hc in
theorem columns_limit (v : schurSpace) :
    Tendsto (fun z => slopeCols (C z) v) l (𝓝 (refCols t v)) := by
  rw [← cols_round ht]
  have h := column_limit ht hc
  exact ((h _).prodMk_nhds (h _)).prodMk_nhds ((h _).prodMk_nhds (h _))

include ht hc in
theorem columns_regular : ∀ᶠ z in l, (coMatrix (C z)).det ≠ 0 := by
  have h : Tendsto C l (𝓝 (roundCoframe t)) := tendsto_pi_nhds.mpr hc
  have hd : Continuous (fun c => (coMatrix c).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp (continuous_apply j)
  exact ((hd.tendsto _).comp h).eventually (isOpen_ne.mem_nhds (round_det ht))

end Twisted.Pass
end

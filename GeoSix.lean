import GeoWedge

/-! Exterior coordinates for arbitrary two-planes and the induced area form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Geo.Koszul
open PolarCalculation

abbrev Six := Fin 6 → ℝ

def minors (x y : Idx → ℝ) : Six :=
  ![minor x y 0 1, minor x y 0 2, minor x y 0 3, minor x y 2 1, minor x y 3 1, minor x y 2 3]

theorem plucker (x y : Idx → ℝ) :
    let z := minors x y
    z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0 := by
  simp [minors,minor]
  ring

def sixEval (z : Six) (A : Idx → Idx → ℝ) : ℝ :=
  z 0 * A 0 1 + z 1 * A 0 2 + z 2 * A 0 3 +
    z 3 * A 2 1 + z 4 * A 3 1 + z 5 * A 2 3

def sixSquare (z : Six) (A : Components) : ℝ :=
  sixEval z fun i j => sixEval z (A i j)

theorem wedgeSquare_eq (x y : Idx → ℝ) (A : Components) :
    wedgeSquare x y A = sixSquare (minors x y) A := rfl

def gramCurv (g : Matrix Idx Idx ℝ) : Components :=
  fun i j k l => g i k * g j l - g i l * g j k

/-- Contract a decomposable two-form against the six signed minors. -/
theorem sixEval_decomposable (x y a b : Idx → ℝ) :
    sixEval (minors x y) (fun i j => a i * b j - a j * b i) =
      (∑ i, a i * x i) * (∑ j, b j * y j) - (∑ i, a i * y i) * (∑ j, b j * x j) := by
  simp [sixEval,minors,minor,Fin.sum_univ_four]
  ring

private def evalRow (g : Matrix Idx Idx ℝ) (x : Idx → ℝ) (i : Idx) : ℝ :=
  ∑ j, g i j * x j

private theorem evalGram (g : Matrix Idx Idx ℝ) (x y : Idx → ℝ) (i j : Idx) :
    sixEval (minors x y) (gramCurv g i j) =
      evalRow g x i * evalRow g y j - evalRow g x j * evalRow g y i := by
  rw [mul_comm (evalRow g x j)]
  exact sixEval_decomposable x y (g i) (g j)

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem evalRow_sum (g : Form) (x y : Idx → ℝ) :
    ∑ i, evalRow (atMat ht q g) y i * x i = graphPair ht q g x y := by
  simp only [evalRow,graphPair,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sixSquare_gram (g : Form) (x y : Idx → ℝ) :
    sixSquare (minors x y) (gramCurv (atMat ht q g)) =
      graphPair ht q g x x * graphPair ht q g y y -
        graphPair ht q g x y * graphPair ht q g y x := by
  simp only [sixSquare,evalGram,sixEval_decomposable,evalRow_sum]
  ring

end Twisted.Geo.Koszul
end

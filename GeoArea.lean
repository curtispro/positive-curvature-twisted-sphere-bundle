import GeoPlanes
import GeoDefinite

/-! Positive Gram determinant is equivalent to a nonzero exterior product.
We use the orthogonal component multiplied by the squared norm of x, so
the argument needs no division. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Geo.Koszul

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem pair_dot (g : Form) (x y : Idx → ℝ) :
    graphPair ht q g x y = dotProduct x ((atMat ht q g).mulVec y) := by
  simp only [graphPair,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_pos (g : Form) (hg : (atMat ht q g).PosDef)
    (x : Idx → ℝ) (hx : x ≠ 0) : 0 < graphPair ht q g x x := by
  rw [pair_dot]
  simpa only [star_trivial] using hg.2 x hx

private theorem minors_sub (x y : Idx → ℝ) (a b : ℝ) :
    minors x (a • y - b • x) = a • minors x y := by
  funext i
  fin_cases i <;> simp [minors,minor] <;> ring

private theorem pair_project (g : Form) (x y : Idx → ℝ) :
    let z := graphPair ht q g x x • y - graphPair ht q g x y • x
    graphPair ht q g z z = graphPair ht q g x x * area ht q g x y := by
  simp only [area,pair_dot,Matrix.mulVec_sub,Matrix.mulVec_smul,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem area_pos_iff (g : Form) (hg : (atMat ht q g).PosDef) (x y : Idx → ℝ) :
    0 < area ht q g x y ↔ minors x y ≠ 0 := by
  constructor
  · intro hp hz
    rw [area,← sixSquare_gram,hz] at hp
    simp [sixSquare,sixEval] at hp
  · intro hm
    have hx : x ≠ 0 := by
      rintro rfl
      apply hm
      funext i
      fin_cases i <;> simp [minors,minor]
    have ha := pair_pos ht q g hg x hx
    let z := graphPair ht q g x x • y - graphPair ht q g x y • x
    have hz : z ≠ 0 := by
      intro hz
      have hh : minors x z ≠ 0 := by
        rw [show z = _ from rfl,minors_sub]
        exact smul_ne_zero ha.ne' hm
      apply hh
      rw [hz]
      funext i
      fin_cases i <;> simp [minors,minor]
    have hp := pair_pos ht q g hg z hz
    rw [show graphPair ht q g z z = _ from pair_project ht q g x y] at hp
    exact pos_of_mul_pos_right hp ha.le

end Twisted.Geo.Koszul
end

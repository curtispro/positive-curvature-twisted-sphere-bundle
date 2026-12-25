import FamCollarBand

/-! Two linear coframes in T,K,I,J coordinates. On the right the inward
normal reverses sign and the collapsing and noncollapsing axes exchange. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation PureTrace
variable {t ε r : ℝ} (ht : regular t) (q : Label)

def leftFrame (a b : ℝ) : V →ₗ[ℝ] V where
  toFun x := ![x 0,a*x 2,b*x 3,x 1]
  map_add' := by intro x y; funext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intro c x; funext i; fin_cases i <;> simp [mul_left_comm]

def rightFrame (a b : ℝ) : V →ₗ[ℝ] V where
  toFun x := ![-x 0,b*x 3,a*x 2,-x 1]
  map_add' := by intro x y; funext i; fin_cases i <;> simp [mul_add,add_comm]
  map_smul' := by intro c x; funext i; fin_cases i <;> simp [mul_left_comm]

theorem left_pair (u v : Radius) (x y : V) :
    dot (leftFrame (u.val t) (v.val t) x) (leftFrame (u.val t) (v.val t) y) =
      graphPair ht q (metric u v) x y := by
  simp [dot,leftFrame,graphPair,Fin.sum_univ_four,atMat,metric]
  ring

theorem right_pair (u v : Radius) (x y : V) :
    dot (rightFrame (u.val t) (v.val t) x) (rightFrame (u.val t) (v.val t) y) =
      graphPair ht q (metric u v) x y := by
  simp [dot,rightFrame,graphPair,Fin.sum_univ_four,atMat,metric]
  ring

def projected (L : V →ₗ[ℝ] V) (x y : V) :=
  Weighted.transverse (Weighted.wedge (L x) (L y))

theorem left_wedge (a b : ℝ) (x y : V) :
    projected (leftFrame a b) x y = transverse a b (minors x y) := by
  funext i
  fin_cases i <;> simp [projected,leftFrame,Weighted.transverse,Weighted.wedge,transverse,
    normalMinor,baseMinor,minors,minor] <;> ring

theorem right_wedge (a b : ℝ) (x y : V) (B : ScaledBlocks.Blocks) :
    B.value (projected (rightFrame a b) x y) = B.value (flip (transverse a b (minors x y))) := by
  have he : projected (rightFrame a b) x y =
      let z := transverse a b (minors x y)
      ![-z 4,z 2,z 1,-z 3,-z 0] := by
    funext i
    fin_cases i <;> simp [projected,rightFrame,Weighted.transverse,Weighted.wedge,transverse,
      normalMinor,baseMinor,minors,minor] <;> ring
  rw [he]
  simp [ScaledBlocks.Blocks.value,flip]

theorem left_curvature (hε : 0 < ε) (hr : 0 < r) (hrx : r < reflected t) (x y : V) :
    wedgeSquare x y (riemann ht q (diagonal hε hr)) =
      (blocks ε r t).value (projected (leftFrame (left ε r t) (right ε r t)) x y) := by
  rw [sectional_formula,full_left hε hr ht hrx,left_wedge]

theorem right_curvature (hε : 0 < ε) (hr : 0 < r) (hrx : r < t) (x y : V) :
    wedgeSquare x y (riemann ht q (diagonal hε hr)) =
      (blocks ε r (reflected t)).value
        (projected (rightFrame (left ε r t) (right ε r t)) x y) := by
  rw [sectional_formula,full_reflection,full_left hε hr (reflected_regular ht)
    (by rw [reflect_twice]; exact hrx),right_wedge]

end Twisted.FamCollar
end

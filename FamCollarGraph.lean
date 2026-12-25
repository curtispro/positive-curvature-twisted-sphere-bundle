import FamCollarSection

/-! Exact graph formulas in orthonormal tilt coordinates, including the
normal determinant term which contributes in degree four. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.FamCollar
open Geo Geo.Koszul
variable {t ε r : ℝ} (ht : regular t) (q : Label)

abbrev Tilt := Fin 4 → ℝ

def graphX (u v s : ℝ) (w : Tilt) : Idx → ℝ := ![1,0,s*w 0/u,s*w 1/v]
def graphY (u v s : ℝ) (w : Tilt) : Idx → ℝ := ![0,1,s*w 2/u,s*w 3/v]
def tiltSq (w : Tilt) := (w 0)^2+(w 1)^2+(w 2)^2+(w 3)^2
def tiltDet (w : Tilt) := w 0*w 3-w 1*w 2
def tiltVec (w : Tilt) : ScaledBlocks.Vec := ![w 2,w 1,-w 0,0,w 3]
def tiltForm (ε r t : ℝ) (w : Tilt) := (full ε r t).value (tiltVec w)

theorem tilt_ne {w : Tilt} (hw : w ≠ 0) : tiltVec w ≠ 0 := by
  intro h
  have h₀ : w 0 = 0 := neg_eq_zero.mp (congrFun h 2)
  have h₁ : w 1 = 0 := congrFun h 1
  have h₂ : w 2 = 0 := congrFun h 0
  have h₃ : w 3 = 0 := congrFun h 4
  apply hw
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃]

theorem graph_area (u v : Radius) (s : ℝ) (w : Tilt) :
    area ht q (metric u v) (graphX (u.val t) (v.val t) s w) (graphY (u.val t) (v.val t) s w) =
      1+s^2*tiltSq w+s^4*(tiltDet w)^2 := by
  have hu := u.pos ht
  have hv := v.pos ht
  simp [area,graphPair,Fin.sum_univ_four,atMat,metric,graphX,graphY,tiltSq,tiltDet]
  field_simp
  ring

theorem graph_numerator {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (B : ScaledBlocks.Blocks) (s : ℝ) (w : Tilt) :
    B.value (transverse u v (minors (graphX u v s w) (graphY u v s w))) =
      s^2*(B.value (tiltVec w)+s^2*B.A₃*(tiltDet w)^2) := by
  simp [ScaledBlocks.Blocks.value,ScaledBlocks.form,transverse,minors,minor,graphX,graphY,
    tiltVec,tiltDet]
  field_simp

def graphSec (hε : 0 < ε) (hr : 0 < r) (w : Tilt) (s : ℝ) :=
  sec ht q (diagonal hε hr)
    (graphX (left ε r t) (right ε r t) s w) (graphY (left ε r t) (right ε r t) s w)

def normalRatio (ε r t : ℝ) (w : Tilt) (s : ℝ) :=
  (tiltForm ε r t w+s^2*(full ε r t).A₃*(tiltDet w)^2) /
    (1+s^2*tiltSq w+s^4*(tiltDet w)^2)

theorem graph_identity (hε : 0 < ε) (hr : 0 < r) (w : Tilt) (s : ℝ) :
    graphSec ht q hε hr w s = s^2 * normalRatio ε r t w s := by
  have hp := lengths hε hr ht
  have ha := graph_area ht q (leftRadius hε hr) (rightRadius hε hr) s w
  rw [graphSec,sec,sectional_formula,graph_numerator hp.1 hp.2.1]
  unfold normalRatio tiltForm
  rw [← mul_div_assoc]
  exact congrArg (fun d => s^2 * ((full ε r t).value (tiltVec w) +
    s^2*(full ε r t).A₃*(tiltDet w)^2) / d) ha

end Twisted.FamCollar
end

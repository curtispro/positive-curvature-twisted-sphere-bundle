import GeoSix

/-! Subtract a varying four-form and rescale the single flat coordinate.
The subtraction vanishes identically on every decomposable bivector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

def flatScale (s : ℝ) (z : Six) : Six := ![s*z 0,z 1,z 2,z 3,z 4,z 5]
def restScale (s : ℝ) (z : Six) : Six := ![z 0,s*z 1,s*z 2,s*z 3,s*z 4,s*z 5]

def adjust (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (z : Six) : ℝ :=
  H * z 0 ^ 2 + 2 * z 0 * (g₁*z 3 + g₂*z 4 - e₁*z 1 - e₂*z 2) +
  sixSquare (flatScale 0 z) A -
  (A 0 1 2 3 + A 2 3 0 1) * (z 1 * z 4 - z 2 * z 3) -
  c * sixSquare (restScale s z) B

theorem adjust_hom (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (u : ℝ) (z : Six) :
    adjust s H e₁ e₂ g₁ g₂ c A B (u • z) = u^2 * adjust s H e₁ e₂ g₁ g₂ c A B z := by
  simp [adjust,sixSquare,sixEval,flatScale,restScale]
  ring

def scaledForm {t : ℝ} (ht : regular t) (q : Label) (v : Form) (c s : ℝ) (z : Six) :=
  adjust s (flatProfile ht q v s) (rowProfile ht q v 2 0 s) (rowProfile ht q v 3 0 s)
    (rowProfile ht q v 2 1 s) (rowProfile ht q v 3 1 s) c (curvature ht q (family v s))
    (gramCurv (atMat ht q (family v s))) z

theorem adjust_eq (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (z : Six)
    (hp : z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0)
    (h : A 0 1 0 1 = s^2*H)
    (x : A 0 1 0 2 = -(s*e₁)) (y : A 0 1 0 3 = -(s*e₂))
    (a : A 0 1 2 1 = s*g₁) (b : A 0 1 3 1 = s*g₂)
    (h₁ : A 0 2 0 1 = A 0 1 0 2) (h₂ : A 0 3 0 1 = A 0 1 0 3)
    (h₃ : A 2 1 0 1 = A 0 1 2 1) (h₄ : A 3 1 0 1 = A 0 1 3 1) :
    adjust s H e₁ e₂ g₁ g₂ c A B (flatScale s z) =
      sixSquare z A - c * s^2 * sixSquare z B := by
  simp [adjust,sixSquare,sixEval,flatScale,restScale,h₁,h₂,h₃,h₄,h,x,y,a,b]
  linear_combination -(A 0 1 2 3 + A 2 3 0 1) * hp

end Twisted.Geo.Koszul
end

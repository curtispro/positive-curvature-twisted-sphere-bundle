import GeoOps
import GeoAverage
import GeoMinimum

/-! Curvature data of a variation in the nonunit frame T,K,I,J. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo
open PolarCalculation

structure Slice where
  h : R
  k : R
  x : R
  y : R
  i : R
  j : R

/-- Twice the first variations of the three lower Christoffel symbols in each
    of the two normal directions. The mixed tangent entry vanishes. -/
def aa (z : Slice) := 2 * D z.x - L z.h
def ab (z : Slice) := 2 * D z.y - M z.h
def ba (z : Slice) := D z.i + U z.x - 2*z.y
def bb (z : Slice) := D z.j + U z.y + 2*z.x
def ca (z : Slice) := 2 * U z.i - 4*z.j - L z.k
def cb (z : Slice) := 2 * U z.j + 4*z.i - M z.k

def intrinsic (z : Slice) :=
  (U z.h)^2 + (D z.k)^2 + D z.h * D z.k + U z.h * U z.k

def physical (δ : ℝ) : Slice :=
  ⟨liftR tt_regular, liftR kk_regular, liftR First9.ti_regular,
    liftR First9.tj_regular, liftR (First9.ki_regular δ), liftR (First9.kj_regular δ)⟩

def bare (w v : R) : Slice := ⟨0,0,0,0,w,v⟩

def areaTerm {t : ℝ} (ht : regular t) (q : Label) (z : Slice) : ℝ :=
  let F := atR ht q
  (F (intrinsic z) + (F (ba z)^2 - F (aa z) * F (ca z)) / f₁ t ^ 2 +
    (F (bb z)^2 - F (ab z) * F (cb z)) / f₂ t ^ 2) / 4

def rowA {t : ℝ} (ht : regular t) (q : Label) (v w y : R) : ℝ :=
  let F := atR ht q
  (F (D w) - rate₁ t * F w - F (U v)) / (2*f₁ t) + lam₃ t * F y / (2*f₂ t)

def rowB {t : ℝ} (ht : regular t) (q : Label) (v w y : R) : ℝ :=
  let F := atR ht q
  (F (D w) - rate₂ t * F w - F (U v)) / (2*f₂ t) - lam₃ t * F y / (2*f₁ t)

def E1 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowA ht q (aa z) (ba z) (ab z)
def E2 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowB ht q (ab z) (bb z) (aa z)
def G1 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowA ht q (ba z) (ca z) (bb z)
def G2 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowB ht q (bb z) (cb z) (ba z)

def reduced {t : ℝ} (ht : regular t) (q : Label) (z : Slice) :=
  graphMin t (areaTerm ht q z) (E1 ht q z) (E2 ht q z) (G1 ht q z) (G2 ht q z)

end Twisted.Geo
end

import FamRayMatrix
import FamPassKoszul
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Twisted.Inward
open Atlas Atlas.Moving Filter Topology
open Metric10.CoreRow (lead tail)
open scoped ContDiff

structure Point where
  F : ℝ
  F₁ : ℝ
  F₂ : ℝ
  b : ℝ
  b₁ : ℝ
  b₂ : ℝ
  o : Angular
  m₁ : ℝ
  m₂ : ℝ

namespace Point
variable (a : Point)

def bracket (k H m : ℝ) (i j l : I4) :=
  (![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
     ![![0,0,0,0],![0,0,0,0],![0,0,0,k],![0,0,-k,0]],
     ![![0,0,0,0],![0,0,0,-k],![0,0,0,0],![0,H,m,0]],
     ![![0,0,0,0],![0,0,k,0],![0,-H,-m,0],![0,0,0,0]]] i j l : ℝ)

def B := bracket (a.o 3) (a.o 0) (a.o 6)
def dB (r : I4) :=
  bracket (![0,a.o 4,a.o 5,-a.o 3*a.o 6] r)
    (![0,0,a.o 1,a.o 2] r)
    (![0,a.m₁,a.m₂,a.o 0*(a.o 3-2)-(a.o 6)^2] r)

def g : I4 → ℝ := ![1,a.F,a.b,1]
def dg (r : I4) : I4 → ℝ :=
  if r = 0 then ![0,a.F₁,a.b₁,0] else 0
def ddg (r s : I4) : I4 → ℝ :=
  if r = 0 ∧ s = 0 then ![0,a.F₂,a.b₂,0] else 0

def sym (i j k : I4) :=
  ((if j = k then a.dg i j else 0) + (if i = k then a.dg j i else 0) -
   (if i = j then a.dg k i else 0) - a.B j k i * a.g i +
    a.B k i j * a.g j + a.B i j k * a.g k) / 2

def dProd (r i j k : I4) := a.dB r i j k * a.g k + a.B i j k * a.dg r k

def dsym (r i j k : I4) :=
  ((if j = k then a.ddg r i j else 0) + (if i = k then a.ddg r j i else 0) -
   (if i = j then a.ddg r k i else 0) - a.dProd r j k i +
    a.dProd r k i j + a.dProd r i j k) / 2

def cov (i j k l : I4) :=
  a.dsym i j l k - a.dsym j i l k -
    (∑ r, a.B i j r * a.sym r l k) -
    (∑ r, a.sym j l r * a.sym i k r / a.g r) +
    (∑ r, a.sym i l r * a.sym j k r / a.g r)

def raw (i j : Weighted.Six) := a.cov (lead i) (tail i) (lead j) (tail j)

def table := grid
  (-(2*a.F*a.F₂ - a.F₁^2)/(4*a.F))
  (3*a.F₁*a.o 0/4 - a.F*a.b₁*a.o 0/(2*a.b) + a.b₁*a.o 3/(2*a.b)
    - a.F₁*(a.b-1)*a.o 3/(4*a.F))
  ((-3*a.F*(a.o 0)^2 + 2*(1-a.b)*a.o 0*a.o 3+8*a.b*a.o 0+
    (a.b-1)^2*(a.o 3)^2/a.F)/4)
  ((a.F*a.o 2-(a.b-1)*a.o 3*a.o 6)/2)
  (-(a.F*a.o 1+(a.b-1)*a.o 5)/2)
  (a.b₁*a.o 6/2)
  ((a.F^2*(a.o 0)^2+2*a.F*(a.b-1)*a.o 0*a.o 3+
    (1-a.b)*(3*a.b+1)*(a.o 3)^2)/(4*a.b))
  (a.o 4*(a.b-1)/2)
  ((-a.F*a.b₁*a.o 0+(3*a.b+1)*a.b₁*a.o 3+2*(a.F₁/a.F)*a.b*(1-a.b)*a.o 3)/(4*a.b))
  ((a.F^2*(a.o 0)^2+2*a.F*(1-a.b)*a.o 0*a.o 3 - a.F₁*a.b₁ -
    (1-a.b)*(a.b+3)*(a.o 3)^2)/4)
  (-(2*a.b*a.b₂-a.b₁^2)/(4*a.b))

def shifted (i j : Fin 5) := a.raw i.castSucc j.castSucc -
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) then a.raw 3 5 else 0

end Point
end Twisted.Inward
end

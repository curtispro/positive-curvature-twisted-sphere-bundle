import GeoFrame

/-! Gauge changes of a flat leaf. All expressions are in the ring of
    smooth fields restricted to the open cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open PolarCalculation

structure Change where
  a : R
  b : R
  c : R
  d : R
  P : R
  Q : R
  w : R
  v : R
  slope : D b = -U a
  pconst : U P = 0
  qconst : U Q = 0

namespace Change
variable (h : Change)
def m := U h.c - 2*h.d
def n := U h.d + 2*h.c
def s := h.P + h.Q - 1

def raw : Slice :=
  ⟨2*D h.a, 2*U h.b, L h.a + h.P*D h.c, M h.a + h.Q*D h.d,
    h.w + (L h.b + h.P*h.m + 2*h.d), h.v + (M h.b + h.Q*h.n - 2*h.c)⟩
def gauged := bare h.w h.v

def flow (f : R) := h.a * D f + h.b * U f + h.c * L f + h.d * M f

def llKK := h.flow h.raw.k + 2 * h.m * (h.raw.i + h.w) +
    2 * h.n * (h.raw.j + h.v) + 2 * U h.b * h.raw.k
def llTT := h.flow h.raw.h + 2 * (D h.a * h.raw.h + D h.c * h.raw.x + D h.d * h.raw.y)
def llTK := D h.b * h.raw.k + D h.c * (h.raw.i + h.w) + D h.d * (h.raw.j + h.v) +
    U h.a * h.raw.h + h.m * h.raw.x + h.n * h.raw.y

def twiceL := 2 * U (D h.llTK) - D (D h.llKK) - U (U h.llTT)

def a1 := 2*h.P*D (D h.c) + 2*D h.P*D h.c
def a2 := 2*h.Q*D (D h.d) + 2*D h.Q*D h.d
def b1 := D h.P*h.m + 2*h.P*U (D h.c) - 2*h.s*D h.d
def b2 := D h.Q*h.n + 2*h.Q*U (D h.d) + 2*h.s*D h.c
def c1 := 2*h.P*U h.m + 4*(1-h.Q)*h.n
def c2 := 2*h.Q*U h.n - 4*(1-h.P)*h.m

set_option linter.unusedSimpArgs false
theorem aa_eq : aa h.raw = aa h.gauged + h.a1 := by
  simp only [aa,raw,gauged,bare,a1,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring

theorem ab_eq : ab h.raw = ab h.gauged + h.a2 := by
  simp only [ab,raw,gauged,bare,a2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring

theorem ba_eq : ba h.raw = ba h.gauged + h.b1 := by
  simp only [ba,raw,gauged,bare,b1,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring

theorem bb_eq : bb h.raw = bb h.gauged + h.b2 := by
  simp only [bb,raw,gauged,bare,b2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring

theorem ca_eq : ca h.raw = ca h.gauged + h.c1 := by
  simp only [ca,raw,gauged,bare,c1,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring

theorem cb_eq : cb h.raw = cb h.gauged + h.c2 := by
  simp only [cb,raw,gauged,bare,c2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  ring
theorem UDP : U (D h.P) = 0 := by rw [← D_U,h.pconst,D_zero]
theorem UDQ : U (D h.Q) = 0 := by rw [← D_U,h.qconst,D_zero]

def za (v w y : R) :=
  2*h.P*h.Q*(D w - U v) - h.Q*D h.P*w + 2*h.P*h.s*y

def zb (v w y : R) :=
  2*h.P*h.Q*(D w - U v) - h.P*D h.Q*w - 2*h.Q*h.s*y

def sumE1 := h.za h.a1 (2*D h.w + h.b1) h.a2
def sumE2 := h.zb h.a2 (2*D h.v + h.b2) h.a1
def sumG1 := h.za (2*D h.w + h.b1) (4*U h.w - 8*h.v + h.c1) (2*D h.v+h.b2)
def sumG2 := h.zb (2*D h.v + h.b2) (4*U h.v + 8*h.w + h.c2) (2*D h.w+h.b1)


end Change
end Twisted.Geo
end

import GeoLie

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9500000

/-!
# Coordinate tensors and the Koszul calculation

The vectors below are inverse images of the four coordinate unit vectors
under the derivative of the relabelled coordinates.  The selected chart,
the shear and the rotation are those used to construct the chart tensor.
The background in this file is defined on the open cylinder.  Its arbitrary
zero values at the two cores are never used as a metric.
-/

namespace Twisted.Geo
open First9 Kernel9 PolarCalculation

def unitFrame : Koszul.Idx → Relabel.Frame :=
  ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]

def frameVec (t : ℝ) (q : Label) (i : Koszul.Idx) : Atlas.X :=
  readVector t q (unitFrame i)

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

omit ht in
private theorem undo_transform (t : ℝ) (p : Label) (u : Atlas.X) :
    undoFrame t p (Relabel.transform t p (asFrame u)) = u := by
  have h : Relabel.S t p ^ 2 + Relabel.C t p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  funext i
  fin_cases i <;> simp [undoFrame,Relabel.transform,asFrame]
  · linear_combination u 2 * h
  · linear_combination u 3 * h

/-- All sixteen evaluations at the actual chart point. -/
def atlasMatrix (k : Atlas.Tensor) (t : ℝ) (q : Label) : Matrix Koszul.Idx Koszul.Idx ℝ :=
  Matrix.of fun i j => Atlas.eval k (Relabel.cylinder.chart t q) (Relabel.cylinder.point t q)
    (frameVec t q i) (frameVec t q j)

def coeffMatrix (a : Coeffs) (t : ℝ) (q : Label) : Matrix Koszul.Idx Koszul.Idx ℝ :=
  !![a.tt t q, a.tk t q, a.ti t q, a.tj t q;
     a.tk t q, a.kk t q, a.ki t q, a.kj t q;
     a.ti t q, a.ki t q, a.ii t q, a.ij t q;
     a.tj t q, a.kj t q, a.ij t q, a.jj t q]

theorem atlasMatrix_pullback (a : Coeffs) :
    atlasMatrix (Relabel.pullback a).tensor t q = coeffMatrix a t q := by
  ext i j
  rw [atlasMatrix,Matrix.of_apply,eval_relabel a t q ht,frameVec,frameVec,
    readVector_correct t q ht,readVector_correct t q ht]
  fin_cases i <;> fin_cases j <;> simp [Relabel.bilinear,unitFrame,coeffMatrix]

/-- The normal entries II, IJ and JJ (the middle entry vanishes). -/
def normalBlock : Fin 3 → R := ![liftR ii_regular,0,liftR jj_regular]

theorem atlasMatrix_h₁ (δ : ℝ) :
    atlasMatrix (h₁ δ) t q = Koszul.atMat ht q (Koszul.variation (physical δ) normalBlock) := by
  rw [h₁,atlasMatrix_pullback ht q]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Round reference coefficients before the relabelling. -/
def roundCoeffs : Coeffs :=
  ⟨1,0,0,0,1,0,0,(fun r _ => Gauge9.f₁sq r),0,(fun r _ => Gauge9.f₂sq r)⟩

def roundCylinder : Atlas.Tensor := (Relabel.pullback roundCoeffs).tensor

theorem atlasMatrix_round :
    atlasMatrix roundCylinder t q = Koszul.atMat ht q Koszul.back := by
  rw [roundCylinder,atlasMatrix_pullback ht q]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem atlasMatrix_family_of_round (g : Atlas.Tensor)
    (hg : atlasMatrix g t q = Koszul.atMat ht q Koszul.back) (δ s : ℝ) :
    atlasMatrix (Atlas.family g (h₁ δ) 0 s) t q =
      Koszul.atMat ht q (Koszul.family (Koszul.variation (physical δ) normalBlock) s) := by
  ext i j
  have he : atlasMatrix (Atlas.family g (h₁ δ) 0 s) t q i j =
      atlasMatrix g t q i j + s * atlasMatrix (h₁ δ) t q i j := by
    rw [atlasMatrix,Matrix.of_apply,Atlas.eval_family]
    have hz (c : Atlas.Chart) (p u v : Atlas.X) : Atlas.eval 0 c p u v = 0 := by
      simp [Atlas.eval]
    rw [hz,mul_zero,add_zero]
    rfl
  rw [he,hg,atlasMatrix_h₁ ht q]
  simp only [Koszul.atMat,Matrix.of_apply,Koszul.family,map_add,map_mul,Koszul.scalar_at]

theorem atlasMatrix_family (δ s : ℝ) :
    atlasMatrix (Atlas.family roundCylinder (h₁ δ) 0 s) t q =
      Koszul.atMat ht q (Koszul.family (Koszul.variation (physical δ) normalBlock) s) :=
  atlasMatrix_family_of_round ht q _ (atlasMatrix_round ht q) δ s

omit ht

/-- Matching on the whole open cylinder identifies the elements of the
differential ring, including their derivatives under the four derivations. -/
def Represents (k : Atlas.Tensor) (A : Koszul.Form) : Prop :=
  ∀ t (ht : regular t) (q : Label), atlasMatrix k t q = Koszul.atMat ht q A

theorem Represents.regularEntry {k : Atlas.Tensor} {A : Koszul.Form} (h : Represents k A)
    (i j : Koszul.Idx) : RegularField (fun t q => atlasMatrix k t q i j) := by
  obtain ⟨f,hf,he⟩ := exists_liftR (A i j)
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨F,hF,?_⟩
  intro t q ht
  change F (t,q.val) = atlasMatrix k t q i j
  rw [h t ht q,Koszul.atMat,Matrix.of_apply,he,atR_lift]
  exact eF t q ht

theorem Represents.entry {k : Atlas.Tensor} {A : Koszul.Form} (h : Represents k A)
    (i j : Koszul.Idx) : liftR (h.regularEntry i j) = A i j := by
  apply extR
  intro t ht q
  rw [atR_lift,h t ht q]
  rfl

theorem family_represents (δ s : ℝ) : Represents (Atlas.family roundCylinder (h₁ δ) 0 s)
    (Koszul.family (Koszul.variation (physical δ) normalBlock) s) :=
  fun _ ht q => atlasMatrix_family ht q δ s

theorem roundCylinder_compatible : Atlas.Compatible roundCylinder :=
  (Relabel.pullback roundCoeffs).compatible

theorem roundCylinder_symmetric (c : Atlas.Chart) (p : Atlas.X) (i j : Atlas.I4) :
    roundCylinder c p i j = roundCylinder c p j i :=
  (Relabel.pullback roundCoeffs).symmetry c p i j

theorem roundCylinder_regular (c : Atlas.Chart) {p : Atlas.X} (hp : Atlas.w p ≠ 0)
    (i j : Atlas.I4) : ContDiffAt ℝ ∞ (fun x => roundCylinder c x i j) p := by
  have h0 := RegularField.const 0
  have h1 := RegularField.const 1
  have h : roundCoeffs.Regular := ⟨h1,h0,h0,h0,h1,h0,h0,
    RegularField.radial Gauge9.f₁sq_smooth,h0,RegularField.radial Gauge9.f₂sq_smooth⟩
  exact (Relabel.pullback_regular h).regular c hp i j

private theorem roundCoeffs_pos {r : ℝ} (hr : regular r) (p : Label) (v : Relabel.Frame)
    (hv : v ≠ ⟨0,0,0,0⟩) : 0 < Relabel.bilinear roundCoeffs r p v v := by
  have h1 := Gauge9.f₁sq_pos hr
  have h2 := Gauge9.f₂sq_pos hr
  simp only [Relabel.bilinear,roundCoeffs,Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,
    add_zero,mul_assoc,← sq]
  have hi := mul_nonneg h1.le (sq_nonneg v.i)
  have hj := mul_nonneg h2.le (sq_nonneg v.j)
  by_cases ht : v.dt = 0
  · by_cases hk : v.k = 0
    · by_cases ha : v.i = 0
      · have hb : v.j ≠ 0 := by
          intro hb
          apply hv
          cases v
          simp_all
        linarith only [sq_nonneg v.dt,sq_nonneg v.k,hi,mul_pos h2 (sq_pos_of_ne_zero hb)]
      linarith only [sq_nonneg v.dt,sq_nonneg v.k,mul_pos h1 (sq_pos_of_ne_zero ha),hj]
    linarith only [sq_nonneg v.dt,sq_pos_of_ne_zero hk,hi,hj]
  linarith only [sq_pos_of_ne_zero ht,sq_nonneg v.k,hi,hj]

/-- Positivity in all four atlas charts away from the two cores. -/
theorem roundCylinder_definite (c : Atlas.Chart) {p : Atlas.X} (hp : Atlas.w p ≠ 0)
    {u : Atlas.X} (hu : u ≠ 0) : 0 < Atlas.eval roundCylinder c p u u := by
  rw [roundCylinder,Relabel.eval_bilinear _ c hp,Relabel.bilinear_pullback,
    ← roundMap_frame c hp]
  apply roundCoeffs_pos (Hopf.time_regular c hp)
  intro he
  have hh := undo_transform (Hopf.time c p) (Hopf.label c p hp) (roundMap c p u)
  rw [he] at hh
  apply hu
  apply (roundMap_bijective c hp).1
  rw [← hh,map_zero]
  funext i
  fin_cases i <;> simp [undoFrame]

end Twisted.Geo

/-! Gauge changes of a flat leaf. All expressions are in the ring of
    smooth fields restricted to the open cylinder. -/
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
  poly_close

theorem ab_eq : ab h.raw = ab h.gauged + h.a2 := by
  simp only [ab,raw,gauged,bare,a2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  poly_close

theorem ba_eq : ba h.raw = ba h.gauged + h.b1 := by
  simp only [ba,raw,gauged,bare,b1,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  poly_close

theorem bb_eq : bb h.raw = bb h.gauged + h.b2 := by
  simp only [bb,raw,gauged,bare,b2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  poly_close

theorem ca_eq : ca h.raw = ca h.gauged + h.c1 := by
  simp only [ca,raw,gauged,bare,c1,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  poly_close

theorem cb_eq : cb h.raw = cb h.gauged + h.c2 := by
  simp only [cb,raw,gauged,bare,c2,m,n,s,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  poly_close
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

/-! Linear and constant terms in the translated two-block quadratic form. -/
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open PolarCalculation

theorem cost_diff {r c a e g f k x y : ℝ} (h : 0 < r*a-c^2)
    (he : e = f + r*x + c*y) (hg : g = k + c*x + a*y) :
    cost r c a e g - cost r c a f k = x*(e+f) + y*(g+k) := by
  rw [cost,cost,he,hg]
  rw [← sub_div, div_eq_iff h.ne']
  poly_close

namespace Change
variable (h : Change)

theorem za_add (v w y a b c : R) :
    h.za (v+a) (w+b) (y+c) = h.za v w y + h.za a b c := by
  rw [za,za,za,D_add,U_add]
  poly_close

theorem zb_add (v w y a b c : R) :
    h.zb (v+a) (w+b) (y+c) = h.zb v w y + h.zb a b c := by
  rw [zb,zb,zb,D_add,U_add]
  poly_close

theorem aa_zero : aa h.gauged = 0 := by simp only [aa,gauged,bare,D_zero,L_zero,mul_zero,sub_zero]
theorem ab_zero : ab h.gauged = 0 := by simp only [ab,gauged,bare,D_zero,M_zero,mul_zero,sub_zero]

theorem aa_sum : aa h.raw + aa h.gauged = h.a1 := by rw [h.aa_eq,h.aa_zero,zero_add,add_zero]
theorem ab_sum : ab h.raw + ab h.gauged = h.a2 := by rw [h.ab_eq,h.ab_zero,zero_add,add_zero]
theorem ba_sum : ba h.raw + ba h.gauged = 2*D h.w + h.b1 := by
  rw [h.ba_eq]
  simp only [ba,gauged,bare,U_zero]
  poly_close
theorem bb_sum : bb h.raw + bb h.gauged = 2*D h.v + h.b2 := by
  rw [h.bb_eq]
  simp only [bb,gauged,bare,U_zero]
  poly_close
theorem ca_sum : ca h.raw + ca h.gauged = 4*U h.w - 8*h.v + h.c1 := by
  rw [h.ca_eq]
  simp only [ca,gauged,bare,L_zero]
  poly_close
theorem cb_sum : cb h.raw + cb h.gauged = 4*U h.v + 8*h.w + h.c2 := by
  rw [h.cb_eq]
  simp only [cb,gauged,bare,M_zero]
  poly_close

variable {t : ℝ} (ht : regular t) (q : Label)

theorem za_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) (v w y : R) :
    atR ht q (h.za v w y) = 4 * f₁ t^2 * f₂ t^2 * f₁ t * rowA ht q v w y := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  simp only [za,s,map_mul,map_sub,map_add,map_ofNat,map_one,hP,hQ,hD,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  grind only

theorem zb_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) (v w y : R) :
    atR ht q (h.zb v w y) = 4 * f₁ t^2 * f₂ t^2 * f₂ t * rowB ht q v w y := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  simp only [zb,s,map_mul,map_sub,map_add,map_ofNat,map_one,hP,hQ,hD,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  grind only

theorem sumE1_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) :
    atR ht q h.sumE1 = 4 * f₁ t^2 * f₂ t^2 * f₁ t * (E1 ht q h.raw + E1 ht q h.gauged) := by
  rw [sumE1,← h.aa_sum, ← h.ba_sum, ← h.ab_sum, h.za_add,map_add,
    h.za_scale ht q hP hQ hD,h.za_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumE2_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) :
    atR ht q h.sumE2 = 4 * f₁ t^2 * f₂ t^2 * f₂ t * (E2 ht q h.raw + E2 ht q h.gauged) := by
  rw [sumE2,← h.ab_sum, ← h.bb_sum, ← h.aa_sum, h.zb_add,map_add,
    h.zb_scale ht q hP hQ hD,h.zb_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumG1_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t) :
    atR ht q h.sumG1 = 4 * f₁ t^2 * f₂ t^2 * f₁ t * (G1 ht q h.raw + G1 ht q h.gauged) := by
  rw [sumG1,← h.ba_sum, ← h.ca_sum, ← h.bb_sum, h.za_add,map_add,
    h.za_scale ht q hP hQ hD,h.za_scale ht q hP hQ hD,← mul_add]
  rfl

theorem sumG2_scale (hP : atR ht q h.P = f₁ t ^ 2) (hQ : atR ht q h.Q = f₂ t ^ 2)
    (hD : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t) :
    atR ht q h.sumG2 = 4 * f₁ t^2 * f₂ t^2 * f₂ t * (G2 ht q h.raw + G2 ht q h.gauged) := by
  rw [sumG2,← h.bb_sum, ← h.cb_sum, ← h.ba_sum, h.zb_add,map_add,
    h.zb_scale ht q hP hQ hD,h.zb_scale ht q hP hQ hD,← mul_add]
  rfl

end Change
end Twisted.Geo

set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace Twisted.Geo.Change
variable (h : Change)

/-- Before minimization, the flat coefficient changes by a quadratic
translation of the four tilt coordinates and the linearized Lie term. -/
theorem transport :
    h.P*h.Q*(intrinsic h.raw + h.twiceL) +
    h.Q*((ba h.raw)^2 - (ba h.gauged)^2 - aa h.raw * ca h.raw) +
    h.P*((bb h.raw)^2 - (bb h.gauged)^2 - ab h.raw * cb h.raw) =
    -h.m * h.sumE1 - h.n * h.sumE2 + D h.c * h.sumG1 + D h.d * h.sumG2 := by
  simp only [intrinsic,aa,ab,ba,bb,ca,cb,twiceL,llTK,llTT,llKK,flow,raw,gauged,bare,
    sumE1,sumE2,sumG1,sumG2,za,zb,a1,a2,b1,b2,c1,c2,m,n,s,h.UDP,h.UDQ,D_add,D_sub,D_neg,D_mul,D_zero,D_one,D_ofNat,U_add,U_sub,U_neg,U_mul,U_zero,U_one,U_ofNat,L_add,L_sub,L_neg,L_mul,L_zero,L_one,L_ofNat,M_add,M_sub,M_neg,M_mul,M_zero,M_one,M_ofNat,h.slope,D_U,D_L,D_M,U_L,U_M,h.pconst,h.qconst,zero_add,add_zero,zero_mul,mul_zero,neg_zero]
  grind only

end Twisted.Geo.Change

/-! Change in the linear term of each of the two curvature blocks. -/
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo.Change
open PolarCalculation

/-- The values and first two derivatives of the orbit weights at the
point. No conditions on the other six components are used here. -/
structure MathAt (h : Change) {t : ℝ} (ht : regular t) (q : Label) : Prop where
  P : atR ht q h.P = (f₁ t)^2
  Q : atR ht q h.Q = (f₂ t)^2
  DP : atR ht q (D h.P) = 2*f₁ t*deriv f₁ t
  DQ : atR ht q (D h.Q) = 2*f₂ t*deriv f₂ t
  DDP : atR ht q (D (D h.P)) = 2*f₁ t*deriv (deriv f₁) t + 2*(deriv f₁ t)^2
  DDQ : atR ht q (D (D h.Q)) = 2*f₂ t*deriv (deriv f₂) t + 2*(deriv f₂ t)^2

namespace MathAt
variable {h : Change} {t : ℝ} {ht : regular t} {q : Label} (hM : h.MathAt ht q)
include hM
set_option linter.unusedSimpArgs false

local macro "normalize_shift " ch:ident jets:ident : tactic => `(tactic|
  (simp only [rowA,rowB,a1,a2,b1,b2,c1,c2,m,n,s,($ch).UDP,($ch).UDQ,D_add,D_sub,D_mul,D_one,
    D_ofNat,U_add,U_sub,U_mul,U_one,U_ofNat,D_U,($ch).pconst,($ch).qconst,zero_add,add_zero,
    zero_mul,mul_zero,neg_zero,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,
    ($jets).P,($jets).Q,($jets).DP,($jets).DQ,($jets).DDP,($jets).DDQ,
    rad₁,rad₂,off₁,off₂,ang₁,ang₂,curv₃,curv₁,curv₂,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂]
   field_simp
   grind only))

theorem E1_shift :
    E1 ht q h.raw = E1 ht q h.gauged +
      rad₁ t * (-f₁ t * atR ht q h.m) + off₁ t * (f₂ t * atR ht q (D h.d)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [E1,E1,h.aa_eq,h.ba_eq,h.ab_eq]
  normalize_shift h hM

theorem E2_shift :
    E2 ht q h.raw = E2 ht q h.gauged +
      rad₂ t * (-f₂ t * atR ht q h.n) + off₂ t * (-f₁ t * atR ht q (D h.c)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [E2,E2,h.ab_eq,h.bb_eq,h.aa_eq]
  normalize_shift h hM

theorem G2_shift :
    G2 ht q h.raw = G2 ht q h.gauged +
      off₁ t * (-f₁ t * atR ht q h.m) + ang₁ t * (f₂ t * atR ht q (D h.d)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [G2,G2,h.bb_eq,h.cb_eq,h.ba_eq]
  normalize_shift h hM

theorem negG1_shift :
    -G1 ht q h.raw = -G1 ht q h.gauged +
      off₂ t * (-f₂ t * atR ht q h.n) + ang₂ t * (-f₁ t * atR ht q (D h.c)) := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  rw [G1,G1,h.ba_eq,h.ca_eq,h.bb_eq]
  normalize_shift h hM

end MathAt
end Twisted.Geo.Change

/-! The derivative conditions of the curvature shift follow just from
the two weight identities on the open interval. -/
namespace Twisted.Geo.Change.MathAt
open PolarCalculation Filter Topology

variable {u : R} {f : ℝ → ℝ} {q : Label}

private theorem jetD (e : ∀ t (ht : regular t), atR ht q u = f t) (t : ℝ) (ht : regular t) :
    atR ht q (D u) = deriv f t := by
  obtain ⟨g,hg,rfl⟩ := exists_liftR u
  rw [D_lift]
  have he : (fun r => g r q) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using e r hr
  exact he.deriv_eq

private theorem jetSq (hf : SmoothTime f) (e : ∀ t (ht : regular t), atR ht q u = (f t)^2)
    (t : ℝ) (ht : regular t) : atR ht q (D u) = 2*f t*deriv f t := by
  rw [jetD (f:=fun t => f t ^ 2) e t ht]
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  simpa using (hd.fun_pow 2).deriv

private theorem jetSq₂ (hf : SmoothTime f) (e : ∀ t (ht : regular t), atR ht q u = (f t)^2)
    (t : ℝ) (ht : regular t) :
    atR ht q (D (D u)) = 2*f t*deriv (deriv f) t + 2*(deriv f t)^2 := by
  rw [jetD (f:=fun t => 2*f t*deriv f t) (jetSq hf e) t ht]
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((hf.derivative t ht).differentiableAt (by simp)).hasDerivAt
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  poly_close

theorem of_weights {h : Change}
    (hp : ∀ t (ht : regular t), atR ht q h.P = (f₁ t)^2)
    (hq : ∀ t (ht : regular t), atR ht q h.Q = (f₂ t)^2) {t : ℝ} (ht : regular t) :
    h.MathAt ht q :=
  ⟨hp t ht,hq t ht,jetSq f₁_smooth hp t ht,jetSq f₂_smooth hq t ht,
    jetSq₂ f₁_smooth hp t ht,jetSq₂ f₂_smooth hq t ht⟩

end Twisted.Geo.Change.MathAt

/-! The gauge change realized by the regular fields of the matched variation. -/
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open Kernel9 First9 PolarCalculation

private theorem U_radial {f : ℝ → ℝ} (hf : SmoothTime f) :
    U (liftR (RegularField.radial hf)) = 0 := by
  rw [U_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (f t)

def actual (δ : ℝ) : Change where
  a := liftR va_regular
  b := liftR vb_regular
  c := liftR vc_regular
  d := liftR vd_regular
  P := liftR (RegularField.radial Gauge9.f₁sq_smooth)
  Q := liftR (RegularField.radial Gauge9.f₂sq_smooth)
  w := liftR ((ki_regular δ).sub li_regular)
  v := liftR ((kj_regular δ).sub lj_regular)
  slope := by
    rw [D_lift, U_lift]
    apply extR
    intro t ht q
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left (Gauge9.TK End8.minus Fp
      End8.minus_continuous fm_odd fp_continuous fp_odd t q)
  pconst := U_radial Gauge9.f₁sq_smooth
  qconst := U_radial Gauge9.f₂sq_smooth

theorem actual_gauged (δ : ℝ) :
    (actual δ).gauged = bare (liftR ((ki_regular δ).sub li_regular))
      (liftR ((kj_regular δ).sub lj_regular)) := rfl

theorem actual_raw (δ : ℝ) : (actual δ).raw = physical δ := by
  simp only [Change.raw,Change.m,Change.n,actual,physical,Slice.mk.injEq,D_lift,U_lift,L_lift,M_lift]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply extR
    intro t ht q
    rw [map_mul,map_ofNat]
    exact Gauge9.TT End8.minus Fp t q
  · apply extR
    intro t ht q
    rw [map_mul,map_ofNat]
    exact Gauge9.KK End8.minus Fp End8.minus_continuous fm_odd fp_continuous fp_odd t q
  · apply extR
    intro t ht q
    rw [map_add,map_mul,add_comm]
    rfl
  · apply extR
    intro t ht q
    rw [map_add,map_mul,add_comm]
    rfl
  · apply extR
    intro t ht q
    simp only [map_add,map_mul,map_sub,map_ofNat,atR_lift,Pi.sub_apply,li,Gauge9.LKI,vb,vc,vd]
    poly_close
  · apply extR
    intro t ht q
    simp only [map_add,map_mul,map_sub,map_ofNat,atR_lift,Pi.sub_apply,lj,Gauge9.LKJ,vb,vc,vd]
    poly_close

theorem actual_llKK (δ : ℝ) : (actual δ).llKK = liftR (lieKK_regular δ) := by
  rw [Change.llKK,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.flow,Change.m,Change.n,actual,physical,D_lift,U_lift,L_lift,M_lift,
    map_add,map_mul,map_sub,map_ofNat,atR_lift]
  rfl

theorem actual_llTT (δ : ℝ) : (actual δ).llTT = liftR lieTT_regular := by
  rw [Change.llTT,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.flow,actual,physical,D_lift,U_lift,L_lift,M_lift,
    map_add,map_mul,map_ofNat,atR_lift]
  rfl

theorem actual_llTK (δ : ℝ) : (actual δ).llTK = liftR (lieTK_regular δ) := by
  rw [Change.llTK,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.m,Change.n,actual,physical,D_lift,U_lift,
    map_add,map_mul,map_sub,map_ofNat,atR_lift]
  rfl

theorem actual_L (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).twiceL =
      2 * X (T (lieTK δ)) t q - T (T (lieKK δ)) t q - X (X lieTT) t q := by
  simp only [Change.twiceL,actual_llKK,actual_llTT,actual_llTK,D_lift,U_lift,
    map_sub,map_mul,map_ofNat,atR_lift]
  rfl

theorem actual_P (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).P = f₁ t ^ 2 := (f₁_sq ht).symm

theorem actual_Q (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).Q = f₂ t ^ 2 := (f₁_sq (PolarCalculation.reflected_regular ht)).symm

theorem actual_mathAt (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    (actual δ).MathAt ht q :=
  Change.MathAt.of_weights (fun _ hr => actual_P δ hr q) (fun _ hr => actual_Q δ hr q) ht

/-! Identification of the gauge-fixed frame calculation with the spin density.
The quotient derivatives are evaluated on the regular cylinder only. -/
open Kernel9 PolarCalculation First9 Filter Topology

variable {t : ℝ} {f g : FieldOnCylinder} {a : ℝ → ℝ}

private theorem T_deriv (hf : RegularField f) (ht : regular t) (q : Label) :
    HasDerivAt (fun r => f r q) (T f t q) t := by
  apply DifferentiableAt.hasDerivAt
  obtain ⟨F,hF,ef⟩ := hf
  have hd := ((hF (t,q.val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (ef r q hr).symm

private theorem T_quot (hf : RegularField f) (ha : SmoothTime a) (ht : regular t)
    (hp : 0 < a t) (q : Label) :
    T (fun r p => f r p / a r) t q = (T f t q - deriv a t / a t * f t q) / a t := by
  have hd := ((ha t ht).differentiableAt (by simp)).hasDerivAt
  have hh := (T_deriv hf ht q).div hd hp.ne'
  change deriv ((fun r => f r q) / a) t = _
  rw [hh.deriv]
  field_simp

private theorem T_B (hf : RegularField f) (ha : SmoothTime a) (ht : regular t)
    (hp : 0 < a t) (q : Label) :
    T (fB a f) t q =
    (T (T f) t q - deriv a t / a t * T f t q) / (2*a t) := by
  have hd := ((ha t ht).differentiableAt (by simp)).hasDerivAt.const_mul 2
  have hh := (T_deriv (f:=T f) hf.radial_deriv ht q).div hd (mul_ne_zero two_ne_zero hp.ne')
  change deriv ((fun r => T f r q) / (fun r => 2*a r)) t = _
  rw [hh.deriv]
  field_simp

private theorem X_B (a : ℝ → ℝ) (f : FieldOnCylinder) (t : ℝ) (q : Label) :
    X (fB a f) t q = X (T f) t q / (2*a t) :=
  deriv_div_const (c := fun r => T f t (Hopf.spin r q)) (2*a t)

private theorem bare_area (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    areaTerm ht q (bare (liftR hf) (liftR hg)) = fB f₁ f t q ^ 2 + fB f₂ g t q ^ 2 := by
  simp [areaTerm,bare,intrinsic,ba,bb,aa,ab,fB,T]
  poly_close

private theorem bare_E1 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    E1 ht q (bare (liftR hf) (liftR hg)) = T (fB f₁ f) t q := by
  rw [T_B hf f₁_smooth ht (f₁_pos ht)]
  simp [E1,rowA,bare,ba,aa,ab,rate₁,T]

private theorem bare_E2 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    E2 ht q (bare (liftR hf) (liftR hg)) = T (fB f₂ g) t q := by
  rw [T_B hg f₂_smooth ht (f₂_pos ht)]
  simp [E2,rowB,bare,bb,aa,ab,rate₂,T]

private theorem bare_G1 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    G1 ht q (bare (liftR hf) (liftR hg)) = fG₁ f g t q := by
  let k : FieldOnCylinder := fun r p => X f r p - 2*g r p
  have hk : RegularField k := hf.alongK.sub ((RegularField.const 2).mul hg)
  have hel : liftR hk = U (liftR hf) - 2 * liftR hg := by
    apply extR
    intro r hr p
    simp [k,X,map_ofNat]
  have hca : ca (bare (liftR hf) (liftR hg)) = 2 * liftR hk := by
    rw [hel]
    apply extR
    intro r hr p
    simp [ca,bare,map_ofNat]
    poly_close
  have hC : T (fC₁ f g) t q = (T k t q - rate₁ t * k t q) / f₁ t :=
    T_quot hk f₁_smooth ht (f₁_pos ht) q
  unfold G1 fG₁
  rw [hca,hC,X_B]
  simp [rowA,bare,ba,bb,fB,T,X,map_ofNat]
  unfold T
  poly_close

private theorem bare_G2 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    G2 ht q (bare (liftR hf) (liftR hg)) = fG₂ f g t q := by
  let k : FieldOnCylinder := fun r p => X g r p + 2*f r p
  have hk : RegularField k := hg.alongK.add ((RegularField.const 2).mul hf)
  have hel : liftR hk = U (liftR hg) + 2 * liftR hf := by
    apply extR
    intro r hr p
    simp [k,X,map_ofNat]
  have hcb : cb (bare (liftR hf) (liftR hg)) = 2 * liftR hk := by
    rw [hel]
    apply extR
    intro r hr p
    simp [cb,bare,map_ofNat]
    poly_close
  have hC : T (fC₂ f g) t q = (T k t q - rate₂ t * k t q) / f₂ t :=
    T_quot hk f₂_smooth ht (f₂_pos ht) q
  unfold G2 fG₂
  rw [hcb,hC,X_B]
  simp [rowB,bare,ba,bb,fB,T,X,map_ofNat]
  unfold T
  poly_close

theorem bare_fQ (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    reduced ht q (bare (liftR hf) (liftR hg)) = fQ f g t q := by
  unfold reduced
  rw [bare_area,bare_E1,bare_E2,bare_G1,bare_G2]
  rfl

theorem bare_eq (ht : regular t) (q : Label) (δ : ℝ) :
    reduced ht q (bare (liftR ((ki_regular δ).sub li_regular))
      (liftR ((kj_regular δ).sub lj_regular))) = matchedDensity δ q 0 t := by
  rw [bare_fQ,← fQ_matched,Hopf.spin_zero]
  rfl

end Twisted.Geo

/-! The pointwise comparison, before angular averaging. -/
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open PolarCalculation

variable {t : ℝ}

theorem scaledArea (ht : regular t) (q : Label) (z : Slice) :
    4 * f₁ t ^ 2 * f₂ t ^ 2 * areaTerm ht q z =
    f₁ t ^ 2 * f₂ t ^ 2 * atR ht q (intrinsic z) +
    f₂ t ^ 2 * (atR ht q (ba z)^2 - atR ht q (aa z) * atR ht q (ca z)) +
    f₁ t ^ 2 * (atR ht q (bb z)^2 - atR ht q (ab z) * atR ht q (cb z)) := by
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  unfold areaTerm
  dsimp only
  field_simp

namespace Change
theorem intrinsic_zero (h : Change) : intrinsic h.gauged = 0 := by
  simp only [intrinsic,gauged,bare,D_zero,U_zero]
  poly_close

namespace MathAt
variable {h : Change} {ht : regular t} {q : Label} (hc : h.MathAt ht q)
include hc

theorem area_diff :
    areaTerm ht q h.raw - areaTerm ht q h.gauged + atR ht q h.twiceL / 4 =
      (-f₁ t * atR ht q h.m) * (E1 ht q h.raw + E1 ht q h.gauged) +
      (f₂ t * atR ht q (D h.d)) * (G2 ht q h.raw + G2 ht q h.gauged) +
      (-f₂ t * atR ht q h.n) * (E2 ht q h.raw + E2 ht q h.gauged) +
      (-f₁ t * atR ht q (D h.c)) * (-G1 ht q h.raw + -G1 ht q h.gauged) := by
  have H := congrArg (atR ht q) h.transport
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,h.sumE1_scale ht q hc.P hc.Q hc.DP,
    h.sumE2_scale ht q hc.P hc.Q hc.DQ,h.sumG1_scale ht q hc.P hc.Q hc.DP,
    h.sumG2_scale ht q hc.P hc.Q hc.DQ,hc.P,hc.Q] at H
  have hp := f₁_pos ht
  have hq := f₂_pos ht
  apply mul_left_cancel₀ (show 4*f₁ t ^2*f₂ t ^2 ≠ 0 by positivity)
  rw [mul_add,mul_sub,scaledArea,scaledArea,h.aa_zero,h.ab_zero,h.intrinsic_zero,map_zero]
  linear_combination H

theorem compare :
    reduced ht q h.raw = reduced ht q h.gauged - atR ht q h.twiceL / 4 := by
  have a := cost_diff (det₁_pos ht) hc.E1_shift hc.G2_shift
  have b := cost_diff (det₂_pos ht) hc.E2_shift hc.negG1_shift
  unfold reduced graphMin
  linear_combination hc.area_diff - a - b

end MathAt
end Change

theorem physical_compare (δ : ℝ) (ht : regular t) (q : Label) :
    reduced ht q (physical δ) = gaugeQ δ t q := by
  have hc := (actual_mathAt δ ht q).compare
  rw [actual_raw, actual_gauged, bare_eq, actual_L] at hc
  rw [hc, gaugeQ]
  poly_close

/-- Minimize the raw four-variable graph jet. The value assigned at a
singular orbit is immaterial for the radial integrals. -/
def geomQ (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun t q => if ht : regular t then reduced ht q (physical δ) else 0

theorem geomQ_eq (δ : ℝ) (ht : regular t) (q : Label) :
    geomQ δ t q = reduced ht q (physical δ) := by
  unfold geomQ
  rw [dif_pos ht]

theorem geomQ_gauge (δ : ℝ) (ht : regular t) (q : Label) :
    geomQ δ t q = gaugeQ δ t q := (geomQ_eq δ ht q).trans (physical_compare δ ht q)

def physicalJet (δ : ℝ) (ht : regular t) (q : Label) :=
  graphJet t (areaTerm ht q (physical δ)) (E1 ht q (physical δ))
    (E2 ht q (physical δ)) (G1 ht q (physical δ)) (G2 ht q (physical δ))

theorem geomQ_minimum (δ : ℝ) (ht : regular t) (q : Label) :
    (∀ ξ₁ ξ₂ η₁ η₂, geomQ δ t q ≤ physicalJet δ ht q ξ₁ ξ₂ η₁ η₂) ∧
    (∃ ξ₁ ξ₂ η₁ η₂, physicalJet δ ht q ξ₁ ξ₂ η₁ η₂ = geomQ δ t q) := by
  rw [geomQ_eq δ ht]
  exact graph_minimum t ht _ _ _ _ _

end Twisted.Geo

/-! Ambient first jets at a pole, with joint smoothness in the spin label. -/
namespace Twisted.Boundary5
open Kernel9 Topology Filter

def Jet (F : FieldOnCylinder) (a b : Label → ℝ) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ 2 G (0,x)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = F t q) ∧
    ∀ q : Label, G (0,q.val) = a q ∧ deriv (fun t => G (t,q.val)) 0 = b q

def base (F : Label → ℝ) (q : Label) :=
  RealMoments.coeff F q * F q +
  RealMoments.Ia F q * (RealMoments.turn F q + 8 * Spectral8.realY F q)

def SmoothZero (R : FieldOnCylinder) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ 2 G (0,x)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = R t q)

namespace SmoothZero

theorem const (c : ℝ) : SmoothZero (fun _ _ => c) :=
  ⟨fun _ => c, fun _ => contDiffAt_const, Eventually.of_forall fun _ _ => rfl⟩

theorem label {a : Label → ℝ} (h : SmoothLabel a) :
    SmoothZero (fun _ p => a p) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun p => f p.2,fun _ => ((hf 2).comp contDiff_snd).contDiffAt,
    Eventually.of_forall fun _ => he⟩

theorem radial {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    SmoothZero (fun t _ => f t) :=
  ⟨fun p => f p.1,fun p => (contDiffAt_infty.mp h 2).comp (0,p)
    contDiffAt_fst,Eventually.of_forall fun _ _ => rfl⟩

variable {f g : FieldOnCylinder}

theorem add (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f + g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F+G,fun p => (hF p).add (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· + ·) (ht q) (hu q)

theorem sub (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f - g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F-G,fun p => (hF p).sub (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· - ·) (ht q) (hu q)

theorem mul (hf : SmoothZero f) (hg : SmoothZero g) : SmoothZero (f * g) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F*G,fun p => (hF p).mul (hG p),?_⟩
  filter_upwards [eF,eG] with t ht hu using fun q => congrArg₂ (· * ·) (ht q) (hu q)

theorem neg (hf : SmoothZero f) : SmoothZero (-f) := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨-F,fun p => (hF p).neg,?_⟩
  filter_upwards [eF] with t ht using fun q => congrArg Neg.neg (ht q)

theorem pow (hf : SmoothZero f) (n : ℕ) : SmoothZero (f ^ n) := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨F ^ n,fun p => (hF p).pow n,?_⟩
  filter_upwards [eF] with t ht using fun q => congrArg (· ^ n) (ht q)

end SmoothZero

theorem jet_of_remainder {F R : FieldOnCylinder} {a b : Label → ℝ}
    (ha : SmoothLabel a) (hb : SmoothLabel b) (hR : SmoothZero R)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, F t q = a q + t*b q + t^2*R t q) :
    Jet F a b := by
  obtain ⟨A,hA,eA⟩ := ha
  obtain ⟨B,hB,eB⟩ := hb
  obtain ⟨G,hG,eG⟩ := hR
  refine ⟨fun p => A p.2 + p.1*B p.2 + p.1^2*G p,?_,?_,?_⟩
  · intro x
    exact (((hA 2).comp contDiff_snd).contDiffAt.add
      (contDiffAt_fst.mul ((hB 2).comp contDiff_snd).contDiffAt)).add
        ((contDiffAt_fst.pow 2).mul (hG x))
  · filter_upwards [eG,he] with t ht h
    intro q
    simp only [h,eA,eB,ht]
  · intro q
    have hd : DifferentiableAt ℝ (fun t => G (t,q.val)) 0 :=
      ((hG q.val).differentiableAt (by norm_num)).comp (0:ℝ)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hh := ((((hasDerivAt_id' (0:ℝ)).mul_const (B q.val)).const_add (A q.val)).fun_add
      (((hasDerivAt_id' (0:ℝ)).pow 2).fun_mul hd.hasDerivAt)).deriv
    simpa using (And.intro (eA q) (by simpa [eB] using hh :
      deriv (fun t : ℝ => A q.val+t*B q.val+t^2*G (t,q.val)) 0 = b q))

open End8 (minus plus)
open RealMoments

private theorem minus_A : SmoothLabel (coeff minus) := First9.fm_smooth.U_smooth.neg.div_const 2

private theorem plus_A : SmoothLabel (coeff plus) :=
  (SmoothLabel.of_extension End8.plus_smooth).U_smooth.neg.div_const 2

theorem left_base_smooth : SmoothLabel (base minus) :=
  (minus_A.mul First9.fm_smooth).add
    (minus_A.alongI.mul ((First9.fm_smooth.turnI _).add (RealMoments.y₂_smooth.const_mul 8)))

theorem right_base_smooth : SmoothLabel (fun q => base plus (P0 q)) :=
  ((plus_A.spin (Real.pi/4)).mul First9.fp_smooth).add
    ((plus_A.alongI.spin (Real.pi/4)).mul
      ((((SmoothLabel.of_extension End8.plus_smooth).turnI (Real.pi/2)).spin (Real.pi/4)).add
        (RealMoments.y₁_smooth.const_mul 8)))

theorem left_slope_smooth : SmoothLabel rawSlopeLeft :=
  (leftFinite_smooth.mul ((First9.fm_smooth.turnI _).add
    (RealMoments.y₂_smooth.const_mul 8))).sub
    ((leftFinite_smooth.alongK.const_mul 2).mul minus_A.alongI.alongK)

theorem right_slope_smooth : SmoothLabel rawSlopeRight :=
  (rightFinite_smooth.mul
    ((((SmoothLabel.of_extension End8.plus_smooth).turnI (Real.pi/2)).spin (Real.pi/4)).add
      (RealMoments.y₁_smooth.const_mul 8))).sub
    ((rightFinite_smooth.alongK.const_mul 2).mul (plus_A.alongI.alongK.spin (Real.pi/4)))

end Twisted.Boundary5

/-! Cancellation of all singular scalar products in the physical KK component. -/
namespace Twisted.Boundary5
open Kernel9 Gauge9 First9
open Filter Topology

def uncancelled (t L M N O F A B U V D E C Z Y H KF IF JF KB : ℝ) :=
  let c := -G₁ t * U + C
  let d := -G₂ t * V
  let kc := -G₁ t * D + Z
  let kd := -G₂ t * E
  let S₁ := t^2*(-Z) + t^3*quadCoeff t L N O D V Z
  let S₂ := t*H + (t*(2*Y) + t^3*linCoeff t M N O E U C)
  A*F + (-t*B)*(t*KF) + c*(t*IF) + d*(t*JF) +
    2*(kc-2*d)*S₁ + 2*(kd+2*c)*S₂ + 2*(-t*KB)*(t*F)

def residue (t L M N O F B U V D E C Z Y H KF IF JF KB : ℝ) :=
  let R := quadCoeff t L N O D V Z
  let S := linCoeff t M N O E U C
  let m := 1+t^2*O
  (-(B*KF)) - N*U*(IF+4*H+8*Y) - m*V*JF
    - 2*(Z-t*N*D)*Z + 2*(D+t*Z-t^2*N*D)*R + 4*t*m*V*(-Z+t*R)
    - 2*m*E*(H+2*Y+t^2*S) + 4*(U+t*C-t^2*N*U)*S - 2*KB*F

theorem cancel_poles {t L M N O : ℝ} (ht : 0 < t) (h₃ : G₁ t = -1/t + t*N)
    (h₄ : G₂ t = t+t^3*O) (F A B U V D E C Z Y H Q KF IF JF KB : ℝ)
    (h : H = (Q-IF)/4) :
    uncancelled t L M N O F A B U V D E C Z Y H KF IF JF KB =
    A*F+U*(Q+8*Y) + t*(C*(Q+8*Y)-2*Z*D) + t^2*residue t L M N O F B U V D E C Z Y H KF IF JF KB := by
  simp only [uncancelled,residue,h₃,h₄]
  rw [show Q = IF+4*H by linarith]
  field_simp
  grind only

variable {L M N O : ℝ → ℝ} {F B U V D E C Z Y H KF IF JF KB : Label → ℝ}

theorem residue_smooth
    (hL : ContDiffAt ℝ ∞ L 0) (hM : ContDiffAt ℝ ∞ M 0)
    (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hF : SmoothLabel F) (hB : SmoothLabel B) (hU : SmoothLabel U) (hV : SmoothLabel V)
    (hD : SmoothLabel D) (hE : SmoothLabel E) (hC : SmoothLabel C) (hZ : SmoothLabel Z)
    (hY : SmoothLabel Y) (hH : SmoothLabel H) (hKF : SmoothLabel KF) (hIF : SmoothLabel IF)
    (hJF : SmoothLabel JF) (hKB : SmoothLabel KB) :
    SmoothZero (fun t p => residue t (L t) (M t) (N t) (O t)
      (F p) (B p) (U p) (V p) (D p) (E p) (C p) (Z p) (Y p) (H p) (KF p) (IF p) (JF p) (KB p)) := by
  have T := SmoothZero.radial (f:=fun t => t) contDiffAt_id
  have T₂ := T.pow 2
  have T₄ := T.pow 4
  have one := SmoothZero.const 1
  have two := SmoothZero.const 2
  have four := SmoothZero.const 4
  have eight := SmoothZero.const 8
  have sL := SmoothZero.radial hL
  have sM := SmoothZero.radial hM
  have sN := SmoothZero.radial hN
  have sO := SmoothZero.radial hO
  have sF := SmoothZero.label hF
  have sB := SmoothZero.label hB
  have sU := SmoothZero.label hU
  have sV := SmoothZero.label hV
  have sD := SmoothZero.label hD
  have sE := SmoothZero.label hE
  have sC := SmoothZero.label hC
  have sZ := SmoothZero.label hZ
  have sY := SmoothZero.label hY
  have sH := SmoothZero.label hH
  have sKF := SmoothZero.label hKF
  have sIF := SmoothZero.label hIF
  have sJF := SmoothZero.label hJF
  have sKB := SmoothZero.label hKB
  have hR := ((((sN.sub sL).add ((T₂.mul sL).mul sN)).mul sD).add
    ((two.mul (((sO.sub one).sub (T₂.mul (sL.add sO))).sub ((T₄.mul sL).mul sO))).mul sV)).sub
      ((T.mul sL).mul sZ)
  have hS := ((((sO.add (T₂.mul sM)).add ((T₄.mul sM).mul sO)).mul sE).add
    (((two.mul sM).mul (one.neg.add (T₂.mul sN))).mul sU)).sub (((two.mul T).mul sM).mul sC)
  have hm := one.add (T₂.mul sO)
  have q₁ := (((sB.mul sKF).neg).sub
    ((sN.mul sU).mul ((sIF.add (four.mul sH)).add (eight.mul sY)))).sub
    ((hm.mul sV).mul sJF)
  have q₂ := (q₁.sub ((two.mul (sZ.sub ((T.mul sN).mul sD))).mul sZ)).add
    ((two.mul ((sD.add (T.mul sZ)).sub ((T₂.mul sN).mul sD))).mul hR)
  have q₃ := (q₂.add ((((four.mul T).mul hm).mul sV).mul
    (sZ.neg.add (T.mul hR)))).sub
      (((two.mul hm).mul sE).mul ((sH.add (two.mul sY)).add (T₂.mul hS)))
  exact (q₃.add ((four.mul ((sU.add (T.mul sC)).sub ((T₂.mul sN).mul sU))).mul hS)).sub
    ((two.mul sKB).mul sF)

end Twisted.Boundary5

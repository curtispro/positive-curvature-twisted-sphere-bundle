import GeoKoszul
import StepRead
import StepRelabelRegular

/-!
# Coordinate tensors and the Koszul calculation

The vectors below are inverse images of the four coordinate unit vectors
under the derivative of the relabelled coordinates.  The selected chart,
the shear and the rotation are those used to construct the chart tensor.
The background in this file is defined on the open cylinder.  Its arbitrary
zero values at the two cores are never used as a metric.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Geo
open First9 Kernel9 PolarCalculation
open scoped ContDiff

def unitFrame : Koszul.Idx → Relabel.Frame :=
  ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]

def frameVec (t : ℝ) (q : Label) (i : Koszul.Idx) : Atlas.X :=
  readVector t q (unitFrame i)

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

theorem frameVec_derivative (i : Koszul.Idx) :
    Relabel.frame q (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords (Relabel.cylinder.chart t q))
      (Relabel.cylinder.point t q) (frameVec t q i)) = unitFrame i := by
  rw [← readFrame_derivative t q ht,frameVec,readVector_correct t q ht]

omit ht in
private theorem undo_transform (t : ℝ) (p : Label) (u : Atlas.X) :
    undoFrame t p (Relabel.transform t p (asFrame u)) = u := by
  have h : Relabel.S t p ^ 2 + Relabel.C t p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  funext i
  fin_cases i <;> simp [undoFrame,Relabel.transform,asFrame]
  · linear_combination u 2 * h
  · linear_combination u 3 * h

theorem readFrame_injective : Function.Injective (readFrame t q) := by
  have hw : Atlas.w (Relabel.cylinder.point t q) ≠ 0 :=
    Hopf.point_nonzero (Hopf.ρ_pos ht) (Relabel.shift t q)
  intro u v h
  apply (roundMap_bijective (Relabel.cylinder.chart t q) hw).1
  simpa only [readFrame,undo_transform] using congrArg (undoFrame t (Relabel.shift t q)) h

theorem frameVec_T : frameVec t q 0 = Relabel.cylinder.T t q := by
  apply readFrame_injective ht q
  rw [frameVec,readVector_correct t q ht]
  let p := Relabel.shift t q
  let c := Hopf.cylinder.chart t p
  let x := Hopf.cylinder.point t p
  have h : asFrame (roundMap c x (Hopf.cylinder.T t p + deriv Relabel.θ t •
      Hopf.cylinder.X t p)) = ⟨1,deriv Relabel.θ t,0,0⟩ := by
    rw [map_add,map_smul]
    simp [asFrame,roundMap,c,x,form_T _ ht,form_X _ ht]
  change unitFrame 0 = Relabel.transform t p
    (asFrame (roundMap c x (Hopf.cylinder.T t p + deriv Relabel.θ t • Hopf.cylinder.X t p)))
  rw [h]
  simp [unitFrame,Relabel.transform,Relabel.rate]

theorem frameVec_K : frameVec t q 1 = Relabel.cylinder.X t q := by
  apply readFrame_injective ht q
  rw [frameVec,readVector_correct t q ht,readFrame_X t q ht]
  rfl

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

theorem h₁_represents (δ : ℝ) : Represents (h₁ δ) (Koszul.variation (physical δ) normalBlock) :=
  fun _ ht q => atlasMatrix_h₁ ht q δ

theorem round_represents : Represents roundCylinder Koszul.back :=
  fun _ ht q => atlasMatrix_round ht q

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
end

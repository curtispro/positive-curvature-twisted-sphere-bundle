import FamRealMetricTrackCurve
import FamCollarBand
import GeoNormal

/-! Exact evaluation of the limiting transverse curvature after the
complementary-entry adjustment, for all five-dimensional vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)
open ScaledBlocks (Blocks)
open FamCollar (interiorBlocks)
variable (p : Pt)

def leftIdx : Weighted.Six → Idx := ![0,3,2,2,0,0]
def rightIdx : Weighted.Six → Idx := ![2,1,1,3,3,1]
def mult (t : ℝ) : Weighted.Six → ℝ :=
  ![(f₁ t)⁻¹,(f₂ t)⁻¹,-(f₁ t)⁻¹,(f₁ t)⁻¹ * (f₂ t)⁻¹,(f₂ t)⁻¹,1]

theorem ref_eval (i : Weighted.Six) (A : Idx → Idx → ℝ) :
    wedgeEval (inv p (Atlas.e (lead i))) (inv p (Atlas.e (tail i))) A =
      mult p.1.val i * A (leftIdx i) (rightIdx i) := by
  fin_cases i <;>
    simp [inv,inv_round p.1.2,lead,tail,Atlas.e,wedgeEval,minor,mult,leftIdx,rightIdx]

theorem ref_entry (i j : Weighted.Six) :
    refSix p 0 i j = mult p.1.val i * (mult p.1.val j *
      curvature p.1.2 p.2 back (leftIdx i) (rightIdx i) (leftIdx j) (rightIdx j)) := by
  have hc : curv (read p.1.2 p.2 back) = curvature p.1.2 p.2 back := rfl
  simp only [refSix,refPair,calcPair,ref,zero_smul,add_zero,pairing,ref_eval,hc]

theorem back_normal {t : ℝ} (ht : regular t) (q : Label) :
    curvature ht q back 2 3 2 3 = (interiorBlocks t).A₃ * (f₁ t * f₂ t)^2 := by
  have h := f₁_pos ht
  have g := f₂_pos ht
  rw [back_2323,interiorBlocks,FamCollar.rational_eq h g]
  simp only [FamCollar.rational,rate₁,rate₂]
  field_simp

theorem simplified (v : ScaledBlocks.Vec) :
    (interiorBlocks p.1.val).value v =
      rad₁ p.1.val * v 0 ^ 2 + ang₁ p.1.val * v 1 ^ 2 +
        2*(curv₁ p.1.val - curv₃ p.1.val)*v 0*v 1 +
      ang₂ p.1.val * v 2 ^ 2 + rad₂ p.1.val * v 4 ^ 2 +
        2*(curv₂ p.1.val - curv₃ p.1.val)*v 2*v 4 +
      (interiorBlocks p.1.val).A₃ * v 3 ^ 2 := by
  simp only [interiorBlocks,FamCollar.cyclic,Blocks.value,ScaledBlocks.form,
    ang₁,ang₂,curv₁,curv₂,curv₃,lam₁,lam₂,lam₃,d₁,d₂,d₃]
  ring

theorem ref_adjusted (v : ScaledBlocks.Vec) :
    Actual.adjusted (refSix p 0) v v = (interiorBlocks p.1.val).value v := by
  have h := f₁_pos p.1.2
  have g := f₂_pos p.1.2
  rw [simplified,Actual.adjusted_apply,add_self_div_two]
  simp [Actual.pair,Fin.sum_univ_succ,ref_entry,leftIdx,rightIdx,mult,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,back_0223,back_0323,back_2123,back_3123,back_2302,back_2303,
    back_2321,back_2331,back_normal]
  field_simp
  ring

end Twisted.Pass.Band
end

import FamEndFrameRates

/-! First derivatives of all three functions in the bracket table.
Only the derivatives of m along A and V remain arbitrary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
open End8 (generatorI)
open Gauge9 (generatorJ)
open scoped ContDiff
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}

theorem smooth_k (hs : ContDiff ℝ ∞ L) (hd : den L x ≠ 0) :
    ContDiffAt ℝ ∞ (k L) x := by
  have hi := (hs.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_infty.mpr smooth_I)
  have ht : ContDiff ℝ ∞ (den L) := contDiff_const.sub hi
  exact contDiffAt_const.div ht.contDiffAt hd

theorem diff_m (ha : 0 < a) (p : ℝ) (hs : ContDiff ℝ ∞ L) (q : Label)
    (hd : den L q.val ≠ 0) : DifferentiableAt ℝ (m a p L) q.val := by
  have hj := contDiff_infty.mpr smooth_J
  have hw : ContDiff ℝ ∞ (fun y => (p,y,generatorJ y)) :=
    contDiff_const.prodMk (contDiff_id.prodMk hj)
  have ho := (contDiff_infty.mpr (smooth_omega ha)).comp hw
  have hb := (contDiff_infty.mpr (smooth_beta ha)).comp hw
  have hv := (ho.div_const 2).add ((hs.fderiv_right (m:=∞) (by simp)).clm_apply hj)
  have hm : ContDiffAt ℝ ∞ (m a p L) q.val :=
    (ho.contDiffAt.sub (hv.contDiffAt.mul (smooth_k hs hd))).div
      hb.contDiffAt (width_pos q a p).ne'
  exact hm.differentiableAt (by simp)

namespace Polar
variable (R : Polar a p L P F x) (q : Label) (hq : spin P x = q.val)
    (hd : den L q.val ≠ 0)
local notation "o" => (angular a p L q)
include R hq
theorem scalar_comp {f : X → ℝ} (hf : DifferentiableAt ℝ f q.val) (i : I4) :
    Scalar F i x (fun y => f (spin P y)) (fderiv ℝ f q.val (dirs a p L q.val i).2) := by
  rw [← hq] at hf ⊢
  have hp : DifferentiableAt ℝ (spin P) x := R.smoothP.snd.differentiableAt (by norm_num)
  refine ⟨hf.comp x hp,?_⟩
  change fderiv ℝ (f ∘ spin P) x (F i x) = _
  rw [fderiv_comp _ hf hp,ContinuousLinearMap.comp_apply,← R.dir_spin]
  rfl

theorem H_rate (i : I4) :
    Scalar F i x (fun y => H a p (spin P y)) (![0,0,o 1,o 2] i) := by
  have hs := R.scalar_comp q hq ((H_smooth a p 1).differentiable le_rfl q.val) i
  refine ⟨hs.diff,hs.eq.trans ?_⟩
  fin_cases i
  · exact map_zero _
  · exact A_H a p L q
  · rfl
  · rfl

include hd
theorem k_rate (i : I4) :
    Scalar F i x (fun y => k L (spin P y)) (![0,o 4,o 5,-o 3*o 6] i) := by
  have hs := R.scalar_comp q hq ((smooth_k R.smoothL hd).differentiableAt (by simp)) i
  refine ⟨hs.diff,?_⟩
  fin_cases i
  · exact hs.eq.trans (map_zero _)
  · exact hs.eq
  · exact hs.eq
  · have ht := R.dUk
    rw [hq] at ht
    exact ht

theorem m_rate (i : I4) :
    Scalar F i x (fun y => m a p L (spin P y))
      (![0,fderiv ℝ (m a p L) q.val (A L q.val),fderiv ℝ (m a p L) q.val (V a p L q.val),
        o 0*(o 3-2)-(o 6)^2] i) := by
  have hs := R.scalar_comp q hq (diff_m R.ha p R.smoothL q hd) i
  refine ⟨hs.diff,?_⟩
  fin_cases i
  · exact hs.eq.trans (map_zero _)
  · exact hs.eq
  · exact hs.eq
  · have ht := R.dUm
    rw [hq] at ht
    exact ht

end Polar
end Twisted.EndFrame
end

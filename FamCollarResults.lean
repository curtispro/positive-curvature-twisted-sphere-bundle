import FamCollarConvergence
import FamCollarProbe

/-! The full five-direction reference form and the four graph slopes
are continuous in the label. This identifies the genuine reference
probe and its value, including the A₃ entry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.FamCollar
open Geo PolarCalculation Weighted Filter Topology
variable {t : ℝ} (ht : regular t)

theorem eval_cont (u : R) : Continuous (fun q => atR ht q u) := by
  obtain ⟨f,hf,rfl⟩ := exists_liftR u
  obtain ⟨F,hF,he⟩ := hf
  have hc : Continuous (fun q : Label => (t,q.val)) := continuous_const.prodMk continuous_subtype_val
  have hd : Continuous (fun q : Label => F (t,q.val)) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro q
    exact (hF (t,q.val) ht).continuousAt.comp (f:=fun p : Label => (t,p.val)) hc.continuousAt
  simpa only [fun q => he t q ht,atR_lift] using hd

theorem rowA_cont (a b c : R) : Continuous (fun q => rowA ht q a b c) := by
  have hh := eval_cont ht
  exact (((hh (D b) |>.sub (continuous_const.mul (hh b))).sub (hh (U a))).div_const _).add
    ((continuous_const.mul (hh c)).div_const _)

theorem rowB_cont (a b c : R) : Continuous (fun q => rowB ht q a b c) := by
  have hh := eval_cont ht
  exact (((hh (D b) |>.sub (continuous_const.mul (hh b))).sub (hh (U a))).div_const _).sub
    ((continuous_const.mul (hh c)).div_const _)

theorem fixed_cont (z : Slice) : Continuous (fun q => areaTerm ht q z) := by
  have hh := eval_cont ht
  exact (((hh (intrinsic z)).add ((((hh (ba z)).pow 2).sub
    ((hh (aa z)).mul (hh (ca z)))).div_const _)).add ((((hh (bb z)).pow 2).sub
    ((hh (ab z)).mul (hh (cb z)))).div_const _)).div_const _

theorem entries_cont (a b c d : Label → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (i j : Weighted.Six) :
    Continuous (fun q => Probe.entries (a q) (b q) (c q) (d q) i j) := by
  have hu (k : Weighted.Six) : Continuous (fun q => ![-a q,d q,-c q,0,-b q,0] k) := by
    fin_cases k <;> simp <;> fun_prop
  by_cases hi : i = 5
  · simpa only [Probe.entries,hi,if_true] using hu j
  by_cases hj : j = 5
  · simpa only [Probe.entries,hi,hj,if_false,if_true] using hu i
  simp [Probe.entries,hi,hj,continuous_const]

include ht
theorem reference_cont : Continuous (fun q : Label => referenceProbe (t,q.val)) := by
  have he : (fun q : Label => referenceProbe (t,q.val)) = roundProbe First9.width ht := by
    funext p
    rw [referenceProbe,dif_pos (show (t,p.val) ∈ LabelExtension.regularLabels from ⟨ht,p.property⟩)]
  rw [he]
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  apply Probe.tendsto
  · intro u v
    exact tendsto_const_nhds
  · intro i j
    let z := physical First9.width
    exact (entries_cont (fun q => E1 ht q z) (fun q => E2 ht q z)
      (fun q => G1 ht q z) (fun q => G2 ht q z) (rowA_cont ht _ _ _) (rowB_cont ht _ _ _)
      (rowA_cont ht _ _ _) (rowB_cont ht _ _ _) i j).tendsto p
  · exact (fixed_cont ht (physical First9.width)).tendsto p

end Twisted.FamCollar
end



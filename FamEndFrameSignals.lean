import FamEndFrameDual

/-! Smooth input data for the two angular velocities in the twisted
coframe. Both the base label and the direction of differentiation
are permitted to vary with the shrinking perturbation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)
open scoped ContDiff

abbrev Signals := ℝ × ℝ × ℝ × ℝ

def signals (a p : ℝ) (L : X → ℝ) (x : X) : Signals :=
  (den L x,width a p x,omega a p x (generatorJ x),vert a p L x (generatorJ x))

def evalInputs (a : ℝ) (z : ℝ × X × X × ℝ × ℝ) : Signals :=
  let w := omega a z.1 z.2.1 z.2.2.1
  (1-z.2.2.2.1,beta a z.1 z.2.1 z.2.2.1,w,w/2+z.2.2.2.2)

theorem inputs_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (evalInputs a) := by
  have hz : ContDiff ℝ 2 (fun z : ℝ × X × X × ℝ × ℝ => (z.1,z.2.1,z.2.2.1)) := by fun_prop
  have hw := (smooth_omega ha 2).comp hz
  exact (contDiff_const.sub contDiff_snd.snd.snd.fst).prodMk
    (((smooth_beta ha 2).comp hz).prodMk
      (hw.prodMk ((hw.div_const 2).add contDiff_snd.snd.snd.snd)))

theorem smooth_I (n : ℕ) : ContDiff ℝ n generatorI := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [generatorI] <;> fun_prop

theorem smooth_J (n : ℕ) : ContDiff ℝ n generatorJ := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [generatorJ] <;> fun_prop

def readK (z : Signals) := 2 / z.1
def readM (z : Signals) := (z.2.2.1 - z.2.2.2 * readK z) / z.2.1

theorem constant_k (a : ℝ) : (readK ∘ signals a 0 (fun _ => 0)) = fun _ => 2 := by
  funext x
  simp [signals,den,readK]

theorem constant_m (a : ℝ) : (readM ∘ signals a 0 (fun _ => 0)) = fun _ => 0 := by
  funext x
  simp [signals,den,vert,readK,readM]

theorem initial {a : ℝ} (q : Label) : signals a 0 (fun _ => 0) q.val = (1,1,0,0) := by
  have h : omega a 0 q.val (generatorJ q.val) = 0 := by
    simp [omega,Coframe.i,generatorI,generatorJ,dotProduct,Fin.sum_univ_succ]
    ring
  simp [signals,h,vert,den,width_eq]

theorem readK_smooth : ContDiffAt ℝ 1 readK (1,1,0,0) :=
  contDiffAt_const.div contDiffAt_fst one_ne_zero

theorem readM_smooth : ContDiffAt ℝ 1 readM (1,1,0,0) :=
  (contDiffAt_snd.snd.fst.sub (contDiffAt_snd.snd.snd.mul readK_smooth)).div
    contDiffAt_snd.fst one_ne_zero

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
  {I : Type*} {f : Filter I} {N : I → ℕ} {z : I → J X} {x : J X}
  (hN : Tendsto N f atTop) (hz : Tendsto z f (𝓝 x))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

def shift (j : Bool) (n : ℕ) := Metric10.l (data Y n) j

include hN hz hs in
theorem moves (j : Bool) :
    Pass.Moves f z x (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)))
      (signals (u^2) 0 (fun _ => 0)) := by
  have hx := Pass.moves_fixed hz (show ContDiff ℝ 2 (id : X → X) from contDiff_id)
  have hi := Pass.moves_fixed hz (smooth_I 2)
  have hj := Pass.moves_fixed hz (smooth_J 2)
  let s : Side := if j then .plus else .minus
  have hI := Pass.dshift_moves Y hN hx hi hs s
  have hJ := Pass.dshift_moves Y hN hx hj hs s
  have he (n : ℕ) : shift Y j n = (Y.x n).normShift s (Y.τ n) := by cases j <;> rfl
  simp_rw [← he] at hI hJ
  have h := ((Pass.moves_const (decays.comp hN)).prod
    (hx.prod (hj.prod (hI.prod hJ)))).map (inputs_smooth (sq_pos_of_pos Y.hu))
  have hs₀ (v : X) : fderiv ℝ (fun _ : X => (0:ℝ)) v = 0 := (hasFDerivAt_const _ v).fderiv
  change Pass.Moves f z x _ (fun y => signals (u^2) 0 (fun _ => 0) y)
  simp only [signals,den,vert,hs₀,ContinuousLinearMap.zero_apply]
  exact h

end Twisted.EndFrame
end

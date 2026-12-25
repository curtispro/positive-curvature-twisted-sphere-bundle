import FamEndFrameSignals

/-! Transfer through local quotients. In the round limit both angular
velocities are constant even off the sphere, so all directional derivatives
converge to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)
open scoped ContDiff

variable {I : Type*} {f : Filter I} {N : I → ℕ} {y : I → Label} {q : Label}
  {v : I → X} {v₀ : X} (hN : Tendsto N f atTop) (hy : Tendsto y f (𝓝 q))
  (hv : Tendsto v f (𝓝 v₀))

theorem transfer {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : I → X → Z} {g : X → Z} {H : Z → ℝ} {b : ℝ}
    (h : Pass.Moves f (fun i => (((y i).val,v i),(0,0))) ((q.val,v₀),(0,0)) F g)
    (hd : ContDiffAt ℝ 1 H (g q.val))
    (he : H ∘ g = fun _ => b) :
    Tendsto (fun i => H (F i (y i).val)) f (𝓝 b) ∧
    Tendsto (fun i => fderiv ℝ (H ∘ F i) (y i).val (v i)) f (𝓝 0) := by
  have ht : Tendsto (fun i => F i (y i).val) f (𝓝 (g q.val)) := h.tends.fst_nhds.fst_nhds
  have hu : Tendsto (fun i => fderiv ℝ (F i) (y i).val (v i)) f
      (𝓝 (fderiv ℝ g q.val v₀)) := h.tends.fst_nhds.snd_nhds
  constructor
  · rw [← show H (g q.val) = b from congrFun he q.val]
    exact hd.continuousAt.tendsto.comp ht
  have hap : Continuous (fun w : (Z →L[ℝ] ℝ) × Z => w.1 w.2) := continuous_fst.clm_apply continuous_snd
  have hh := (hd.fderiv_right (m:=0) (by norm_num)).continuousAt.tendsto.comp ht
  have hl := (hap.tendsto _).comp (hh.prodMk_nhds hu)
  simp only [Function.comp_def] at hl
  have hc : fderiv ℝ H (g q.val) (fderiv ℝ g q.val v₀) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ (hd.differentiableAt le_rfl) (h.limit.differentiable (by norm_num) _),
      he,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  rw [hc] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually (hd.eventually (by norm_num))] with i hi
  rw [fderiv_comp _ (hi.differentiableAt le_rfl) ((h.smooth i).differentiable (by norm_num) _)]
  rfl

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
include hN hy hv in
theorem signal_limits (j : Bool) :
    Pass.Moves f (fun i => (((y i).val,v i),(0,0))) ((q.val,v₀),(0,0))
      (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)))
      (signals (u^2) 0 (fun _ => 0)) :=
  moves Y hN ((((continuous_subtype_val.tendsto q).comp hy).prodMk_nhds hv).prodMk_nhds
    tendsto_const_nhds) (fun i => ⟨y i,rfl⟩) j

include hN hy hv in
theorem angular_limits (j : Bool) :
    Tendsto (fun i => k (shift Y j (N i)) (y i).val) f (𝓝 2) ∧
    Tendsto (fun i => fderiv ℝ (k (shift Y j (N i))) (y i).val (v i)) f (𝓝 0) ∧
    Tendsto (fun i => m (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f (𝓝 0) ∧
    Tendsto (fun i => fderiv ℝ (m (u^2) (amplitude (N i)) (shift Y j (N i))) (y i).val
      (v i)) f (𝓝 0) := by
  have h := signal_limits hN hy hv Y j
  have hk := transfer h (H:=readK) (by rw [initial];exact readK_smooth) (constant_k _)
  have hm := transfer h (H:=readM) (by rw [initial];exact readM_smooth) (constant_m _)
  exact ⟨hk.1,hk.2,hm.1,hm.2⟩

include hN hy in
theorem den_limit (j : Bool) :
    Tendsto (fun i => den (shift Y j (N i)) (y i).val) f (𝓝 1) := by
  have h := signal_limits hN hy (tendsto_const_nhds (x:=(0:X))) Y j
  have ht : Tendsto (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (signals (u^2) 0 (fun _ => 0) q.val)) := h.tends.fst_nhds.fst_nhds
  rw [initial] at ht
  exact ht.fst_nhds

include hN hy in
theorem A_limit (j : Bool) :
    Tendsto (fun i => A (shift Y j (N i)) (y i).val) f (𝓝 (generatorI q.val)) := by
  have ht := ((smooth_I 0).continuous.tendsto q.val).comp
    ((continuous_subtype_val.tendsto q).comp hy)
  simpa only [Function.comp_def,inv_one,one_smul] using
    ((den_limit hN hy Y j).inv₀ one_ne_zero).smul ht

end Twisted.EndFrame
end

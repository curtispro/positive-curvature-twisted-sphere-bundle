import FamEndFrameLimits
import FamGauss

/-! The half-curvature is constant on every vertical circle. Its first
derivatives along the other two dual fields tend uniformly to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)
open scoped ContDiff

def H (a p : ℝ) (x : X) := gauss a p x / 2

theorem H_smooth (a p : ℝ) (n : ℕ) : ContDiff ℝ n (H a p) :=
  ((gauss_smooth a n).comp (f:=fun x => (p,x))
    (contDiff_const.prodMk contDiff_id)).div_const 2

theorem H_spin (a p s : ℝ) (q : Label) : H a p (End8.spinI s q).val = H a p q.val := by
  have hz : Glide.z (End8.spinI s q).val = Glide.z q.val := z_I s q.val
  have hw : Glide.W (End8.spinI s q).val = Glide.W q.val := by
    rw [← one_sub_z,hz,one_sub_z]
  simp only [H,gauss,hz,hw]

theorem A_H (a p : ℝ) (L : X → ℝ) (q : Label) :
    fderiv ℝ (H a p) q.val (A L q.val) = 0 := by
  have hd : HasDerivAt (fun s => (End8.spinI s q).val) (generatorI q.val) 0 :=
    (Geo.framePath_hasDerivAt 0 q 2).snd
  have ht : HasFDerivAt (H a p) (fderiv ℝ (H a p) q.val) (End8.spinI 0 q).val := by
    rw [End8.spinI_zero]
    exact ((H_smooth a p 1).differentiable le_rfl _).hasFDerivAt
  have he := ht.comp_hasDerivAt 0 hd
  simp only [Function.comp_def,H_spin] at he
  rw [A,map_smul,he.unique (hasDerivAt_const _ _),smul_zero]

variable {I : Type*} {f : Filter I} {N : I → ℕ} {y : I → Label} {q : Label}
  {v : I → X} {v₀ : X} (hN : Tendsto N f atTop) (hy : Tendsto y f (𝓝 q))
  (hv : Tendsto v f (𝓝 v₀))

include hN hy hv in
theorem H_limit (a : ℝ) :
    Tendsto (fun i => H a (amplitude (N i)) (y i).val) f (𝓝 2) ∧
    Tendsto (fun i => fderiv ℝ (H a (amplitude (N i))) (y i).val (v i)) f (𝓝 0) := by
  have hz : Tendsto (fun i => (((y i).val,v i),((0:X),(0:X)))) f (𝓝 ((q.val,v₀),(0,0))) :=
    (((continuous_subtype_val.tendsto q).comp hy).prodMk_nhds hv).prodMk_nhds tendsto_const_nhds
  have h := (Pass.moves_const (decays.comp hN)).prod
    (Pass.moves_fixed hz (show ContDiff ℝ 2 (id : X → X) from contDiff_id))
  have hc : ContDiff ℝ 1 (fun z : Params => H a z.1 z.2) := (gauss_smooth a 1).div_const 2
  exact transfer h hc.contDiffAt (by funext x; norm_num [H,gauss_round])

include hN hy in
theorem U_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => field a (amplitude (N i)) (y i).val) f (𝓝 (field a 0 q.val)) := by
  simpa only [Function.comp_def] using ((field_smooth ha 0).continuous.tendsto _).comp
    ((decays.comp hN).prodMk_nhds ((continuous_subtype_val.tendsto q).comp hy))

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
include hN hy in
theorem V_limit (j : Bool) :
    Tendsto (fun i => V (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (generatorJ q.val)) := by
  have h := signal_limits hN hy (tendsto_const_nhds (x:=(0:X))) Y j
  have ht : Tendsto (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (signals (u^2) 0 (fun _ => 0) q.val)) := h.tends.fst_nhds.fst_nhds
  rw [initial] at ht
  have hw : Tendsto (fun i => width (u^2) (amplitude (N i)) (y i).val) f (𝓝 1) :=
    ht.snd_nhds.fst_nhds
  have hv : Tendsto (fun i =>
      vert (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val (generatorJ (y i).val)) f
      (𝓝 0) := ht.snd_nhds.snd_nhds.snd_nhds
  have ha := sq_pos_of_pos Y.hu
  have hy' := (continuous_subtype_val.tendsto q).comp hy
  have hj := ((smooth_J 0).continuous.tendsto _).comp hy'
  have hα := ((smooth_alpha ha 0).continuous.tendsto _).comp
    ((decays.comp hN).prodMk_nhds (hy'.prodMk_nhds hj))
  have hz : alpha (u^2) 0 q.val (generatorJ q.val) = 0 := by
    simp [alpha,dotProduct,Fin.sum_univ_succ,generatorJ]
    ring
  simp only [Function.comp_def,hz] at hα
  have hl := (hw.inv₀ one_ne_zero).smul
    ((hj.sub (hα.smul (U_limit hN hy ha))).add (hv.smul (A_limit hN hy Y j)))
  simpa only [V,Function.comp_def,zero_smul,sub_zero,add_zero,inv_one,one_smul] using hl

end Twisted.EndFrame
end

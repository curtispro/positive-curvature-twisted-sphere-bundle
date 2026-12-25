import FamMovingLimit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Weighted Filter Topology
open ScaledBlocks (Vec)
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

def Xcol (d : Args) (s : ℝ) := d.2.1.1 + s • d.2.2.1
def Ycol (d : Args) (s : ℝ) := d.2.1.2 + s • d.2.2.2
def path (d : Args) (t : ℝ) : Packet := d.1.1 + t • d.1.2
def raw (d : Args) (s t : ℝ) := wedgeSquare (Xcol d s) (Ycol d s) (curv (path d t))
def areaAlong (d : Args) (s : ℝ) := gram (path d s) (Xcol d s) (Ycol d s)

variable {d : Args}

theorem raw_smooth (hd : Good d) :
    ContDiffAt ℝ 2 (Function.uncurry (raw d)) (0,0) := by
  have hz : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => path d r.2) (0,0) :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  have hx : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => Xcol d r.1) (0,0) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
  have hy : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => Ycol d r.1) (0,0) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
  have hC := curv_smooth hz (by simpa only [path,zero_smul,add_zero] using hd.1)
  refine wedge_smooth hx hy (A:=fun r i j =>
    wedgeEval (Xcol d r.1) (Ycol d r.1) (curv (path d r.2) i j))
    (fun i j => wedge_smooth hx hy (A:=fun r => curv (path d r.2) i j) ?_)
  intro k l
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hC i) j) k) l

theorem area_cont (d : Args) : ContinuousAt (areaAlong d) 0 := by
  have hz : ContDiffAt ℝ 2 (path d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hx : ContDiffAt ℝ 2 (Xcol d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hy : ContDiffAt ℝ 2 (Ycol d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact (gram_smooth hz hx hy).continuousAt

theorem coeff_formula (hd : Good d) (ha : areaAlong d 0 = 1)
    {a b : ℝ}
    (h₀ : Tendsto (fun s => raw d s 0 / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a))
    (h₁ : Tendsto (fun s => deriv (raw d s) 0 / s) (𝓝[≠] (0:ℝ)) (𝓝 b)) :
    coeff d = deriv (deriv (raw d 0)) 0 / 2 + a + b := by
  apply coeff_eq hd
  have hl : Tendsto (areaAlong d) (𝓝[≠] 0) (𝓝 1) := by
    rw [← ha]; exact (area_cont d).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (moving_limit (raw_smooth hd) h₀ h₁).div hl one_ne_zero
  rw [div_one] at hh
  exact hh.congr' (Eventually.of_forall fun s =>
    div_right_comm (raw d s s) (s^2) (areaAlong d s))

end Twisted.Pass
end

import FamCodaVanish
import FamRealMetricPencil
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem second_metric (hg : IsMetric g h) (c : Chart) (p a b w z : X) :
    secondD g c p a b w z = secondD g c p b a w z := by
  have H : DifferentiableAt ℝ (fderiv ℝ (coordinateForm g c)) p :=
    ((contDiff_infty.mp (hg.coordinateForm_smooth c) 2).fderiv_right
      (m:=1) (by norm_num)).differentiable le_rfl p
  have hdir (a b : X) : fderiv ℝ (fun y => firstD g c y a b w) p z =
      secondD g c p a b w z := by
    unfold firstD
    rw [(((H.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).clm_apply
      (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv]
    simp [secondD]
  rw [← hdir,← hdir,show (fun y => firstD g c y a b w) = (fun y => firstD g c y b a w)
    from funext fun _ => firstD_swap hg _ _ _ _ _]

theorem curvature_symm (hg : IsMetric g h) (c : Chart) (x i j k l : X) :
    PacketChart.R4 g h c x i j k l = PacketChart.R4 g h c x k l i j := by
  have hm (a b : X) : mixedGamma g c x a b = mixedGamma g c x b a := by
    funext w
    simp only [mixedGamma,firstD_swap hg]
    ring
  have hg' (a b r s : X) : gammaPair g h c x a b r s = gammaPair g h c x b a r s := by
    rw [gammaPair,gammaPair,hm a b]
  have hg'' (a b r s : X) : gammaPair g h c x a b r s = gammaPair g h c x a b s r := by
    rw [gammaPair_flip hg,hg' r s,gammaPair_flip hg]
  simp only [PacketChart.R4,curvLin,curvQuad,second_metric hg,PacketChart.second_swap hg,
    hg',hg'',gammaPair_flip hg]
  ring

end Twisted.Atlas.Leaf
end

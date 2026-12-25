import FamRealMetricLimit

/-! Smoothness of the regular coframe on the positive determinant locus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff

variable {a p ε b : ℝ} (ha : 0 < a) (G : Gluing a p) (hε : 0 < ε) (hb : 0 < b)

include ha hε hb in
theorem plane_B_smooth :
    ContDiff ℝ ∞ (fun z : Mix.Args => (plane G ε b z.1).B z.2.1 z.2.2) := by
  have hk := contDiff_infty.mpr (Mix.K_smooth ha p)
  have hf := forms_smooth ha G hε hb
  simp only [plane_B]
  exact (hf.sub (contDiff_snd.fst.fst.mul contDiff_snd.snd.fst)).sub
    ((hk.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
      (hk.comp (contDiff_fst.prodMk contDiff_snd.snd)))

include ha in
theorem plane_DE_smooth (ε b : ℝ) :
    ContDiff ℝ ∞ (fun z : Params × Params => (plane G ε b z.1).D z.2) ∧
      ContDiff ℝ ∞ (fun z : Params × Params => (plane G ε b z.1).E z.2) := by
  have ho : ContDiff ℝ ∞ (fun z : X × X => omega a p z.1 z.2) :=
    (contDiff_infty.mpr (smooth_omega ha)).comp
      (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have hL := (contDiff_infty.mpr G.leftSmooth).fderiv_right (m:=∞) (by simp)
  have hR := (contDiff_infty.mpr G.rightSmooth).fderiv_right (m:=∞) (by simp)
  have hP := contDiff_infty.mpr G.mapSmooth
  have hD := hP.fderiv_right (m:=∞) (by simp)
  have h := ramp_smooth
  have hj : ContDiff ℝ ∞ (fun z : X × X => beta a p z.1 z.2) :=
    (contDiff_infty.mpr (smooth_beta ha)).comp
      (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  simp only [plane_D,plane_E,tran,vertical,gamma,forward,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,vert,Mix.J_apply]
  constructor <;> fun_prop

include ha in
theorem plane_UV_smooth (ε b : ℝ) :
    ContDiff ℝ ∞ (fun z => (plane G ε b z).U) ∧
      ContDiff ℝ ∞ (fun z => (plane G ε b z).V) := by
  have hi : ContDiff ℝ ∞ (fun z => (plane G ε b z).I) := by
    change ContDiff ℝ ∞ (fun z : Params => ((0:ℝ),generatorI z.2))
    apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [generatorI] <;> fun_prop
  have hj : ContDiff ℝ ∞ (fun z => (plane G ε b z).J) := by
    change ContDiff ℝ ∞ (fun z : Params => ((0:ℝ),Gauge9.generatorJ z.2))
    apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Gauge9.generatorJ] <;> fun_prop
  obtain ⟨hd,he⟩ := plane_DE_smooth ha G ε b
  simp only [Plane.U,Plane.V]
  exact ⟨((he.comp (contDiff_id.prodMk hj)).smul hi).sub ((he.comp (contDiff_id.prodMk hi)).smul hj),
    ((hd.comp (contDiff_id.prodMk hi)).smul hj).sub ((hd.comp (contDiff_id.prodMk hj)).smul hi)⟩

include ha hε hb in
theorem plane_Z_smooth {x : Params} (ht : regular x.1) (ho : 0 < orient G x) :
    ContDiffAt ℝ ∞ (fun z => (plane G ε b z).Z) x := by
  have hh := plane_B_smooth ha G hε hb
  obtain ⟨hu,hv⟩ := plane_UV_smooth ha G ε b
  have hd := (hh.comp (contDiff_id.prodMk (hu.prodMk hu))).contDiffAt (x:=x)
  have hn := (hh.comp (contDiff_id.prodMk (hu.prodMk hv))).contDiffAt (x:=x)
  have hp := (plane_good G ε b ht ho).U_pos
  simp only [Plane.Z,Plane.along]
  exact hv.contDiffAt.sub ((hn.div hd hp.ne').smul hu.contDiffAt)

include ha hε hb in
theorem coform_smooth {z : Params × Params} (ht : regular z.1.1) (ho : 0 < orient G z.1) :
    ContDiffAt ℝ ∞ (fun w : Params × Params => coform G ε b w.1 w.2) z := by
  have h := plane_good G ε b ht ho
  have hh := plane_B_smooth ha G hε hb
  have aux (f : Params → Params) (hf : ContDiffAt ℝ ∞ f z.1)
      (hp : 0 < (plane G ε b z.1).B (f z.1) (f z.1)) :
      ContDiffAt ℝ ∞ (fun w : Params × Params =>
        (Real.sqrt ((plane G ε b w.1).B (f w.1) (f w.1)))⁻¹ * (plane G ε b w.1).B (f w.1) w.2) z := by
    have hu := hf.comp z (contDiffAt_fst (n:=∞))
    have hd := hh.contDiffAt.comp z (contDiffAt_fst.prodMk (hu.prodMk hu))
    have hn := hh.contDiffAt.comp z (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))
    exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').mul hn
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_snd.fst
  · exact aux (fun z => (plane G ε b z).U) (plane_UV_smooth ha G ε b).1.contDiffAt h.U_pos
  · exact aux (fun z => (plane G ε b z).Z) (plane_Z_smooth ha G hε hb ht ho) h.Z_pos
  · exact (contDiff_infty.mpr (Mix.K_smooth ha p)).contDiffAt

end Twisted.Metric10
end

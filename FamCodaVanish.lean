import FamCodaGauss
import FamRealMetricWedge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem along_sheet (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0)
    {u v : X} {a : ℝ} (hh : ∀ᶠ z : ℝ × ℝ in 𝓝 0, coeff g d F u v (sheet z.1 z.2) = a) :
    D₂ g d F 0 u v (e 0) (e 0) = 0 ∧ D₂ g d F 0 u v (e 0) (e 1) = 0 ∧
    D₂ g d F 0 u v (e 1) (e 0) = 0 ∧ D₂ g d F 0 u v (e 1) (e 1) = 0 := by
  have h₀ : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₁ : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : (fun r => deriv (fun s => coeff g d F u v (sheet r s)) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h₀.eventually (eventually_eventually_nhds.mpr hh)] with r hr
    have h' : Tendsto (fun s : ℝ => (r,s)) (𝓝 (0:ℝ)) (𝓝 (r,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hz : (fun s => coeff g d F u v (sheet r s)) =ᶠ[𝓝 0] fun _ => a := h'.eventually hr
    exact hz.deriv_eq.trans (deriv_const _ _)
  have hx : (fun s => coeff g d F u v (sheet s 0)) =ᶠ[𝓝 0] fun _ => a := h₀.eventually hh
  have hy : (fun s => coeff g d F u v (sheet 0 s)) =ᶠ[𝓝 0] fun _ => a := h₁.eventually hh
  have hc : D₂ g d F 0 u v (e 1) (e 0) = 0 := by
    rw [← along_twice hg hf]
    exact he.deriv_eq.trans (deriv_const _ _)
  rw [← pull_tt hg hf,← pull_xx hg hf,hx.deriv.deriv_eq,hy.deriv.deriv_eq,
    D₂_swap hg hf _ _ (e 0) (e 1),hc]
  simp

theorem Units.codazzi (hg : IsMetric g (inverseField g)) (hf : ContDiffAt ℝ 3 F 0)
    (hu : Units g d F) (hd : Dual g d F) (hp : Parallel g d F 0 (e 0) (e 1))
    (w : X) :
    let L := transD F 0
    let R := PacketChart.R4 g (inverseField g) d (F 0)
    R (L (e 0)) (L (e 1)) (L (e 0)) (L w) = 0 ∧
    R (L (e 0)) (L (e 1)) (L (e 1)) (L w) = 0 := by
  obtain ⟨a,b,h⟩ := hu.all_dual hd hg.variation w
  obtain ⟨a₀,_,a₁,a₂⟩ := along_sheet (d:=d) hg.variation hf
    (u:=e 0) (v:=w) (a:=a) (h.mono fun _ t => t.1)
  obtain ⟨b₀,b₁,_,_⟩ := along_sheet (d:=d) hg.variation hf
    (u:=e 1) (v:=w) (a:=b) (h.mono fun _ t => t.2)
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ t => t.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ t => t.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ t => t.2.2)
  have h3 : D₂ g d F 0 (e 1) (e 0) (e 0) w = 0 := by
    unfold D₂ D₁
    rw [coeff_swap hg.variation F (e 1) (e 0)]
    exact (h1 _ _).2
  dsimp only [PacketChart.R4]
  rw [gauss_four hg hf,gauss_four hg hf,h3,a₁,b₀,(h0 _ _).2,(h2 _ _).2,a₂,b₁,(h1 _ _).2]
  simp [pair,hp.ii,hp.ij,hp.ji,hp.jj]

end Twisted.Atlas.Leaf
end

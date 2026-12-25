import FamReference

/-! Pointwise convergence of slope polynomials implies convergence of
minima without controlling the unused entries of a curvature operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Weighted
open ScaledBlocks Filter Topology

structure Graph where
  p : Probe
  symm : ∀ v w, p.B v w = p.B w v
  pd : p.definite

namespace Graph

def poly (g : Graph) (v : schurSpace) :=
  g.p.fixed + g.p.B v.val v.val + 2 * mixedRow g.p.H v.val

instance : TopologicalSpace Graph := TopologicalSpace.induced poly inferInstance

theorem continuous_poly (v : schurSpace) : Continuous (fun g => poly g v) :=
  continuous_pi_iff.mp (show Continuous poly from continuous_induced_dom) v

theorem fixed : Continuous (fun g : Graph => g.p.fixed) := by
  simpa [poly] using continuous_poly 0

theorem row (v : schurSpace) :
    Continuous (fun g : Graph => mixedRow g.p.H v.val) := by
  convert ((continuous_poly v).sub (continuous_poly (-v))).div_const 4 using 1
  funext g
  simp [poly]
  ring

theorem bilinear (v w : schurSpace) : Continuous (fun g : Graph => g.p.B v.val w.val) := by
  convert ((((continuous_poly (v+w)).sub (continuous_poly v)).sub
    (continuous_poly w)).add fixed).div_const 2 using 1
  funext g
  simp only [poly,Submodule.coe_add,map_add,LinearMap.add_apply,g.symm w.val v.val]
  ring

local instance schurDualNorm : NormedAddCommGroup SchurDual := inferInstance
local instance schurDualSpace : NormedSpace ℝ SchurDual := inferInstance
local instance schurOpNorm : NormedAddCommGroup (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurOpSpace : NormedSpace ℝ (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurInvNorm : NormedAddCommGroup (SchurDual →L[ℝ] schurSpace) := inferInstance
local instance schurInvSpace : NormedSpace ℝ (SchurDual →L[ℝ] schurSpace) := inferInstance

theorem inverse (g : Graph) :
    ContinuousAt ContinuousLinearMap.inverse (schurOperator g.p.B) := by
  let e : schurSpace ≃L[ℝ] SchurDual :=
    LinearEquiv.toContinuousLinearEquiv (𝕜:=ℝ) (E:=schurSpace) (F:=SchurDual)
      ((LinearEquiv.ofBijective (schurMap g.p.B) (schur_bijective g.pd)).trans
        (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=schurSpace) (F':=ℝ)))
  have he : schurOperator g.p.B = (e : schurSpace →L[ℝ] SchurDual) := by ext; rfl
  rw [he]
  exact (contDiffAt_map_inverse (n:=0) e).continuousAt

theorem minimum_continuous : Continuous (fun g : Graph => g.p.value) := by
  have hB : Continuous (fun g : Graph => schurOperator g.p.B) :=
    continuous_clm_apply.mpr (fun v => continuous_clm_apply.mpr (bilinear v))
  have hL : Continuous (fun g : Graph => schurRight (mixedRow g.p.H)) :=
    continuous_clm_apply.mpr row
  have hI : Continuous (fun g : Graph => (schurOperator g.p.B).inverse) :=
    continuous_iff_continuousAt.mpr fun g => (inverse g).comp
      (f:=fun r : Graph => schurOperator r.p.B) hB.continuousAt
  exact fixed.sub (hL.clm_apply (hI.clm_apply hL))

theorem tendsto {I : Type*} {l : Filter I} {f : I → Graph} {g : Graph}
    (h : ∀ v : schurSpace, Tendsto (fun i => (f i).poly v) l (𝓝 (g.poly v))) :
    Tendsto (fun i => (f i).p.value) l (𝓝 g.p.value) := by
  have hh : Tendsto f l (𝓝 g) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_pi_nhds.mpr h
  exact (minimum_continuous.tendsto g).comp hh
end Graph
end Twisted.Weighted
end

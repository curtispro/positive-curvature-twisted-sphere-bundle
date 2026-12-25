import FamMovingGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Weighted Filter Topology
open ScaledBlocks (Vec)

open Geo.Koszul (PointVec wedgeSquare)

structure ReadMatrix (p : Probe) (m h : Packet) (L : PointVec →ₗ[ℝ] PureTrace.V) : Prop where
  invertible : (Matrix.of m.1).det ≠ 0
  metric : ∀ u v, inner m u v = PureTrace.dot (L u) (L v)
  background : ∀ u v, wedgeSquare u v (curv m) =
    p.B (transverse (wedge (L u) (L v))) (transverse (wedge (L u) (L v)))
  first : ∀ u v, deriv (fun s : ℝ => wedgeSquare u v (curv (m + s • h))) 0 =
    form p.H (wedge (L u) (L v))
  fixed : ∀ u v, L u = ![1,0,0,0] → L v = ![0,0,0,1] →
    deriv (deriv (fun s : ℝ => wedgeSquare u v (curv (m + s • h)))) 0 / 2 = p.fixed
  stationary : p.H 5 5 = 0

def follows (L : PointVec →ₗ[ℝ] PureTrace.V) (D : Columns) (v : schurSpace) :=
  L D.1.1 = ![1,0,0,0] ∧ L D.1.2 = ![0,0,0,1] ∧
  L D.2.1 = ![0,-v.val 2,v.val 1,0] ∧ L D.2.2 = ![0,v.val 0,v.val 4,0]

theorem ReadMatrix.coefficient {p : Probe} {L : PointVec →ₗ[ℝ] PureTrace.V}
    {d : Args} {v : schurSpace} (h : ReadMatrix p d.1.1 d.1.2 L)
    (hc : follows L d.2 v) : coeff d = FamCollar.graphPolynomial p v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have hx (s : ℝ) : L (Xcol d s) = graphA v s := by
    rw [Xcol,map_add,map_smul,h₁,h₃]
    funext i
    fin_cases i <;> simp [graphA]
  have hy (s : ℝ) : L (Ycol d s) = graphB v s := by
    rw [Ycol,map_add,map_smul,h₂,h₄]
    funext i
    fin_cases i <;> simp [graphB]
  have hm : gram d.1.1 d.2.1.1 d.2.1.2 = 1 := by
    simp [gram,h.metric,h₁,h₂,PureTrace.dot]
  have hg : Good d := ⟨h.invertible,hm.trans_ne one_ne_zero⟩
  have ha : areaAlong d 0 = 1 := by simpa [areaAlong,path,Xcol,Ycol] using hm
  have h₀ (s : ℝ) : raw d s 0 =
      p.B (transverse (graphZ v s)) (transverse (graphZ v s)) := by
    rw [raw,path,zero_smul,add_zero,h.background,hx,hy]; rfl
  have h' (s : ℝ) : deriv (raw d s) 0 = form p.H (graphZ v s) := by
    have hh := h.first (Xcol d s) (Ycol d s)
    rw [hx,hy] at hh
    exact hh
  have hf : deriv (deriv (raw d 0)) 0 / 2 = p.fixed := by
    apply h.fixed (Xcol d 0) (Ycol d 0)
    · simp [Xcol,h₁]
    · simp [Ycol,h₂]
  refine (coeff_formula (a:=p.B v.val v.val) (b:=2*mixedRow p.H v.val) hg ha ?_ ?_).trans ?_
  · simp_rw [h₀]
    exact graph_zero _ _
  · simp_rw [h']
    exact graph_first _ h.stationary _
  · rw [hf]; rfl

end Twisted.Pass
end

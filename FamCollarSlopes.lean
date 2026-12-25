import FamCollarResults

/-! The full graph jet on the interior band, directly from the family
of sectional curvatures, with moving labels and shrinking cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.FamCollar
open Geo Geo.Koszul Weighted Filter Topology PolarCalculation
variable {t ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : regular t) (q : Label)

def graphPolynomial (p : Probe) (v : schurSpace) :=
  p.fixed + p.B v.val v.val + 2 * mixedRow p.H v.val

theorem polynomial_cont (v : schurSpace) : Continuous (fun p => graphPolynomial p v) := by
  have hc : Continuous Probe.evals := continuous_induced_dom
  have hB : Continuous (fun p : Probe => p.B v.val v.val) :=
    (continuous_apply v.val).comp ((continuous_apply v.val).comp hc.fst)
  have hH (i j : Weighted.Six) : Continuous (fun p : Probe => p.H i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc.snd.fst)
  have hL : Continuous (fun p : Probe => mixedRow p.H v.val) := by
    simp only [mixedRow_apply]
    exact continuous_finset_sum _ fun i _ =>
      (((hH 5 i.castSucc).add (hH i.castSucc 5)).div_const 2).mul continuous_const
  exact (hc.snd.snd.add hB).add (continuous_const.mul hL)

def movingGraph (v : schurSpace) (s : ℝ) :=
  sec ht q (line hε hr First9.width s) (planeX t s (-v.val 2) (v.val 1))
    (planeY t s (v.val 0) (v.val 4)) / s^2

theorem moving_limit (hx : r < t) (hy : r < reflected t) (v : schurSpace) :
    Tendsto (movingGraph hε hr ht q v) (𝓝[≠] (0:ℝ))
      (𝓝 (graphPolynomial (referenceProbe (t,q.val)) v)) := by
  have hz : (t,q.val) ∈ LabelExtension.regularLabels := ⟨ht,q.property⟩
  have hpoly : graphPolynomial (referenceProbe (t,q.val)) v =
      physicalJet First9.width ht q (-v.val 2) (v.val 1) (v.val 0) (v.val 4) := by
    rw [referenceProbe,dif_pos hz]
    exact roundProbe_jet _ _ _ _ v.property
  rw [hpoly]
  refine (graph_limit ht q First9.width normalBlock (-v.val 2) (v.val 1) (v.val 0)
    (v.val 4)).congr' ?_
  filter_upwards [(roundLine_pos First9.width ht q).filter_mono nhdsWithin_le_nhds] with s hs
  have hg := line_agree hε hr hx hy First9.width s
  have hsym : ∀ i j, roundLine First9.width s i j = roundLine First9.width s j i := by
    rw [roundLine_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [movingGraph,sec,hg.riemann_eq ht q,Geo.riemann_eq ht q _ hsym hs]
  simp only [area,graphPair,hg.self_of_nhds ht q,roundLine_eq]
  rfl

theorem moving_slopes {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    (v : schurSpace) :
    Tendsto (fun z : I × Label =>
      limUnder (𝓝[≠] (0:ℝ)) (movingGraph (ha z.1) (hb z.1) ht z.2 v))
      (l ×ˢ 𝓝 q) (𝓝 (graphPolynomial (referenceProbe (t,q.val)) v)) := by
  have hc : Continuous (fun p : Label => graphPolynomial (referenceProbe (t,p.val)) v) :=
    (polynomial_cont v).comp (reference_cont ht)
  refine ((hc.tendsto q).comp tendsto_snd).congr' ?_
  have h₁ := hs.eventually (gt_mem_nhds ht.1)
  have h₂ := hs.eventually (gt_mem_nhds (reflected_regular ht).1)
  filter_upwards [tendsto_fst.eventually h₁,tendsto_fst.eventually h₂] with z hx hy
  exact (moving_limit (ha z.1) (hb z.1) ht z.2 hx hy v).limUnder_eq.symm

end Twisted.FamCollar
end




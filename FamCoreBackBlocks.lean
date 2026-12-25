import FamCoreBackUniform
/- The two oriented minors, in the actual orthonormal basis at a core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


lemma baseLinear_zero (a p : ℝ) (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    baseLinear a p c x (Atlas.e i) = 0 := by
  have hv : Atlas.e i 0=0 ∧ Atlas.e i 1=0 := by fin_cases i <;> simp [Atlas.e] at *
  have ht := baseLinear_norm a p c x (Atlas.e i)
  simp only [hv.1,hv.2,stretchTerm,baseZ_zero c x hi] at ht
  norm_num at ht
  ext k
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (baseLinear a p c x (Atlas.e i) 0),
    sq_nonneg (baseLinear a p c x (Atlas.e i) 1)]

lemma base_linear (a p : ℝ) (c : Chart) (x v : X) :
    baseLinear a p c x v =
      v 0 • baseLinear a p c x (Atlas.e 0) + v 1 • baseLinear a p c x (Atlas.e 1) := by
  have h : (∑ i, v i • Atlas.e i) = v := by ext; simp [Finset.sum_apply,Atlas.e]
  conv_lhs => rw [← h,map_sum]
  simp [Fin.sum_univ_four,baseLinear_zero a p c x (i:=2) (by decide),
    baseLinear_zero a p c x (i:=3) (by decide)]

lemma minor1 (a p : ℝ) (c : Chart) (x v w : X) :
    wedge (coreBasis a p c x v) (coreBasis a p c x w) 1 =
      detB a p c x * PureTrace.normalMinor v w := by
  change baseLinear a p c x v 0 * baseLinear a p c x w 1 -
    baseLinear a p c x v 1 * baseLinear a p c x w 0 = _
  rw [base_linear _ _ _ _ v,base_linear _ _ _ _ w]
  simp [detB,area,PureTrace.normalMinor]
  ring

lemma minor0 (a p : ℝ) (c : Chart) (x v w : X) :
    wedge (coreBasis a p c x v) (coreBasis a p c x w) 0 =
      scale c x * PureTrace.baseMinor v w := by
  simp [wedge,coreBasis,PureTrace.normalMinor,PureTrace.baseMinor,← scale_eq]
  linear_combination (v 2*w 3-v 3*w 2) * Real.sq_sqrt (scale_pos c x).le

lemma block_chart {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (v w : X) :
    block a p c x (transverse (wedge (coreBasis a p c x v) (coreBasis a p c x w))) =
      chartForm a p c x (PureTrace.normalMinor v w) (PureTrace.baseMinor v w) := by
  rw [block]
  simp only [Weighted.transverse,Matrix.cons_val_zero,Matrix.cons_val_one,minor1,minor0]
  rw [mul_div_cancel_left₀ _ h.2,mul_div_cancel_left₀ _ (scale_pos c x).ne']

end Twisted.Metric10.CoreBack
end

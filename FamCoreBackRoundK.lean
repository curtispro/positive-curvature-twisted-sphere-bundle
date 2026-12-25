import FamCoreBackRound
/- On the zero-amplitude core the tangential curvature is 4 in unit area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

variable {a : ℝ} (ha : 0 < a) (c : Chart) {x : X} (hx : Atlas.w x=0)

include ha hx

lemma contraction0 {i j k l : I4} (hi : i.val < 2) (hj : j.val < 2)
    (_hk : k.val < 2) (_hl : l.val < 2) :
    contract (pol a 0) (inverseField (pol a 0)) c x i j k l =
    r x ^ 2 * (christoffel (pol a 0) c x i j 0 * christoffel (pol a 0) c x k l 0+
      christoffel (pol a 0) c x i j 1 * christoffel (pol a 0) c x k l 1) := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  have h₂ : 2≤(2:I4).val := by decide
  have h₃ : 2≤(3:I4).val := by decide
  simp [contract,Fin.sum_univ_four,zero_inv a c hx h₀,zero_inv a c hx h₁,
    gamma_bb ha 0 c hx hi hj h₂,gamma_bb ha 0 c hx hi hj h₃,Dsq]
  ring

lemma contract_diff :
    contract (pol a 0) (inverseField (pol a 0)) c x 0 1 1 0 -
    contract (pol a 0) (inverseField (pol a 0)) c x 0 0 1 1 =
      r x^2*((partialD 0 f x)^2+(partialD 1 f x)^2)/2 := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  rw [contraction0 ha c hx h₀ h₁ h₁ h₀,contraction0 ha c hx h₀ h₀ h₁ h₁]
  simp only [christoffel,dg_bb ha 0 c hx h₀ h₀,dg_bb ha 0 c hx h₀ h₁,dg_bb ha 0 c hx h₁ h₀,
    dg_bb ha 0 c hx h₁ h₁,base_diag a c h₀,base_diag a c h₁,base_zero,base_zero',pd_const]
  ring

lemma base_curvature : tensor a 0 c x 0 1 0 1 = 4*f x^2 := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  unfold tensor curvature
  rw [add_sub_assoc,contract_diff ha c hx,dd_bb ha 0 c hx h₁ h₀,
    dd_bb ha 0 c hx h₀ h₁,dd_bb ha 0 c hx h₁ h₁,dd_bb ha 0 c hx h₀ h₀]
  simp only [base_diag a c h₀,base_diag a c h₁,base_zero,base_zero',pd_const,Dz h₀,Dz h₁]
  rw [pd2_f h₀,pd2_f h₁,pd_f h₀,pd_f h₁]
  have hp := rpos x
  unfold f
  field_simp
  unfold r
  ring

end Twisted.Metric10.CoreBack
end

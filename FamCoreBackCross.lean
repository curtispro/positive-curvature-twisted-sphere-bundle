import FamCoreBackContract
/- The mixed tensor is the alternating product of the two area forms.
   In particular, every plane spanned by a tangent and a normal is flat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def tensor (a p : ℝ) (c : Chart) (x : X) := curvature (pol a p) (inverseField (pol a p)) c x
def curl (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  partialD i (Q a p c j) x - partialD j (Q a p c i) x + 2*U a p c i j x

lemma curl_swap (a p : ℝ) (c : Chart) (i j : I4) (x : X) :
    curl a p c j i x = -curl a p c i j x := by unfold curl U;ring

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include ha hx

lemma mixed (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    tensor a p c x i m j n = curl a p c i j x * A n m / 2 := by
  unfold tensor curvature
  rw [dd_swap a p c x j m,dd_bn ha p c hx hj hm,dd_bn ha p c hx hi hn,
    dd_nn p c hx hm hn,dd_bb ha p c hx hi hj,cont_flip p c i n j m,cont_mix ha p c hx hi hj hn hm,
    cont_null ha p c hx hm hn,(baseB a p c i j).zero (smoothBase ha p c i j) hm,pd_const,
    pdP c x i j,Dswap m n,Aswap m n]
  simp only [Dz hi,Az hi,Dz hj,Az hj]
  unfold curl
  ring

lemma mixed_pure (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    tensor a p c x i j m n = curl a p c i j x * A n m := by
  unfold tensor curvature
  rw [dd_bn ha p c hx hj hm,dd_bn ha p c hx hi hn,
    dd_bn ha p c hx hj hn,dd_bn ha p c hx hi hm,
    cont_mix ha p c hx hi hj hn hm,cont_mix ha p c hx hi hj hm hn,
    Dswap m n,Aswap m n]
  simp only [Dz hi,Az hi,Dz hj,Az hj]
  unfold curl
  ring

lemma pure_normal :
    tensor a p c x 2 3 2 3 = 37*K c x := by
  unfold tensor curvature
  have h₂ : 2 ≤ (2:I4).val := by decide
  have h₃ : 2 ≤ (3:I4).val := by decide
  rw [dd_nn p c hx h₃ h₂,dd_nn p c hx h₂ h₃,dd_nn p c hx h₃ h₃,dd_nn p c hx h₂ h₂,
    cont_normal ha p c hx h₂ h₃,cont_normal ha p c hx h₂ h₂,dzP c h₂,dzP c h₃]
  simp [D,innerF,Atlas.e,pd_const]
  ring

omit ha hx in
lemma sym_inv (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    inverseField (pol a p) c x i j = inverseField (pol a p) c x j i :=
  inverseField_symm_at (fun i j => pol_sym a p c x j i) i j

omit hx in
lemma interchange (x : X) (i j k l : I4) :
    tensor a p c x k l i j = tensor a p c x i j k l := by
  have ht (i j : I4) : ContDiff ℝ ∞ (fun y => pol a p c y i j) :=
    (((tr_smooth ha p c _).sub (tr_smooth ha p c _)).sub (tr_smooth ha p c _)).div_const _
  have he (i j k l : I4) :
      ddg (pol a p) c x j i l k = ddg (pol a p) c x i j k l := by
    rw [dd_swap]
    exact pd_swap (ht i j) x k l
  have hc (i j k l : I4) :
      contract (pol a p) (inverseField (pol a p)) c x j i l k =
      contract (pol a p) (inverseField (pol a p)) c x i j k l := by
    simp only [contract,gamma_swap a p c x i j,gamma_swap a p c x k l]
  unfold tensor curvature
  rw [he i l j k,he j k i l,he j l i k,he i k j l,hc j k i l,hc i k j l,
    contract_interchange _ (sym_inv a p c x) j k i l]
  ring

end Twisted.Metric10.CoreBack
end

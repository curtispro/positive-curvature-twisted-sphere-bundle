import FamCoreBackInverse
/- Exact normal contractions of the two Christoffel symbols. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def U (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  scale c x * (W a p c x (Atlas.e i)*radial c x (Atlas.e j) -
    radial c x (Atlas.e i)*W a p c x (Atlas.e j))

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include ha hx

lemma cont_null (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (i j : I4) :
    contract (pol a p) (inverseField (pol a p)) c x i j m n = 0 := by
  simp [contract,gamma_nn ha p c hx hm hn]

omit ha hx in
lemma cont_flip (i j k l : I4) :
    contract (pol a p) (inverseField (pol a p)) c x i j l k =
    contract (pol a p) (inverseField (pol a p)) c x i j k l := by
  simp only [contract,gamma_swap a p c x k l]

lemma cont_mix (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    contract (pol a p) (inverseField (pol a p)) c x i m j n =
      T a p c i j x * D m n + U a p c i j x * A m n := by
  have h₀ (k : I4) (hk : k.val < 2) :
      christoffel (pol a p) c x i m k = 0 := by
    rw [gamma_bn ha p c hx hi hm k,Dswap k m,Aswap k m,Dz hk,Az hk];ring
  have h (k : I4) (hk : 2 ≤ k.val) :
      (∑ l, christoffel (pol a p) c x i m k * inverseField (pol a p) c x k l *
        christoffel (pol a p) c x j n l) =
      christoffel (pol a p) c x i m k * (1/scale c x) * christoffel (pol a p) c x j n k := by
    simp [normal_inv a p c hx hk,ite_div,mul_ite,ite_mul]
  rw [contract,Fin.sum_univ_four,h 2 (by decide),h 3 (by decide)]
  simp only [h₀ 0 (by decide),h₀ 1 (by decide),zero_mul,Finset.sum_const_zero,zero_add,
    gamma_bn ha p c hx hi hm,gamma_bn ha p c hx hj hn]
  have hS := scale_pos c x
  have m' : m = 2 ∨ m = 3 := by fin_cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hm
  have n' : n = 2 ∨ n = 3 := by fin_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hn
  rcases m' with rfl|rfl <;> rcases n' with rfl|rfl <;>
    simp [D,A,innerF,areaF,Atlas.e,T,U,P,Q] <;> field_simp <;> ring

lemma cont_normal (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (i j : I4) :
    contract (pol a p) (inverseField (pol a p)) c x m n i j = 0 := by
  simp [contract,gamma_nn ha p c hx hm hn]

omit ha hx in
lemma pdP (c : Chart) (x : X) (i j : I4) :
    partialD i (P c j) x = partialD j (P c i) x := by
  have h := pd_swap (scale_smooth c) x i j
  rw [pd_scale,pd_scale,pd_mul contDiff_const (smoothP _ _),pd_mul contDiff_const (smoothP _ _),
    pd_const,pd_const] at h
  linarith

end Twisted.Metric10.CoreBack
end

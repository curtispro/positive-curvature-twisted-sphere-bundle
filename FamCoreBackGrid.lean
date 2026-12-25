import FamCoreBackBlocks
/- The six by six matrix of the unperturbed tensor in affine coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

open CoreRow (sign Four lead tail quad)

def grid (T : Four) (i j : Six) := T (lead i) (tail i) (lead j) (tail j)

lemma as_grid {T : Four} (hl : ∀ i j k l, T j i k l = -T i j k l)
    (hr : ∀ i j k l, T i j l k = -T i j k l) (v w : X) :
    quad T v w v w = Weighted.form (grid T) (wedge v w) := by
  have he : CoreRow.matrix T LinearMap.id = grid T := by
    ext i j; simp [CoreRow.matrix,quad,Atlas.e,mul_ite,grid]
  rw [← he]
  exact CoreRow.quad_wedge hl hr LinearMap.id v w

def EvenAt (T : Four) : Prop :=
  ∀ i j k l, T i j k l = sign i * sign j * sign k * sign l * T i j k l

lemma parity {g h : Atlas.Tensor} {c : Chart} {x : X} (d : CoreRow.Parity g h c x) :
    EvenAt (curvature g (inverseField g) c x) := by
  have hz : CoreRow.Parity g 0 c x :=
    ⟨d.metric,zero_variation,d.core,d.fixed,Eventually.of_forall (by simp [CoreRow.reflT]),by simp⟩
  have he (s : ℝ) : family g 0 0 s = g := by ext;simp [family]
  intro i j k l
  simpa only [CoreRow.R,he] using hz.R_pm i j k l

lemma mixed_off {T : Four} (hp : EvenAt T) (i j : Six) (hi : i.val<2) (hj : 2 ≤ j.val) :
    grid T i j = 0 := by
  have h := hp (lead i) (tail i) (lead j) (tail j)
  have he : sign (lead i)*sign (tail i)=1 := by
    fin_cases i <;> simp [lead,tail,sign] at *
  have hf := CoreRow.mixed_sign j hj
  rw [neg_mul_neg] at hf
  rw [he,one_mul,hf] at h
  unfold grid; linarith

lemma left_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    tensor a p c x j i k l = -tensor a p c x i j k l :=
  curvature_swap_first _ (sym_inv a p c x) i j k l
lemma right_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    tensor a p c x i j l k = -tensor a p c x i j k l :=
  curvature_swap_last _ _ _ _ i j k l

def entries (b f t : ℝ) : Six → Six → ℝ :=
  ![![b,-t,0,0,0,0],![-t,f,0,0,0,0],![0,0,0,0,t/2,0],![0,0,0,0,0,t/2],
    ![0,0,t/2,0,0,0],![0,0,0,t/2,0,0]]

lemma mixed_grid {a : ℝ} (ha : 0<a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    grid (tensor a p c x) i j =
      entries (tensor a p c x 0 1 0 1) (37*K c x) (curl a p c 0 1 x) i j := by
  have hz (i : I4) : curl a p c i i x=0 := by linarith [curl_swap a p c i i x]
  have ht {i j m n : I4} (hi : i.val<2) (hj : j.val<2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :=
    mixed ha p c hx hi hj hm hn
  fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | exact absurd hj (by decide) |
    (simp (disch:=decide) [grid,lead,tail,entries,left_swap a p c x 1 3,
      right_swap a p c x _ _ 1 3,ht,hz,curl_swap a p c 0 1 x,A,areaF,Atlas.e] <;> ring)

end Twisted.Metric10.CoreBack
end

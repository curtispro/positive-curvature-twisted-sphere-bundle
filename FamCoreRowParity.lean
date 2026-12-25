import FamCoreRowFlip
/- Reflection fixes the background length to second order.
   The actual tangential end variation changes sign. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


lemma flip_round (c : Chart) (x v : X) :
    RoundAtlas.cart c (flip x) (flip v) = RoundAtlas.cart c x v := by
  simp [RoundAtlas.cart,flip_dB,flip_B,flip_D,flip_square,σ₀,σ₂,flip_apply,sign]

lemma flip_round_length (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    eval RoundAtlas.extended c (flip x) (flip v) (flip v) = eval RoundAtlas.extended c x v v := by
  have eq {y : X} (hy : chartDepth c y < 1) (u : X) :
      eval RoundAtlas.extended c y u u = RoundAtlas.cart c y u := by
    by_cases h : Atlas.w y = 0
    · exact RoundAtlas.cart_core c h u
    · rw [RoundAtlas.eval_regular c h]
      exact RoundAtlas.cart_eq c h hy u
  rw [eq ((flip_depth c x).trans_lt hx),eq hx,flip_round]

lemma flip_conn (a p : ℝ) (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    connLength a p c (flip v) (flip x) = connLength a p c v x := by
  have hz : baseZ c (flip x) (flip v)=baseZ c x v := by
    simp [baseZ,flip_horizontal,flip_sec]
  simp [connLength,stretchTerm,spinC,flip_round_length c hx,flip_square,flip_horizontal,
    flip_sec,hz,iB,jB,flip_B,flip_dB,σ₁,σ₂]

def endTensor (c : Chart) := if c.2 then tensorPlus else tensorMinus

def tang (a p : ℝ) : Atlas.Tensor :=
  fun c x i j => Lift.cartesian a p (endTensor c) c x (Pi.single i 1) (Pi.single j 1)

lemma tang_zero (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0) (i j : I4) :
    tang a p c x i j = 0 := by
  simp [tang,Lift.cartesian,Core.normal_zero c hx]

lemma flip_tang (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    sign i * sign j * tang a p c (flip x) i j = - tang a p c x i j := by
  have he (i : I4) : sign i • Lift.horizontal a p c (flip x) (Pi.single i 1) =
      Lift.horizontal a p c x (Pi.single i 1) := by
    change _ • baseLinear a p c (flip x) _ = _
    rw [← map_smul,← flip_single]
    change Lift.horizontal a p c (flip x) (flip _) = _
    rw [Lift.horizontal,flip_sec,flip_horizontal]; rfl
  rw [tang,tang,Lift.cartesian,Lift.cartesian,flip_normal,flip_label]
  conv_rhs => rw [← he i,← he j]
  simp only [map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma tang_germ (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, Lift.tangential a p c y i j = tang a p c y i j := by
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1/4 by rw [chartDepth_zero c hx]; norm_num))] with y hy i j
  exact Lift.local_eq a p c hy (Pi.single i 1) (Pi.single j 1)

end Twisted.Metric10.CoreRow
end

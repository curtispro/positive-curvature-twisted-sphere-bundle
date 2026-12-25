import FamCoreBackResult
/- Every correction to the physical Cartesian end tensor vanishes in
   the same open strip, at every return index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
open scoped ContDiff ComplexConjugate


variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

lemma correction_zero {φ : SpinFlow} {f g : Label → ℝ} (U : Solution φ f)
    (V : Solution φ g) {t : ℝ} (ht : t < 1/4 ∨ Real.pi-t < 1/4)
    (q : Label) : Return7.correction U V t q = 0 := by
  rcases ht with ht|ht
  · obtain ⟨_,_,hl,hr⟩ := left_profiles ht
    simp [Return7.correction,hl,hr]
  · obtain ⟨_,_,hl,hr⟩ := right_profiles (t:=t) (by linarith)
    simp [Return7.correction,hl,hr]

lemma end_time {c : Chart} {x : X} (hw : Atlas.w x ≠ 0)
    (hx : chartDepth c x ≤ First9.width) :
    time c x ≤ First9.width ∨ Real.pi - time c x ≤ First9.width := by
  rw [chartDepth_eq c hw] at hx
  split at hx
  · exact Or.inr hx
  · exact Or.inl hx

lemma extra_zero (a p : ℝ) (A : ℝ → Label ≃ Label) (c : Chart) {x : X}
    (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    Mix.extra a p A c x i j = 0 := by
  by_cases hw : Atlas.w x = 0
  · simp [Mix.extra,Mix.pullback,hw]
  have hv := Mix.value_zero a p First9.width_spec.1 First9.width_spec.2.1
    (time_regular c hw) (end_time hw hx) (inverseLabel A c x hw)
  simp only [Mix.extra,Mix.pullback,if_neg hw,inverseMap_eq A c hw,hv,LinearMap.zero_apply]

lemma fill_on (G : Gluing a p) {d : ℝ}
    (h : Return (flow a p) (τ a p) (δ a p) d) (c : Chart) {x : X}
    (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    G.first ha hf hi h c x i j = Lift.tangential a p c x i j := by
  by_cases hw : Atlas.w x = 0
  · exact (G.first_germ ha hf hi h c x hw).self_of_nhds i j
  have ht : time c x < 1/4 ∨ Real.pi-time c x < 1/4 :=
    (end_time hw hx).imp (fun h => h.trans_lt First9.width_spec.2.1)
      (fun h => h.trans_lt First9.width_spec.2.1)
  have hc := correction_zero (G.solL h) (G.solR h) ht (inverseLabel A c x hw)
  simp only [Gluing.first,fill,Pi.add_apply,OrbitCoordinates.square,coords,
    (angular ha p hf hi).read_known c hw,OrbitCoordinates.inChart,OrbitPoint.move,hc,zero_mul,add_zero]

open Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem chosen (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    e.first n c x i j = Lift.tangential (u^2) (amplitude n) c x i j := by
  have h := fill_on (sq_pos_of_pos (Y.x n).hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (returns (sq_pos_of_pos (Y.x n).hu) (Glide.large n)) c hx i j
  rw [Adaptive.Active.first,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,extra_zero _ _ _ c hx,add_zero]
  exact h

theorem window (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j = Lift.tangential (u^2) (amplitude n) c y i j := by
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact chosen e n c hy.le

end Twisted.Metric10.PolarFirst
end

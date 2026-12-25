import FamCoreRowPull
/- Two jet symmetries of the chosen metric and its first variation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


structure Parity (g h : Atlas.Tensor) (c : Chart) (x : X) : Prop where
  metric : IsMetric g (inverseField g)
  variation : Variation h
  core : Atlas.w x = 0
  fixed : Jets (reflT g) g c x
  anti : ∀ᶠ y in 𝓝 x, ∀ i j, reflT h c y i j = -h c y i j
  zero : ∀ i j, h c x i j = 0

variable {g h : Atlas.Tensor} {c : Chart} {x : X}

lemma anti_tang {a p : ℝ} (hx : Atlas.w x = 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j) :
    (∀ᶠ y in 𝓝 x, ∀ i j, reflT h c y i j = -h c y i j) ∧ ∀ i j, h c x i j = 0 := by
  have hf : Tendsto flip (𝓝 x) (𝓝 x) := (flip.continuous.tendsto x).trans
    (by rw [flip_at_core hx])
  have hm : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = tang a p c y i j := by
    filter_upwards [he,tang_germ a p c hx] with y hy ht i j
    rw [hy,ht]
  constructor
  · filter_upwards [hm,hf.eventually hm] with y hy ht i j
    rw [reflT,ht,hy,flip_tang]
  · intro i j
    rw [hm.self_of_nhds,tang_zero a p c hx]

lemma chosen {u ρ B ε b : ℝ} {Q : ℕ → ℝ → Prop} {Y : Schedule.Spin.Adaptive u ρ B Q}
    (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b)
    (c : Chart) (hx : Atlas.w x = 0) :
    Parity (e.background n ε b) (e.first n) c x := by
  have hg := e.background_metric n hε hb
  obtain ⟨ha,hz⟩ := anti_tang hx (e.core n c x hx)
  refine ⟨hg,e.variation n,hx,diagonal_jets c (reflected_sym c (hg.symmetry c)) (hg.symmetry c) ?_,ha,hz⟩
  exact reflect_diag (sq_pos_of_pos Y.hu) (e.diffeo n).2
    ((Y.x n).tiltEnds (Schedule.Spin.Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (Schedule.Spin.Adaptive.Active.bound Y n)) hε hb c hx

namespace Parity
variable (d : Parity g h c x)

include d

lemma pencil_jets : Jets (reflT (family g h 0 1)) (family g h 0 (-1)) c x := by
  intro i j
  have hs : ContDiff ℝ ∞ (fun y => h c y i j) := contDiff_infty.mpr (d.variation.smooth c i j)
  have ht : ContDiff ℝ ∞ (fun y => family g h 0 1 c y i j) :=
    contDiff_infty.mpr ((Variation.family_tensor d.metric.variation d.variation zero_variation 1).smooth c i j)
  have he : (fun y => family g h 0 (-1) c y i j) = fun y => g c y i j - h c y i j := by
    ext; simp [family,sub_eq_add_neg]
  rw [he]
  refine ((d.fixed i j).sub (JetEq.refl x hs)).congr (contDiff_const.mul (ht.comp flip.contDiff)) ?_
  filter_upwards [d.anti] with y hy
  have hy' := hy i j
  simp only [reflT,family,Pi.zero_apply,mul_zero,add_zero,one_mul,mul_add] at *
  rw [hy',sub_eq_add_neg]

lemma frozen (s : ℝ) : family g h 0 s c x = g c x := by
  ext; simp [family,d.zero]

lemma inv_frozen (s : ℝ) : inverseField (family g h 0 s) c x = inverseField g c x := by
  unfold inverseField matrixAt
  rw [d.frozen s]

lemma inv_fixed (i j : I4) :
    sign i * sign j * inverseField g c x i j = inverseField g c x i j := by
  let A : Matrix I4 I4 ℝ := Matrix.of fun i j => sign i * sign j * inverseField g c x i j
  have hg (i j : I4) : sign i * sign j * g c x i j = g c x i j := by
    simpa only [reflT,flip_at_core d.core] using (d.fixed i j).eq
  have he : matrixAt g c x * A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    calc
      _ = sign i * sign j * ∑ k, g c x i k * inverseField g c x k j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        change g c x i k * (sign k * sign j * inverseField g c x k j) = _
        conv_lhs => rw [← hg i k]
        calc
          _ = sign k*sign k * (sign i * sign j * (g c x i k * inverseField g c x k j)) := by ring
          _ = _ := by rw [flip_sign,one_mul]
      _ = _ := by rw [d.metric.inverse]; split <;> simp_all [flip_sign]
  exact congrArg (fun M : Matrix I4 I4 ℝ => M i j) (Matrix.inv_eq_right_inv he).symm

end Parity

end Twisted.Metric10.CoreRow
end

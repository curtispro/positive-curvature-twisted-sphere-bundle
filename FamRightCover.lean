import FamRightRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Twisted.LeafChart
open Atlas Weighted Filter Topology LabelExtension Hopf Hopf.AngularCharts

structure Cover (d : Data) (κ C R : ℝ) (P : Probe.Domain → Probe) : Prop where
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe d.g d.h₁ κ C c p)
  raw : ∀ t, regular t → ∀ q c p, SamePoint (d.b.chart t q) (d.b.point t q) c p →
    p ∈ Metric.closedBall (0 : X) 1 → Nonempty (Raw d c p (P (t,q.val)))
  fixed_eq : ∀ t, regular t → ∀ q : Label, (P (t,q.val)).fixed = fixed d t q
  bound : ∀ t, regular t → ∀ q : Label, |(P (t,q.val)).fixed| ≤ R
  symm : ∀ t, regular t → ∀ q : Label, ∀ u v, (P (t,q.val)).B u v = (P (t,q.val)).B v u
  patches : ∀ t, regular t → ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
    Nonempty (Weights κ C η (Probe.side i (P (s,q.val))))

namespace Cover
variable {d : Data} {κ C R : ℝ} {P : Probe.Domain → Probe}
  (F : Cover d κ C R P) {A : ℝ → Label ≃ Label}
  (ang : AngularCharts d.b A) (hi : SmoothInverse A) (hs : Probe.Regular P)

include F hs in
theorem radial (hk : 0 < κ) (hc : 0 ≤ C) :
    OpenRadial (Probe.source P) (R + ceilingLoss κ C) where
  bound t ht q := by
    obtain ⟨i,η,hη,h⟩ := F.patches t ht
    have hw := (h.self_of_nhds q).some
    have hm := F.bound t ht q
    rw [← Probe.side_fixed _ i] at hm
    have hpd := (Probe.side_reg hs i).pd (t,q.val) ⟨ht,q.property⟩
    rw [Probe.source,← Probe.side_val _ (hs.pd (t,q.val) ⟨ht,q.property⟩) (F.symm t ht q) i]
    exact (hw.control hη hpd hm).bound hk hc
  radial q := (hs.smooth 0).continuousOn.comp
    (f:=fun t : ℝ => (t,q.val)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,q.property⟩)
  transverse t ht := (hs.smooth 0).continuousOn.comp_continuous
    (f:=fun q : Label => (t,q.val)) (continuous_const.prodMk continuous_subtype_val)
      (fun q => ⟨ht,q.property⟩)

include F ang in
theorem adapted : Adapted d.g d.h₁ κ C := by
  intro c z hz
  by_cases hw : Atlas.w z = 0
  · exact F.core c z hz hw
  have ht := time_regular c hw
  let q := inverseLabel A c z hw
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  have a := (F.raw _ ht q c z (ang.cover c hw).2 hz).some
  exact ⟨(h.self_of_nhds q).some.coframe hη (a.onSide i) hw⟩

include F ang hi hs in
theorem local_exists (c : Chart) (x : Triple) (hw : Atlas.w x.1 ≠ 0) :
    let q := inverseLabel A c x.1 hw
    ∃ L : Probe.Local d κ C c x, (L.P x.1).fixed = fixed d (time c x.1) q ∧
        (L.P x.1).value = Probe.source P (time c x.1) q := by
  let f := inverseMap A c
  have ht := time_regular c hw
  let q := inverseLabel A c x.1 hw
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  have hp := Probe.side_reg hs i
  have hc := (inverseMap_smooth hi c hw).continuousAt
  have hm := w_smooth.continuous.continuousAt.eventually_ne hw
  have he : ∀ᶠ p in 𝓝 x.1, f p ∈ regularLabels := by
    filter_upwards [hm] with p hp'
    unfold f
    rw [inverseMap_eq _ c hp']
    exact ⟨time_regular c hp',(inverseLabel A c p hp').property⟩
  refine ⟨⟨(Probe.side i ∘ P) ∘ f,(Coefficients.continuous hp _ he.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto,he⟩),he.mono fun p hz => hp.pd _ hz,
    η,hη,?_⟩,?_,?_⟩
  · filter_upwards [hm,(time_smooth c hw).continuousAt.eventually h] with p hp' hl
    intro hb
    have ht' := time_regular c hp'
    let r := inverseLabel A c p hp'
    obtain ⟨a⟩ := F.raw _ ht' r c p (ang.cover c hp').2 hb
    obtain ⟨b⟩ := hl r
    simp only [Function.comp_apply,f,inverseMap_eq _ c hp']
    exact ⟨b.coframe hη (a.onSide i) hp',fun _ => rfl,rfl,
      Probe.side_symm _ (F.symm _ ht' r) i,b.radial.1,b.weight.1⟩
  · simp only [Function.comp_apply,f,inverseMap_eq _ c hw,Probe.side_fixed]
    exact F.fixed_eq _ ht q
  · simp only [Function.comp_apply,f,inverseMap_eq _ c hw]
    exact Probe.side_val _ (hs.pd (time c x.1,q.val) ⟨ht,q.property⟩) (F.symm _ ht q) i

end Cover
end Twisted.LeafChart
end

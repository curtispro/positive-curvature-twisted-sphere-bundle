import FamRealMetricTrackRound

/-! Uniform estimates on an arbitrary fixed closed band. The reference
constants do not depend on the choice of the adaptive sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)
open scoped ContDiff

theorem compact_eventually {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (h : IsCompact K) {P : α → β → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ z : α × β in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ a in l, ∀ x ∈ K, P a x := by
  have ha : ∀ᶠ z : α × β in l ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    h.mem_prod_nhdsSet_of_forall hp
  exact ha.curry.mono fun _ t => t.self_of_nhdsSet

def region (a : ℝ) : Set Pt :=
  ((Subtype.val : {s : ℝ // regular s} → ℝ) ⁻¹' Set.Icc a (Real.pi - a)) ×ˢ Set.univ

theorem compact {a : ℝ} (ha : 0 < a) : IsCompact (region a) := by
  letI : CompactSpace Label := compact_labels
  apply IsCompact.prod _ isCompact_univ
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact isCompact_Icc
  · intro t h
    exact ⟨⟨t,ha.trans_le h.1,h.2.trans_lt (sub_lt_self _ ha)⟩,rfl⟩

theorem packet_cont (m : Form) (p : Pt) :
    ContinuousAt (fun q : Pt => read q.1.2 q.2 m) p := by
  have h := (extendPacket_smooth m (x:=loc p) p.1.2).continuousAt.comp
    (loc_cont.continuousAt (x:=p))
  have h' (q : Pt) : extendPacket m (loc q) = read q.1.2 q.2 m := extendPacket_eq m q.1.2 q.2
  simpa only [Function.comp_def,h'] using h

theorem inv_cont (p : Pt) (x : PointVec) : ContinuousAt (fun q => inv q x) p := by
  apply column_limit p.1.2 (C:=fun z : Pt => roundCoframe z.1.val)
  intro i
  have ht := (continuous_subtype_val.comp (continuous_fst (X:={s : ℝ // regular s})
    (Y:=Label))).tendsto p
  have h₁ := ((f₁_smooth _ p.1.2).continuousAt.tendsto.comp ht).mul_const (unitFrame i).i
  have h₂ := ((f₂_smooth _ p.1.2).continuousAt.tendsto.comp ht).mul_const (unitFrame i).j
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact tendsto_const_nhds
  · exact h₁
  · exact h₂
  · exact tendsto_const_nhds

theorem ref_cont (a b c d : PointVec) (p : Pt) :
    ContinuousAt (fun q => ref q a b c d) p :=
  ((packet_cont back p).prodMk_nhds (packet_cont _ p)).prodMk_nhds
    (((inv_cont p a).prodMk_nhds (inv_cont p b)).prodMk_nhds
      ((inv_cont p c).prodMk_nhds (inv_cont p d)))

theorem refH_cont : Continuous refH := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (calc_limit (ref_cont (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j)) p).tendsto
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))).2.1

theorem refFixed_cont : Continuous refFixed := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (calc_limit (ref_cont ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] p).tendsto
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))).2.2

theorem ref_bounds {a : ℝ} (ha : 0 < a) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ p ∈ region a, ‖refH p‖ < C ∧ |refFixed p| < R := by
  obtain ⟨c,hc⟩ := (compact ha).exists_bound_of_continuousOn refH_cont.continuousOn
  obtain ⟨r,hr⟩ := (compact ha).exists_bound_of_continuousOn refFixed_cont.continuousOn
  refine ⟨max c 0 + 1,max r 0 + 1,by positivity,by positivity,?_⟩
  intro p hp
  rw [← Real.norm_eq_abs]
  exact ⟨lt_add_of_le_of_pos ((hc p hp).trans (le_max_left _ _)) zero_lt_one,
    lt_add_of_le_of_pos ((hr p hp).trans (le_max_left _ _)) zero_lt_one⟩

end Twisted.Pass.Band
end

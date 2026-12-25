import GeoAverage

/-! The matched density is bounded on the open cylinder for every label.
The small-width estimates apply to the fixed width because the collar
values coincide on an open neighborhood of each endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Geo
open First9 PolarCalculation Kernel9 Filter Topology

variable {f : FieldOnCylinder} {δ t : ℝ}

theorem regular_continuous (hf : RegularField f) {z : ℝ × Label} (hz : regular z.1) :
    ContinuousAt (Function.uncurry f) z := by
  obtain ⟨F,hF,ef⟩ := hf
  have h : Continuous (fun p : ℝ × Label => (p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply ((hF (z.1,z.2.val) hz).continuousAt.comp (f:=fun p : ℝ × Label => (p.1,p.2.val))
    h.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hz.1 hz.2)] with x hx
  exact (ef x.1 x.2 hx).symm

theorem radial_collars {ε L R : ℝ} (hf : RegularField f) (hε : 0 < ε)
    (hl : ∀ t, regular t → t < ε → ∀ q, |f t q| ≤ L)
    (hr : ∀ t, regular t → Real.pi - t < ε → ∀ q, |f t q| ≤ R) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |f t q| ≤ C := by
  letI : CompactSpace Label := compact_labels
  have hc : ContinuousOn (Function.uncurry f)
      ((Set.Icc ε (Real.pi - ε)) ×ˢ (Set.univ : Set Label)) := by
    intro p hp
    exact (regular_continuous hf ⟨lt_of_lt_of_le hε hp.1.1,
      lt_of_le_of_lt hp.1.2 (sub_lt_self _ hε)⟩).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max D (max L R),?_⟩
  intro t ht q
  by_cases h : t < ε
  · exact (hl t ht h q).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases k : Real.pi-t < ε
  · exact (hr t ht k q).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq := hD (t,q) ⟨⟨le_of_not_gt h,by change t ≤ Real.pi-ε; linarith⟩,Set.mem_univ _⟩
  rw [Real.norm_eq_abs] at hq
  exact hq.trans (le_max_left _ _)

private theorem germ {η : ℝ} (h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff η u) (q : Label) :
    matchedDensity δ q 0 t = matchedDensity η q 0 t := by
  apply spinQ_congr
  · filter_upwards [h] with x hx
    intro s
    simp only [u,coeffs,Coeffs.ofMixed,ki,hx]
  · filter_upwards [h] with x hx
    intro s
    simp only [v,coeffs,Coeffs.ofMixed,kj,hx]

theorem matched_bound (hδ : 0 < δ) (_hd : δ < 1/4) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |matchedDensity δ q 0 t| ≤ C := by
  obtain ⟨L,ε,_,hε,hleft⟩ := fits_left.small
  obtain ⟨R,η,_,hη,hright⟩ := fits_right.small
  obtain ⟨d,hd,hle⟩ := exists_between (lt_min hδ (lt_min hε hη))
  obtain ⟨ha,hb,hc⟩ : d < δ ∧ d < ε ∧ d < η := by simpa only [lt_min_iff] using hle
  have hz : (0:ℝ) ∈ Rescale9.angles := ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  refine radial_collars (L:=L) (R:=R) (matched_regular δ) hd ?_ ?_
  · intro t ht hl q
    have h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff d u := by
      filter_upwards [Iio_mem_nhds hl] with u hu
      exact (cut_left hδ (le_trans (le_of_lt hu) ha.le)).trans (cut_left hd (le_of_lt hu)).symm
    rw [germ h q]
    exact hleft d hd hb q 0 hz t ht.1 (by linarith)
  · intro t ht hr q
    have h : ∀ᶠ u in 𝓝 t, cutoff δ u = cutoff d u := by
      filter_upwards [Ioi_mem_nhds (show Real.pi-d < t by linarith)] with u hu
      have hh : Real.pi-u ≤ d := by linarith [show Real.pi-d < u from hu]
      exact (cut_right hδ (le_trans hh ha.le)).trans (cut_right hd hh).symm
    rw [germ h q]
    have hh := reflected_regular ht
    have h' := hright d hd hc q 0 hz (Real.pi-t) hh.1 (by linarith)
    have hh2 : regular (Real.pi-t) := hh
    rw [spinQ_mirror (u d q) (v d q) 0 hh2,neg_zero,sub_sub_cancel] at h'
    exact h'

end Twisted.Geo
end

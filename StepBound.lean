import StepJoint
import StepMetricJet

/-! A single width controls the changing cutoff derivatives in both blocks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Rescale9
open Filter Topology Set First9 PolarCalculation

theorem Fits.small {U V : Family} (h : Fits U V) : Small U V := by
  obtain ⟨a,b,k,F,G,ha,hb,hF,hG,heq⟩ := h
  obtain ⟨h₀,hh₀,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp heq
  obtain ⟨da,hda,hA⟩ := circle ha k
  obtain ⟨db,hdb,hB⟩ := circle hb k
  obtain ⟨df,ef,hdf,hef,hf⟩ := bound hF
  obtain ⟨dg,eg,hdg,heg,hg⟩ := bound hG
  obtain ⟨dm,em,hdm,hem,hm⟩ := Factor9.metricJet
  let D := da+db+df+dg+dm
  obtain ⟨ε,C,he,hC,hcost⟩ := matched_bound D
  let ε₀ := min h₀ (min ef (min eg (min em (min ε (1/4)))))
  refine ⟨C,ε₀/3,hC,by unfold ε₀; apply div_pos _ (by norm_num); simp only [lt_min_iff]; exact ⟨hh₀,hef,heg,hem,he,by norm_num⟩,?_⟩
  intro δ hδ hd q σ hσ t ht ht'
  have ht0 : t < ε₀ := by linarith
  obtain ⟨h0,htf,htg,htm,hte,hts⟩ :
      t < h₀ ∧ t < ef ∧ t < eg ∧ t < em ∧ t < ε ∧ t < 1/4 := by
    simpa only [ε₀,lt_min_iff] using ht0
  have hds : δ < 1/4 := by
    have hr : ε₀ ≤ 1/4 := by unfold ε₀; simp only [min_le_iff]; simp
    linarith
  have hu : ∀ᶠ y in 𝓝 t, ∀ s, U δ q s y = leftW₁ (orbit a k q) (atWidth F δ q) s y := by
    filter_upwards [Ioo_mem_nhds ht h0] with y hy using fun s => (hh hy δ hδ hds q s).1
  have hv : ∀ᶠ y in 𝓝 t, ∀ s, V δ q s y = leftW₂ (orbit b k q) (atWidth G δ q) s y := by
    filter_upwards [Ioo_mem_nhds ht h0] with y hy using fun s => (hh hy δ hδ hds q s).2
  have inside (e : ℝ) (he : t < e) : point δ q σ t ∈ box e :=
    ⟨hσ,⟨ht.le,he.le⟩,⟨div_nonneg ht.le hδ.le,(div_le_iff₀ hδ).mpr ht'⟩,q,rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hf _ (inside ef htf)
  obtain ⟨hg₁,hg₂⟩ := hg _ (inside eg htg)
  rw [spinQ_congr hu hv σ]
  exact hcost σ t _ _ _ _ ⟨ht,by linarith [Real.pi_gt_three]⟩ hte.le
    ((hm t ht htm).mono (by unfold D; linarith))
    (hA D (by unfold D; linarith) q σ hσ) (hB D (by unfold D; linarith) q σ hσ)
    (remainder hf₁ (hf₂.trans (by unfold D; linarith)))
    (remainder hg₁ (hg₂.trans (by unfold D; linarith)))

end Twisted.Rescale9
end

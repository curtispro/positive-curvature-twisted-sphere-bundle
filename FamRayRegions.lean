import FamRayBounds
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}

variable {P : Probe.Domain → Probe}
structure Regions (C κ R a ε r : ℝ) (P : Probe.Domain → Probe) : Prop where
  ends : ∀ i t, regular t → depth i t ≤ a → ∀ q : Label,
    Local C R (depth i t) (FamCollar.weight ε r (depth i t)) (Probe.side i (P (t,q.val)))
  middle : ∀ t, regular t → a/2 ≤ t → a/2 ≤ Real.pi - t → ∀ q : Label,
    Middle κ C R (P (t,q.val))

variable (h : Regions C κ R a ε r P) (he : Valid ε) (hr : 0 < r) (ha : 0 < a ∧ a ≤ 1)
include h ha in
theorem Regions.bound (ht : regular t) (q : Label) : |(P (t,q.val)).fixed| ≤ R := by
  by_cases h₁ : t ≤ a
  · exact (h.ends false t ht h₁ q).fixed
  by_cases h₂ : Real.pi - t ≤ a
  · exact (h.ends true t ht h₂ q).fixed
  exact (h.middle t ht (by linarith [ha.1]) (by linarith [ha.1]) q).2.2

include h he hr ha in
theorem Regions.near_end (ht : regular t) (i : Bool) (hi : depth i t < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label, Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  have pos (s : ℝ) (hs : regular s) : 0 < depth i s := by
    cases i
    · exact hs.1
    · exact sub_pos.mpr hs.2
  have hd : Continuous (depth i) := by unfold depth; cases i <;> simp <;> fun_prop
  have hw := (TiltBound.weight_cont he.1 hr).comp hd
  have h₁ := pos t ht
  have h₂ : 0 < (FamCollar.weight ε r ∘ depth i) t :=
    (he.2 r _ hr h₁).weight_pos (χ_pos ε r h₁)
  have hs := lt_min h₁ h₂
  let η := min (depth i t) ((FamCollar.weight ε r ∘ depth i) t) / 2
  have hη : η < min (depth i t) ((FamCollar.weight ε r ∘ depth i) t) := half_lt_self hs
  obtain ⟨hη₁,hη₂⟩ := lt_min_iff.mp hη
  refine ⟨η,half_pos hs,?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,(hd.tendsto t).eventually (gt_mem_nhds hi),
    (hd.tendsto t).eventually (lt_mem_nhds hη₁),(hw.tendsto t).eventually (lt_mem_nhds hη₂)]
    with s hs hu hx hw' q
  have hu' : depth i s ≤ a := le_of_lt hu
  have e := h.ends i s hs hu' q
  exact ⟨⟨depth i s,FamCollar.weight ε r (depth i s),⟨le_of_lt hx,hu'.trans ha.2⟩,
    ⟨le_of_lt hw',(he.2 r _ hr (pos s hs)).bounded⟩,e.back κ,e.rows⟩⟩

include h he hr ha in
theorem Regions.patches (ht : regular t) :
    ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
      Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  by_cases h₁ : t < a
  · exact ⟨false,h.near_end he hr ha ht false h₁⟩
  by_cases h₂ : Real.pi - t < a
  · exact ⟨true,h.near_end he hr ha ht true h₂⟩
  refine ⟨false,1,one_pos,?_⟩
  have hl : a/2 < t := by linarith [ha.1]
  have hu : t < Real.pi - a/2 := by linarith [ha.1]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioo_mem_nhds hl hu] with s hs hu' q
  have hm := h.middle s hs hu'.1.le (by linarith [hu'.2]) q
  exact ⟨⟨1,1,⟨le_rfl,le_rfl⟩,⟨le_rfl,by norm_num⟩,.interior rfl rfl hm.1,hm.2.1⟩⟩

end Twisted.Inward
end


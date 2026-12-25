import FamEndIntervals
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
open scoped ContDiff
variable {ε r t x D κ C a : ℝ}

variable {R : ℝ} {P : Probe.Domain → Probe}
def depth (i : Bool) (t : ℝ) := if i then Real.pi - t else t

def AtEnd (D C R ε r x : ℝ) (i : Bool) (p : Probe) : Prop :=
  Nonempty (EndEntries D C ε r x (Probe.side i p)) ∧ |p.fixed| ≤ R

def Middle (κ C R : ℝ) (p : Probe) : Prop :=
  (∀ v, κ * mass 1 1 v ≤ p.B v v) ∧ Rows C 1 1 p.H ∧ |p.fixed| ≤ R

structure Regions (D C κ R a ε r : ℝ) (P : Probe.Domain → Probe) : Prop where
  ends : ∀ i t, regular t → depth i t ≤ a → ∀ q : Label,
    AtEnd D C R ε r (depth i t) i (P (t,q.val))
  middle : ∀ t, regular t → a/2 ≤ t → a/2 ≤ Real.pi - t → ∀ q : Label,
    Middle κ C R (P (t,q.val))

variable (h : Regions D C κ R a ε r P) (he : Valid ε) (hr : 0 < r) (hD : 0 ≤ D) (ha : Small D a)
include h ha in
theorem Regions.bound (ht : regular t) (q : Label) : |(P (t,q.val)).fixed| ≤ R := by
  by_cases h₁ : t ≤ a
  · exact (h.ends false t ht h₁ q).2
  by_cases h₂ : Real.pi - t ≤ a
  · exact (h.ends true t ht h₂ q).2
  exact (h.middle t ht (by linarith [ha.1]) (by linarith [ha.1]) q).2.2

include h he hr hD ha in
theorem Regions.near_end (ht : regular t) (i : Bool) (hi : depth i t < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label, Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  have pos (s : ℝ) (hs : regular s) : 0 < depth i s := by
    cases i
    · exact hs.1
    · exact sub_pos.mpr hs.2
  have hd : Continuous (depth i) := by unfold depth; cases i <;> simp <;> fun_prop
  have hw := (weight_cont he.1 hr).comp hd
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
  obtain ⟨e⟩ := (h.ends i s hs hu' q).1
  exact ⟨e.weights he hr hD ha (pos s hs) hu' κ (le_of_lt hx) (le_of_lt hw')⟩

include h he hr hD ha in
theorem Regions.patches (ht : regular t) :
    ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
      Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  by_cases h₁ : t < a
  · exact ⟨false,h.near_end he hr hD ha ht false h₁⟩
  by_cases h₂ : Real.pi - t < a
  · exact ⟨true,h.near_end he hr hD ha ht true h₂⟩
  refine ⟨false,1,one_pos,?_⟩
  have hl : a/2 < t := by linarith [ha.1]
  have hu : t < Real.pi - a/2 := by linarith [ha.1]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioo_mem_nhds hl hu] with s hs hu' q
  have hm := h.middle s hs hu'.1.le (by linarith [hu'.2]) q
  exact ⟨⟨1,1,⟨le_rfl,le_rfl⟩,⟨le_rfl,by norm_num⟩,.interior rfl rfl hm.1,hm.2.1⟩⟩

end Twisted.TiltBound
end

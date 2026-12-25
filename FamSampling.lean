import FamFifteen
import FamCollarSlopes

/-! Compare exactly fifteen graph values with the actual sectional
calculation on the flattened reference, allowing the width to vary. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted.Graph
open Geo FamCollar First9 Filter Topology

def sectionSample {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : regular t)
    (q : Label) (v : schurSpace) : ℝ :=
  limUnder (𝓝[≠] (0:ℝ)) (movingGraph hε hr ht q v)

theorem reference_samples {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    {t : ℝ} (ht : regular t) (q : Label) (v : schurSpace) :
    Tendsto (fun z : I × Label => sectionSample (ha z.1) (hb z.1) ht z.2 v)
      (l ×ˢ 𝓝 q) (𝓝 ((ref width ht q).poly v)) := by
  have hz : (t,q.val) ∈ LabelExtension.regularLabels := ⟨ht,q.property⟩
  have he : graphPolynomial (referenceProbe (t,q.val)) v = (ref width ht q).poly v := by
    rw [referenceProbe,dif_pos hz,at_reference]
    exact roundProbe_jet _ _ _ _ v.property
  rw [← he]
  exact moving_slopes ht q ha hb hs v

def Selected (v : schurSpace) : Prop :=
  v = 0 ∨ (∃ i, v = axis i) ∨ (∃ i, v = -axis i) ∨
    ∃ i j, i < j ∧ v = axis i + axis j

theorem compare {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    {t : ℝ} (ht : regular t) (q : Label) {f : I × Label → Graph}
    (h : ∀ v, Selected v → Tendsto
      (fun z : I × Label => (f z).poly v - sectionSample (ha z.1) (hb z.1) ht z.2 v)
      (l ×ˢ 𝓝 q) (𝓝 0)) :
    Tendsto (fun z => (f z).p.value) (l ×ˢ 𝓝 q) (𝓝 (Geo.base.Q t q)) := by
  have hl (v : schurSpace) (hv : Selected v) : Test f (l ×ˢ 𝓝 q) (ref width ht q) v := by
    simpa only [zero_add,sub_add_cancel] using
      (h v hv).add (reference_samples ha hb hs ht q v)
  have he : (ref width ht q).p.value = Geo.base.Q t q :=
    (Probe.actual_minimum width zero_lt_one ht q).trans (by rw [geometricQ_eq]; rfl)
  rw [← he]
  exact fifteen ⟨hl _ (.inl rfl),fun i => hl _ (.inr (.inl ⟨i,rfl⟩)),
    fun i => hl _ (.inr (.inr (.inl ⟨i,rfl⟩))),
    fun i j hij => hl _ (.inr (.inr (.inr ⟨i,j,hij,rfl⟩)))⟩

end Twisted.Weighted.Graph
end

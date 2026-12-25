import FamGraphLimit

/-! Pointwise convergence before minimizing. The collar estimate enters
only at the later integration step. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted.Graph
open Geo First9 Topology Filter

def ref (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) : Graph :=
  ⟨Probe.actualReference δ 1 ht q,Probe.polar_symm _ _,Probe.polar_pd ht zero_lt_one⟩

def slope (g : Graph) (a b c d : ℝ) :=
  g.p.fixed + g.p.B ![c,b,-a,0,d] ![c,b,-a,0,d] + 2 * mixedRow g.p.H ![c,b,-a,0,d]

theorem slope_poly (g : Graph) (v : schurSpace) :
    g.slope (-v.val 2) (v.val 1) (v.val 0) (v.val 4) = g.poly v := by
  have h : v.val 3 = 0 := v.property
  have he : ![v.val 0,v.val 1,- -v.val 2,(0:ℝ),v.val 4] = v.val := by
    funext i
    fin_cases i <;> simp [h]
  rw [slope,he]
  rfl

theorem at_reference (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) (v : schurSpace) :
    (ref δ ht q).poly v = physicalJet δ ht q (-v.val 2) (v.val 1) (v.val 0) (v.val 4) :=
  Probe.eval_reference t 1 _ _ _ _ _ v.val v.property

theorem pointwise {I : Type*} {l : Filter I} {f : I → Graph}
    {δ t : ℝ} (ht : regular t) (q : Label)
    (h : ∀ a b c d, Tendsto (fun i => (f i).slope a b c d)
      l (𝓝 (physicalJet δ ht q a b c d))) :
    Tendsto (fun i => (f i).p.value) l (𝓝 (geometricQ δ t q)) := by
  rw [← Probe.actual_minimum δ zero_lt_one ht q]
  apply tendsto (g := ref δ ht q)
  intro v
  rw [at_reference]
  simpa only [slope_poly] using h (-v.val 2) (v.val 1) (v.val 0) (v.val 4)

theorem moving {a κ C R : ℝ} {D : ℕ → Data} {P : ℕ → Probe.Domain → Probe}
    (ha : 0 < a) (hk : 0 < κ) (hc : 0 ≤ C)
    (hb : ∀ n, (D n).b.φ = Glide.flow a (Glide.amplitude n))
    (hm : ∀ n, (D n).b.clairaut = roundClairaut)
    (hp : ∀ n, Probe.Regular (P n))
    (hu : ∀ n z, z ∈ LabelExtension.regularLabels → Probe.Controlled κ C R (P n z))
    (he : ∀ n, (D n).Q = Probe.source (P n))
    (h : ∀ t, ∀ ht : regular t, ∀ q : Label, ∃ f : ℕ × Label → Graph,
      (∀ z : ℕ × Label, (f z).p = P z.1 (t,z.2.val)) ∧
      ∀ u v w r, Tendsto (fun z => (f z).slope u v w r)
        (atTop ×ˢ 𝓝 q) (𝓝 (physicalJet width ht q u v w r))) :
    RoundLimit atTop D Geo.base (R + ceilingLoss κ C) := by
  apply Glide.moving ha hb hm
  · apply Eventually.of_forall
    intro n
    rw [he]
    exact (hp n).open_radial hk hc (hu n)
  intro t ht q
  obtain ⟨f,hf,hl⟩ := h t ht q
  have hlim := pointwise ht q hl
  simp only [hf,geometricQ_eq] at hlim
  simp_rw [he]
  exact hlim

end Twisted.Weighted.Graph
end

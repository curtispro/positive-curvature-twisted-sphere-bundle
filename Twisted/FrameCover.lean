import Twisted.ChartCurvature
import Twisted.GraphLines
import Twisted.LocalGeometry
import Twisted.UnitRemainder

/-! Derivation of the three uniform estimates from the local,
uncorrected curvature identities in LocalGeometry. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Motion
open Atlas Filter Topology
variable {P : Type*} [TopologicalSpace P] {R S : ℝ}

def CompactLines.shorten (A : CompactLines P R) (h : S ≤ R) : CompactLines P S where
  domain := A.domain
  compact := A.compact
  line := A.line
  smooth := fun p hp t ht => A.smooth p hp t ⟨ht.1,ht.2.trans h⟩
  first := A.first.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans h⟩
  third := A.third.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans h⟩

theorem CompactLines.Represents.shorten {A : CompactLines P R} {u : ℝ → ℝ}
    (hu : A.Represents u) (h : S ≤ R) : (A.shorten h).Represents u :=
  fun x hx => hu x ⟨hx.1,hx.2.trans h⟩

variable {d : Data} {a : FieldOnCylinder} {k : Tensor} {L : ℝ}

/-- Obtain a common shift bound and a compact parameter family for all
normalized graph lines needed away from the core neighborhoods. -/
theorem LocalGeometry.near (h : LocalGeometry d a L)
    (m : Background.Model d) (hh : Variation d.h₁) (hk : Variation k)
    (hc : CoreNeighborhood d.g d.h₁ k (L+1)) :
    ∃ R B : ℝ, 0 < R ∧ 1 ≤ B ∧ ∃ G : CompactLines GraphIndex R,
      ∀ ρ : ℝ, 0 < ρ → ∀ c x, x ∈ unitFrames d.g c →
        frameSection d.g d.h₁ k c x 0 ≤ 0 →
        ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ unitFrames d.g c,
          NearJets G d (unitFrame d.g c y hy) (familySectional d k) a (d.b.lin k) ρ L B := by
  obtain ⟨ε,hε,hs⟩ := separate_cores ⟨_,m.initial⟩ hh hk hc h.trace
  obtain ⟨M,B,hB,hm⟩ := h.graphs ε hε
  obtain ⟨N,r,hN,hr,hn⟩ := GraphLines.initial_bounds m.initial M
  obtain ⟨R,hR,G,hg⟩ := graphControl m.initial hh hk N
  refine ⟨R,B,hR,hB,G,?_⟩
  intro ρ hρ c x hx hz
  rcases lt_or_ge (L+2) (quadraticAt d.g d.h₁ k c x) with hq | hq
  · filter_upwards [(quadraticAt_continuous m.initial hh hk hx).eventually
      (lt_mem_nhds hq)] with y hy
    intro hyy
    exact Or.inl ⟨h.first_bound m hh hk hyy, hy.le⟩
  · rw [initial_eq] at hz
    filter_upwards [hm c x hx (hs c x hx hz hq) hz (min ρ r) (lt_min hρ hr)] with y hy
    intro hyy
    obtain ⟨p,v,hp,he⟩ := hy hyy
    have hpr := hp.trans (min_le_right _ _)
    obtain ⟨hU,hV,hA⟩ := hn hyy p hpr he.speedU he.speedV
    have hnn := mul_le_mul_of_nonneg_right hN p.nonneg
    have hu (s : ℝ) (hs : 0 < s) (_ : s < ρ) :=
      hg p rfl rfl hyy.1 hU hV hA (he.speedU.trans hnn) (he.speedV.trans hnn) s hs
    exact Or.inr ⟨p,v,hp.trans (min_le_left _ _),he.corrected m hh hk hR hu,hu⟩

theorem NearJets.shorten {G : CompactLines P R} {f : Frame} {K : ℝ → Frame → ℝ}
    {correction : FieldOnCylinder} {ρ B : ℝ} (hn : NearJets G d f K a correction ρ L B)
    (hs : S ≤ R) : NearJets (G.shorten hs) d f K a correction ρ L B := by
  rcases hn with h | ⟨p,v,hp,he,hr⟩
  · exact Or.inl h
  exact Or.inr ⟨p,v,hp,he,fun s h₁ h₂ => (hr s h₁ h₂).shorten hs⟩

theorem LocalGeometry.unitCover (h : LocalGeometry d a L) (m : Background.Model d)
    (hh : Variation d.h₁) (hk : Variation k) (hc : CoreNeighborhood d.g d.h₁ k (L+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ UnitCover d k a L B := by
  obtain ⟨R,B,hR,hB,G,hg⟩ := h.near m hh hk hc
  obtain ⟨T,hT,A,hd,he,h₀,_⟩ := m.initial.fixedFrames hh hk
  let S := min T R
  have hs : S ≤ R := min_le_right _ _
  have ht : S ≤ T := min_le_left _ _
  refine ⟨B,hB,UnitCover.of_compact (A.shorten ht) (G.shorten hs) (lt_min hT hR) ?_ ?_⟩
  · intro c x hx
    refine CompactLines.represents_of_eq (p := (c,x)) ?_ (he c x hx).symm
    change (c,x) ∈ A.domain
    rw [hd]
    exact hx
  intro ρ hρ _
  let I := {z // z ∈ frameDomain d.g}
  let F (i : I) := unitFrame d.g i.val.1 i.val.2 i.property
  let good (i : I) :=
    NearJets (G.shorten hs) d (F i) (familySectional d k) a (d.b.lin k) ρ L B
  have htag (i : I) : i.val ∈ A.domain := hd.symm ▸ i.property
  have hn : ∀ p ∈ A.domain, A.line p 0 ≤ 0 →
      ∀ᶠ y in 𝓝 p, ∀ i : I, i.val = y → good i := by
    rintro ⟨c,x⟩ hx hz
    rw [hd] at hx
    rw [he c x hx] at hz
    have hy := hg ρ hρ c x hx hz
    have hop : ∀ᶠ z : Chart × Triple in 𝓝 (c,x), z.1 = c :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {c}).mem_nhds (Set.mem_singleton _))
    filter_upwards [hop, (continuous_snd.continuousAt (x := (c,x))).eventually hy]
      with y hy₁ hy₂
    rintro ⟨⟨c',x'⟩,hx'⟩ rfl
    change c' = c at hy₁
    subst c'
    exact (hy₂ hx').shorten hs
  obtain ⟨δ,hδ,hu⟩ := compactMargin A.compact h₀ (fun i : I => i.val) htag good hn
  refine ⟨δ,hδ,?_⟩
  intro c x hx
  rcases hu ⟨(c,x),hx⟩ with hδ | hgood
  · change δ ≤ A.line (c,x) 0 at hδ
    rw [he c x hx] at hδ
    exact Or.inl hδ
  exact Or.inr hgood

theorem LocalGeometry.remainder (h : LocalGeometry d a L) (m : Background.Model d)
    (hh : Variation d.h₁) (hk : Variation k) (hc : CoreNeighborhood d.g d.h₁ k (L+1)) : Nonempty (Remainder d k) := by
  obtain ⟨B,hB,hu⟩ := h.unitCover m hh hk hc
  exact hu.remainder chartCovariance m.initial hh hk h.lower h.positive hB

end Twisted.Motion
end

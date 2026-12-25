import Twisted.BandRealization
import Twisted.EndTransfer

/-! The geometric inputs to the band part of BandAndTrim. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.BandRealization
open Filter
open scoped Topology

theorem Tangential.bandRegularity {d : Data} (e : Tangential d) : BandRegularity d := by
  constructor
  · intro t ht q
    have he {s : ℝ} (hs : regular s) :
        (fun r => d.b.pull d.kBand d.b.X d.b.X r q) =ᶠ[𝓝 s] e.radial q := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact e.xx r q hr
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (e.diff q s).congr_of_eventuallyEq (he hs)
    · exact (e.diff' q t).congr_of_eventuallyEq (he ht).deriv
  · intro t ht q
    simp only [fun p => e.tt t p ht, TwiceAt, deriv_const']
    exact ⟨Eventually.of_forall (fun _ => differentiableAt_const _), differentiableAt_const _⟩

def componentX (a : Angular) : Side → ℝ
  | .minus => a.x
  | .plus => -a.x + a.frame.k * a.y

def componentY (a : Angular) : Side → ℝ
  | .minus => a.y
  | .plus => -a.y + a.frame.k * a.x

def rotated (a : Angular) : Side → ℝ → ℝ → ℝ
  | .minus => projected (Band.a a.frame) (Band.b a.frame) (a.ε * Band.dp a.frame a.x a.y)
  | .plus => projected a.frame.c a.frame.s (a.ε * Band.dq a.frame a.x a.y)

def poleValue (a : Angular) : Side → ℝ
  | .minus => leftJet a
  | .plus => rightJet a

/-- For resonant orbits prescribe the period integrals of the two unrotated
components. Off resonance give the two modes with conjugate multipliers.
The period and return time may depend on the label. -/
inductive PoleData (i : Side) (a : Angular) (j : ℝ → ℝ) : Prop where
  | resonant {N : ℕ} {X Y : ℝ → ℝ}
    (hN : 0 < N) (hX : PeriodMean N X (componentX a i)) (hY : PeriodMean N Y (componentY a i))
    (hj : ∀ t, j t = rotated a i (X t) (Y t))
  | nonresonant {U V : ℝ → ℂ} {τ : ℝ} {ρ : ℂ}
    (hz : a.size = 0) (hρ : ρ ≠ 1) (hu : ‖ρ‖ = 1)
    (hU : ∀ t, U (t+τ) = ρ * U t) (hV : ∀ t, V (t+τ) = star ρ * V t)
    (hj : ∀ t, j t = (U t).re + (V t).re)

theorem PoleData.returnLaw {i : Side} {a : Angular} {j : ℝ → ℝ} (h : PoleData i a j) :
    ReturnLaw (fun t => j t - poleValue a i) := by
  cases h with
  | resonant hN hX hY hj =>
    simp only [hj]
    cases i with
    | minus => exact ReturnLaw.left (a := a) hN hX hY
    | plus => exact ReturnLaw.right (a := a) hN hX hY
  | nonresonant hz hρ hu hU hV hj =>
    have h0 : poleValue a i = 0 := by
      unfold Angular.size at hz
      have hx : a.x = 0 := by nlinarith [sq_nonneg a.y]
      have hy : a.y = 0 := by nlinarith [sq_nonneg a.x]
      cases i <;> simp [poleValue, leftJet, rightJet, Band.leftValue, Band.rightValue,
        Band.turn, Band.p, Band.dp, Band.q, Band.dq, hx, hy]
    simp only [hj, h0, sub_zero]
    exact ReturnLaw.of_conjugates hρ hu hU hV

namespace Isotopy
variable {d : Data} {a : Label → Angular} {b : Budget d} {L M P : ℝ}

/-- Angular data in the individual pole's coordinates. -/
def source (g : Isotopy d.b a) (L : ℝ) : Side → Label → Angular
  | .minus, q => a q
  | .plus, q => a (g.G (1/L) q)

/-- Remaining inputs for the band part of the moment construction. The
constants M and P bound the two derivatives along the isotopy. -/
structure BandData (g : Isotopy d.b a) (e : Tangential d) (b : Budget d) (L M P : ℝ) : Prop where
  positive : 0 < L
  leftEnd : ∀ q, e.B 0 q = L * d.b.clairaut q ^ 2
  rightEnd : ∀ q, e.B Real.pi q = L * d.b.clairaut (g.G (1/L) q) ^ 2
  continuousJet : ∀ i, Continuous (e.jet i)
  poles : ∀ i q, PoleData i (g.source L i q) (fun t => e.jet i (d.b.φ t q))
  speedS : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M
  speedP : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P
  smallS : M / (2*L) ≤ b.err
  smallP : P / L ≤ b.err
  gain : ∀ q, b.gain ≤ Band.margin (a q).frame (a q).ε / 2
  middle : ∀ q, d.middle q → (a q).size = 1

namespace BandData
variable {g : Isotopy d.b a} {e : Tangential d} (h : BandData g e b L M P)
include h

theorem jump (q : Label) : e.jump q = (g.realized L q).Δ := by
  simp only [Tangential.jump, h.leftEnd, h.rightEnd, realized]

theorem continuous_moment (i : Side) : Continuous (moment i d.band) := by
  refine e.continuous_moment ?_ h.continuousJet i
  rw [funext h.jump]
  exact g.continuous_jump L

theorem returns (i : Side) (q : Label) :
    ReturnLaw (fun t => e.jet i (d.b.φ t q) - prediction (g.realized L q) i) := by
  cases i with
  | minus => exact (h.poles .minus q).returnLaw
  | plus => exact (h.poles .plus q).returnLaw

theorem prefixes (i : Side) : smallPrefixes d.b (bandError d (g.realized L) i) := by
  refine BandRealization.prefixes e h.jump h.continuousJet (g.continuous_prediction L) ?_ i
  intro j q
  simp only [g.invariant_prediction]
  exact h.returns j q

theorem bandAndTrim (hr : RegularSource d) (hc : CutoffData d) (ht : TrimControl d b) :
    BandAndTrim d b (g.realized L) :=
  ⟨hr, hc, fun q => g.controls h.positive q (h.speedS q) (h.speedP q)
    h.smallS h.smallP (h.gain q), h.middle, g.continuous_value L, g.invariant_value L,
    h.prefixes, ht⟩

end BandData

/-- The loss in (5) before passing to a common error budget. -/
theorem sharp {c : Cylinder} (g : Isotopy c a) (hL : 0 < L) (q : Label)
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M)
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P)
    (i : Side) :
    Band.margin (a q).frame (a q).ε / 2 * (a q).size - (M/4 + P/2) / L ≤
      (g.realized L q).value i := by
  have hj := jump_estimate hL (g.level q) (fun t => (g.diffTransfer q t).hasDerivAt) hs
  have hk := displacement (show 0 < 1/L by positivity)
      (fun t => (g.diffRight q t).hasDerivAt) hp
  simp only [g.start, ← div_eq_mul_one_div] at hk
  simp only [g.start] at hj
  have h₁ : |(g.realized L q).Δ - Band.transfer (a q).frame (a q).x (a q).y (a q).ε| ≤ M / (2*L) :=
    hj
  have h₂ : |(g.realized L q).rightG - Band.rightValue (a q).frame (a q).x (a q).y (a q).ε| ≤
      P / L := hk
  have ht := (abs_nonneg _).trans h₂
  obtain ⟨hleft,hright⟩ := Band.both_moments (a q).frame (a q).unit (a q).eps_pos (a q).eps_small
  rw [show (M/4 + P/2) / L = (M / (2*L) + P / L) / 2 by ring]
  unfold Angular.size
  cases i with
  | minus =>
    change _ ≤ (Band.leftValue (a q).frame (a q).x (a q).y (a q).ε - (g.realized L q).Δ) / 2
    linarith only [hleft, (abs_le.mp h₁).2, ht]
  | plus =>
    simp only [Angular.value]
    linarith only [hright, (abs_le.mp h₁).1, (abs_le.mp h₂).1]

/-- Joint continuity of the two velocities gives a single choice of L for
every orbit. This choice precedes the extension of the tensor. -/
theorem large_scale {c : Cylinder} (g : Isotopy c a) {err : ℝ} (he : 0 < err)
    (hs : Continuous (fun p : ℝ × Label => deriv (fun u => longitude (a (g.G u p.2))) p.1))
    (hp : Continuous (fun p : ℝ × Label => deriv (fun u => rightJet (a (g.G u p.2))) p.1)) :
    ∃ L M P : ℝ, 0 < L ∧ M/(2*L) ≤ err ∧ P/L ≤ err ∧
      (∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M) ∧
      (∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P) := by
  letI : CompactSpace Label := compact_labels
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Label)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  let A := max S R
  let L := max 1 (A / err)
  have h1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le h1
  have hb := (div_le_iff₀ he).mp (show A / err ≤ L from le_max_right _ _)
  have hmem (q : Label) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (1/L)) :
      (t, q) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Label) :=
    ⟨⟨ht.1.le, ht.2.le.trans ((div_le_iff₀ hL).mpr (by simpa using h1))⟩, Set.mem_univ _⟩
  refine ⟨L,S,R,hL,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
    linarith only [hb, show S ≤ A from le_max_left _ _, mul_pos hL he]
  · apply (div_le_iff₀ hL).mpr
    linarith only [hb, show R ≤ A from le_max_right _ _]
  · intro q t ht
    exact hS (t,q) (hmem q t ht)
  · intro q t ht
    exact hR (t,q) (hmem q t ht)


/-- Finite block form of (5), simultaneously for every label and both sides.
The derivative bound comes from the gluing. The arbitrarily small extra loss
comes from finite averaging of the two pole jets. -/
theorem BandData.averaged_lower {g : Isotopy d.b a} {e : Tangential d}
    (h : BandData g e b L M P) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
      Band.margin (a q).frame (a q).ε / 2 * (a q).size - (M/4 + P/2) / L - ε ≤
        blockMean d n i d.band q := by
  obtain ⟨N,hN⟩ := g.uniform e L h.leftEnd h.rightEnd h.continuousJet h.returns
    (d.scale * ε) (mul_pos b.scale_pos hε)
  refine ⟨N, fun n hn hn' i q => ?_⟩
  have hgap : (g.realized L q).value i - ε ≤ blockMean d n i d.band q := by
    apply le_of_mul_le_mul_left _ b.scale_pos
    linarith only [(abs_le.mp (hN n hn hn' i q)).1]
  exact (sub_le_sub (g.sharp h.positive q (h.speedS q) (h.speedP q) i) (le_refl ε)).trans hgap

end Isotopy
end Twisted.BandRealization
end

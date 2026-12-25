import FamBudgetDeck
import FamBandPoles

/-! A complete quantitative schedule on the moving spin flow. The remaining
pole hypotheses are identities for scalar pullbacks in the atlas. The ODE,
both averaging bounds, profiles and numerical constants are selected here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Schedule.Spin
open Glide Resonant BandRealization Filter Topology

variable {n : ℕ} {p : Choice} {ρ u : ℝ}

/-- Ordinary scalar identities to check for the pole jet in the three
orbit regimes. The phases on the two resonant sides need only agree after
applying the angular formula, so no chosen off-support angle is imposed. -/
inductive Orbit (P : Profiles (n+3) p ρ u) (i : Side) (q : Label)
    (a : Angular) (J : ℝ → ℝ) : Prop where
  | east (m ζ t : ℝ) (hl : u ≤ m) (hr : m ≤ 1)
      (ha : a = p.angular ρ m ζ)
      (hj : J = Profiles.inward i a (fun s => signal (n+3) P.f i m ζ (t+s)))
  | west (m ζ t : ℝ) (hl : u ≤ m) (hr : m ≤ 1)
      (ha : a = p.angular ρ (-m) (ζ-Real.pi/2))
      (hj : J = Profiles.inward i a (fun s => -Complex.I * signal (n+3) P.f i m ζ (t-s)))
  | other (ζ : ℝ) (y θ : ℝ → ℝ) (f : ℝ → ℂ)
      (hm : |roundClairaut q| < u)
      (ha : a = p.angular ρ (roundClairaut q) ζ)
      (hy : Function.Periodic y (Glide.τ (u^2) (amplitude n) q))
      (hf : Function.Periodic f (Glide.τ (u^2) (amplitude n) q))
      (hθ : ∀ t, θ (t + Glide.τ (u^2) (amplitude n) q) = θ t +
        (order n : ℝ) * (Real.pi + Glide.δ (u^2) (amplitude n) q/2))
      (hj : J = P.offBand i y θ f)

theorem Orbit.poles {P : Profiles (n+3) p ρ u} {i : Side} {q : Label}
    {a : Angular} {J : ℝ → ℝ} (h : Orbit P i q a J) (hu : 0 < u) (hd : u ≤ ρ/2) :
    PoleData i a J := by
  cases h with
  | east m ζ t hl hr ha hj =>
    rw [hj,ha]
    exact P.east (by omega) hu i ζ t hl hr
  | west m ζ t hl hr ha hj =>
    rw [hj,ha]
    exact P.west (by omega) hu i ζ t hl hr
  | other ζ y θ f hm ha hy hf hθ hj =>
    have hn : (0:ℝ) < order n := by linarith [large n]
    have hr : |Glide.δ (u^2) (amplitude n) q| < 2*Real.pi / order n := by
      rw [amplitude,abs_delta _ hn,← div_mul_eq_mul_div]
      have hs : Glide.m q.val ^ 2 < u^2 := by
        change |Glide.m q.val| < u at hm
        nlinarith [sq_abs (Glide.m q.val),abs_nonneg (Glide.m q.val)]
      exact mul_lt_mul_of_pos_left (abs_drift_lt (by positivity) q hs) (by positivity)
    rw [hj,ha]
    exact P.off_band (by omega) hu hd hm i ζ y θ f hr hy hf hθ

structure Setup (n : ℕ) (d : Data) (u : ℝ) : Prop where
  positive : 0 < u
  small : u < d.δ/2
  flow : d.b.φ = Glide.flow (u^2) (amplitude n)
  level : d.b.clairaut = roundClairaut

namespace Setup

variable {d : Data} (h : Setup n d u)

def chart : Annulus d.b d.δ (order n / 2) :=
  annulus (show 0 < u^2 by exact pow_pos h.positive 2) d.δpos
    (pow_lt_pow_left₀ h.small h.positive.le (by norm_num)) n d.b h.flow h.level

def isotopy (p : Choice) : Isotopy d.b (p.angles d.δ d.b h.chart.phase) :=
  h.chart.contact p (frequency_pos n)

theorem select (p : Choice) (C R : ℝ) {ε : ℝ} (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    Nonempty (Profiles (n+3) p d.δ u) ∧
    ∃ R' : ℝ, ∃ s : Speeds (h.isotopy p) p C R',
      R < s.L ∧ Q (1/s.L) ∧ ∀ q, dist ((h.isotopy p).G (1/s.L) q) q < ε :=
  ⟨profiles_exist (by omega) p h.positive h.small.le (by linarith [d.δsmall]),
    h.chart.scheduled p (frequency_pos n) C R he hQ⟩

/-- The pullback and orbit formulas compare actual atlas jets to the
profiles on the moving cylinder. -/
structure Matches (p : Choice) (P : Profiles (n+3) p d.δ u) (L : ℝ) where
  w : Width
  l : Pole
  r : Pole
  pulls : w.Pulls l r d
  left : ∀ q : Label, l.K q.val = L * d.b.clairaut q ^ 2
  right : ∀ q : Label, r.K q.val = L * d.b.clairaut ((h.isotopy p).G (1/L) q) ^ 2
  minus : ∀ q, Orbit P .minus q (p.angles d.δ d.b h.chart.phase q)
    (fun t => l.J (d.b.φ t q).val)
  plus : ∀ q, Orbit P .plus ((h.isotopy p).G (1/L) q)
    (p.angles d.δ d.b h.chart.phase ((h.isotopy p).G (1/L) q))
    (fun t => r.J (d.b.φ t q).val)

theorem realize {C R : ℝ} {P : Profiles (n+3) p d.δ u}
    (s : Speeds (h.isotopy p) p C R) (m : h.Matches p P s.L) :
    Nonempty (EndJets d p C) :=
  ⟨fromPoles (ζ := h.chart.phase) s m.pulls m.left m.right
    (fun q => (m.minus q).poles h.positive h.small.le)
    (fun q => (m.plus q).poles h.positive h.small.le)⟩

theorem same_G {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    (p : Choice) : (h.isotopy p).G = (k.isotopy p).G := by
  have hc : (h.chart.flow p (frequency_pos n)).G =
      (k.chart.flow p (frequency_pos n)).G := by

    let hx (δ₀ : ℝ) (h₀ : 0 < δ₀) : ℝ → Coord → Coord :=
      (Classical.choice (contact_flow p h₀ (frequency_pos n))).G
    change hx d.δ d.δpos = hx e.δ e.δpos
    have iden : ∀ δ₁ δ₂ (h₁ : 0 < δ₁) (h₂ : 0 < δ₂), δ₁ = δ₂ → hx δ₁ h₁ = hx δ₂ h₂ := by
      rintro _ _ _ _ rfl
      rfl
    exact iden _ _ d.δpos e.δpos he.symm
  funext t q
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    let z := h.chart.pick q
    have h₁ : h.chart.project z = q := hz'
    have h₂ : k.chart.project z = q := hz'
    have h₃ : z.1 ∈ k.chart.W := hz
    conv_lhs => rw [← h₁]
    conv_rhs => rw [← h₂]
    unfold isotopy Annulus.contact
    simp only [Annulus.isotopy]
    rw [h.chart.lift (h.chart.contact_generator p (frequency_pos n) _) hz,
      k.chart.lift (k.chart.contact_generator p (frequency_pos n) _) h₃,hc]
    rfl
  · have hq₁ : d.b.clairaut q ∉ h.chart.W := by rw [h.level]; exact hq
    have hq₂ : e.b.clairaut q ∉ k.chart.W := by rw [k.level]; exact hq
    simp [isotopy,Annulus.contact,Annulus.isotopy,Annulus.descend,hq₁,hq₂]

theorem same_obs {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    (p : Choice) (j : Signal) (q : Label) :
    j.observe (p.angles d.δ d.b h.chart.phase q) =
      j.observe (p.angles e.δ e.b k.chart.phase q) := by
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    have h₃ : (h.chart.pick q).1 ∈ k.chart.W := hz
    rw [← hz',h.chart.on_chart p hz]
    refine Eq.trans ?_ (k.chart.on_chart p h₃ j).symm
    rw [he]
  · have hq₁ : ¬active d.δ (d.b.clairaut q) := fun hh => hq (by
      rw [← h.level]; exact h.chart.wide _ hh)
    have hq₂ : ¬active e.δ (e.b.clairaut q) := fun hh => hq (by
      rw [← k.level]; exact k.chart.wide _ hh)
    rw [h.chart.zero_off p j hq₁,k.chart.zero_off p j hq₂]

def transport {e : Data} (k : Setup n e u) (he : e.δ = d.δ)
    {C R : ℝ} (s : Speeds (h.isotopy p) p C R) : Speeds (k.isotopy p) p C R where
  L := s.L
  M := s.M
  P := s.P
  positive := s.positive
  large := s.large
  speedS := by
    intro q t ht
    have ez (r : ℝ) : longitude (p.angles e.δ e.b k.chart.phase ((k.isotopy p).G r q)) =
        longitude (p.angles d.δ d.b h.chart.phase ((h.isotopy p).G r q)) := by
      rw [h.same_G k he p]
      exact (h.same_obs k he p .transfer _).symm
    simp_rw [ez]
    exact s.speedS q t ht
  speedP := by
    intro q t ht
    have ez (r : ℝ) : rightJet (p.angles e.δ e.b k.chart.phase ((k.isotopy p).G r q)) =
        rightJet (p.angles d.δ d.b h.chart.phase ((h.isotopy p).G r q)) := by
      rw [h.same_G k he p]
      exact (h.same_obs k he p .right _).symm
    simp_rw [ez]
    exact s.speedP q t ht
  smallS := s.smallS
  smallP := s.smallP

end Setup

/-- The numerical selection is made on a fixed angular chart before
the tensor and disk gluing are specified. The result works unchanged in
any other chart with the same spin flow and Clairaut function. -/
def initial (n : ℕ) {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4) : Data :=
  {frozen (u^2) (by positivity) n with δ := ρ, δpos := hρ, δsmall := hs}

def initialSetup (n : ℕ) {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4)
    (h : u < ρ/2) : Setup n (initial n hu hρ hs) u := ⟨hu,h,rfl,rfl⟩

structure Plan (n : ℕ) (u ρ C : ℝ) (p : Choice) where
  hu : 0 < u
  hρ : 0 < ρ
  hs : ρ < 1/4
  h : u < ρ/2
  profile : Profiles (n+3) p ρ u
  floor : ℝ
  speeds : Speeds ((initialSetup n hu hρ hs h).isotopy p) p C floor

namespace Plan
variable {C : ℝ} (x : Plan n u ρ C p)

def L : ℝ := x.speeds.L

def G : ℝ → Label → Label :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).G

theorem exists_plan (n : ℕ) (p : Choice) (C R : ℝ)
    (hu : 0 < u) (hρ : 0 < ρ) (hs : ρ < 1/4) (h : u < ρ/2)
    {ε : ℝ} (he : 0 < ε) {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    ∃ x : Plan n u ρ C p, R < x.L ∧ Q (1/x.L) ∧ ∀ q, dist (x.G (1/x.L) q) q < ε := by
  obtain ⟨⟨P⟩,B,s,hL,hT,hg⟩ := (initialSetup n hu hρ hs h).select p C R he hQ
  exact ⟨⟨hu,hρ,hs,h,P,B,s⟩,hL,hT,hg⟩

def Match (d : Data) (k : Setup n d u) (he : d.δ = ρ) :=
  k.Matches p (he.symm ▸ x.profile) x.L

theorem endJets {d : Data} (k : Setup n d u) (he : d.δ = ρ)
    (m : x.Match d k he) : Nonempty (EndJets d p C) := by
  let h := initialSetup n x.hu x.hρ x.hs x.h
  exact k.realize (P := he.symm ▸ x.profile) (h.transport k he x.speeds) m

end Plan
end Twisted.Schedule.Spin

import FamBudgetSignal
import FamBandFlow

/-! Descent of the developed ODE through a covering of the annular bands. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

abbrev Coord := ℝ × ℝ × ℝ

def PeriodicShift (ω : ℝ) (d : Coord) : Prop :=
  d.1 = 0 ∧ Real.cos (ω*d.2.1) = 1 ∧ Real.sin (ω*d.2.1) = 0

structure Annulus (b : Cylinder) (δ ω : ℝ) where
  pos : 0 < δ
  levelContinuous : Continuous b.clairaut
  W : Set ℝ
  wide : ∀ m, active δ m → m ∈ W
  avoids : ∀ m, m ∈ W → m ≠ 0
  project : Coord → Label
  chart : ∀ z : Coord, z.1 ∈ W → ContinuousAt project z
  level : ∀ z : Coord, z.1 ∈ W → b.clairaut (project z) = z.1
  spin : ∀ (z : Coord), z.1 ∈ W → ∀ s : ℝ, project (z+(0,0,s)) = b.φ s (project z)
  localLift : ∀ q, b.clairaut q ∈ W → ∃ U : Label → Coord, ContinuousAt U q ∧
    ∀ᶠ p in 𝓝 q, (U p).1 ∈ W ∧ project (U p) = p
  deck : ∀ z z' : Coord, z.1 ∈ W → z'.1 ∈ W → project z = project z' →
    ∃ d, PeriodicShift ω d ∧ z' = z + d ∧
      ∀ y : Coord, y.1 ∈ W → y.1 * z.1 > 0 → project (y+d) = project y

structure Generator (p : Choice) (δ ω : ℝ) (v : Coord → Coord) (F : Flow v) : Prop where
  continuous : Continuous v
  support : ∀ z : Coord, ¬active δ z.1 → v z = 0
  sign : ∀ z : Coord, z.1 ≠ 0 → ∀ t, (F.G t z).1 * z.1 > 0
  periodic : ∀ d : Coord, PeriodicShift ω d → ∀ z, v (z+d) = v z
  derivative : ∀ z t, HasDerivAt (fun u => (F.G u z).1 ^ 2)
    (Real.pi * longitude (p.angular δ (F.G t z).1 (ω*(F.G t z).2.1))) t

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  {p : Choice} {v : Coord → Coord} {F : Flow v}

open Classical in
def pick (q : Label) : Coord :=
  if h : b.clairaut q ∈ c.W then (c.localLift q h).choose q else 0

theorem pick_spec {q : Label} (h : b.clairaut q ∈ c.W) :
    (c.pick q).1 ∈ c.W ∧ c.project (c.pick q) = q := by
  rw [pick,dif_pos h]
  exact (c.localLift q h).choose_spec.2.self_of_nhds

def phase (q : Label) : ℝ := ω*(c.pick q).2.1

theorem on_chart (p : Choice) {z : Coord} (hz : z.1 ∈ c.W) (j : Signal) :
    j.observe (p.angles δ b c.phase (c.project z)) =
      j.observe (p.angular δ z.1 (ω*z.2.1)) := by
  have hc := c.level z hz
  have hw : b.clairaut (c.project z) ∈ c.W := by rw [hc]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hw
  obtain ⟨d,⟨_,hk,hs⟩,he,_⟩ := c.deck z _ hz hu hp.symm
  change j.field p δ (b.clairaut (c.project z))
    (Real.cos (ω*(c.pick (c.project z)).2.1)) (Real.sin (ω*(c.pick (c.project z)).2.1)) =
    j.field p δ z.1 (Real.cos (ω*z.2.1)) (Real.sin (ω*z.2.1))
  rw [hc,he]
  change j.field p δ z.1 (Real.cos (ω*(z.2.1+d.2.1)))
    (Real.sin (ω*(z.2.1+d.2.1))) = _
  simp [mul_add,Real.cos_add,Real.sin_add,hk,hs]

theorem zero_off (p : Choice) (j : Signal) {q : Label} (h : ¬active δ (b.clairaut q)) :
    j.observe (p.angles δ b c.phase q) = 0 :=
  j.vanish p c.pos h (Real.cos (c.phase q)) (Real.sin (c.phase q))

theorem invariant (p : Choice) (j : Signal) (s : ℝ) (q : Label) :
    j.observe (p.angles δ b c.phase (b.φ s q)) = j.observe (p.angles δ b c.phase q) := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    have h' : (c.pick q + (0,0,s) : Coord).1 ∈ c.W := by simpa using hz
    conv_lhs => rw [← he,← c.spin _ hz,c.on_chart p h']
    conv_rhs => rw [← he,c.on_chart p hz]
    simp
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    rw [c.zero_off p j hn,c.zero_off p j (by rw [b.conserved]; exact hn)]

open Classical in
def descend (F : Flow v) (t : ℝ) (q : Label) : Label :=
  if b.clairaut q ∈ c.W then c.project (F.G t (c.pick q)) else q

variable (g : Generator p δ ω v F)
include c g

theorem stays {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) : (F.G t z).1 ∈ c.W := by
  by_contra ho
  have hv := g.support (F.G t z) (fun h => ho (c.wide _ h))
  have he := F.stationary hv (-t)
  rw [← F.add,neg_add_cancel,F.start] at he
  exact ho (he ▸ hz)

theorem lift {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) :
    c.descend F t (c.project z) = c.project (F.G t z) := by
  have hc : b.clairaut (c.project z) ∈ c.W := by rw [c.level z hz]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hc
  obtain ⟨d,hd,he,hdeck⟩ := c.deck z _ hz hu hp.symm
  rw [descend,if_pos hc,he,F.translate d (g.periodic d hd),hdeck _ (c.stays g hz t) (g.sign z (c.avoids _ hz) t)]

theorem stationary {q : Label} (hq : ¬active δ (b.clairaut q)) (t : ℝ) :
    c.descend F t q = q := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec h
    have hu : ¬active δ (c.pick q).1 := by rw [← c.level _ hz,he]; exact hq
    rw [descend,if_pos h,F.stationary (g.support _ hu),he]
  · rw [descend,if_neg h]

theorem commutes (t s : ℝ) (q : Label) :
    c.descend F t (b.φ s q) = b.φ s (c.descend F t q) := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec h
    have h' : (c.pick q + (0,0,s) : Coord).1 ∈ c.W := by simpa using hz
    have hd : PeriodicShift ω (0,0,s) := ⟨rfl,by simp,by simp⟩
    conv_lhs => rw [← he,← c.spin _ hz,c.lift g h',F.translate _ (g.periodic _ hd),
      c.spin _ (c.stays g hz t)]
    conv_rhs => rw [← he,c.lift g hz]
  · have hn : ¬active δ (b.clairaut q) := fun a => h (c.wide _ a)
    rw [c.stationary g hn,c.stationary g (by rw [b.conserved]; exact hn)]

end Annulus
end Twisted.Schedule

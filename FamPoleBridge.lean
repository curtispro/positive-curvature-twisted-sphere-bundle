import FamPoleOrbit

/- Specialized end data entering the final averaging theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Resonant BandRealization Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active) (n : ℕ)
  (T : Tensors)

def poleSetup : Setup n (datum e T n) u := ⟨Y.hu,Y.hd,rfl,rfl⟩
def poleChoice (Y : Adaptive u ρ B Q) (n : ℕ) := smallChoice (Y.τ n) (Y.pos n)

lemma poleG : ((e.poleSetup n T).isotopy (poleChoice Y n)).G = (Y.x n).G :=
  (e.poleSetup n T).same_G (initialSetup n Y.hu Y.hρ Y.hs Y.hd) rfl (poleChoice Y n)

lemma shift_both {d d' : Data} (h : Setup n d u) (k : Setup n d' u)
    (he : d.δ = d'.δ) (i : Side) (t : ℝ) (q : Label) :
    Normal.shift h i t q = Normal.shift k i t q := by
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    have h₃ : (h.chart.pick q).1 ∈ k.chart.W := hz
    have h₄ : k.chart.project (h.chart.pick q) = q := hz'
    conv_lhs => rw [← hz',Normal.shift_chart h i t hz]
    conv_rhs => rw [← h₄,Normal.shift_chart k i t h₃]
    rw [← he]
  · have hn : ¬Normal.support u d.δ (roundClairaut q) := fun h' =>
      hq (Normal.support_zone h.positive h.small h')
    have hn' : ¬Normal.support u d'.δ (roundClairaut q) := he ▸ hn
    rw [Normal.shift,Normal.shift,h.level,k.level,Normal.argument_zero h.positive h.small hn,
      Normal.argument_zero k.positive k.small hn']

theorem sample_pole (hn : Even n) (hp : BandJet.Passage (Y.x n).profile)
    (i : Side) (q : Label) (s : ℝ) :
    PoleData i ((poleChoice Y n).angles ρ (e.chart n) (e.poleSetup n T).chart.phase q)
      (fun t => sample Y n i q (s+t)) := by
  have hh := BandJet.physical (e.poleSetup n T) hn (Y.pos n)
    (lt_min_iff.mp (Y.small n).1).1 (Y.x n).profile hp i q s
  simp only [sample,(Y.x n).normShift_eq]
  rw [shift_both n (e.poleSetup n T) (initialSetup n Y.hu Y.hρ Y.hs Y.hd) rfl i _ q] at hh
  exact hh

theorem end_jets (hT : T.k n = e.band n) (hn : Even n) (hp : BandJet.Passage (Y.x n).profile) :
    Nonempty (EndJets (datum e T n) (poleChoice Y n) B) := by
  let a := poleChoice Y n
  let x := Y.x n
  let h := e.poleSetup n T
  let c := (initialSetup n Y.hu Y.hρ Y.hs Y.hd)
  let v := c.transport h rfl x.speeds
  have hl (q : Label) : (e.lower n).K q.val = v.L * (datum e T n).b.clairaut q ^ 2 := rfl
  have hr (q : Label) : (e.upper n).K q.val =
      v.L * (datum e T n).b.clairaut ((h.isotopy a).G (1/v.L) q) ^ 2 := by
    rw [e.upper_K]
    have he : (h.isotopy a).G = x.G := e.poleG n T
    rw [he]
    rfl
  refine ⟨fromPoles (ζ:=h.chart.phase) v (e.band_pulls n hT) hl hr ?_ ?_⟩
  · intro q
    have hm := e.sample_pole n T hn hp .minus q 0
    simp only [zero_add] at hm
    change PoleData _ _ (fun t => (e.lower n).J ((e.chart n).φ t q).val)
    simp_rw [e.lower_J]
    exact hm
  · intro q
    change PoleData _ (a.angles ρ (e.chart n) h.chart.phase ((h.isotopy a).G (1/v.L) q))
      (fun t => (e.upper n).J ((e.chart n).φ t q).val)
    have he : (h.isotopy a).G = x.G := e.poleG n T
    rw [he]
    simp_rw [e.upper_J]
    exact e.sample_pole n T hn hp .plus (x.G (1/x.L) q) (Real.pi/4)

end Twisted.Schedule.Spin.Adaptive.Active
end

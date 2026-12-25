import FamBudgetFlow
import FamBudgetPole
import FamBandSign

/-! The concrete contact Hamiltonian, its descended isotopy, and simultaneous
selection of gluing time and moment bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  (p : Choice) (hw : 0 < ω)

include c hw in
theorem contact_generator (F : Flow (vector p δ ω)) :
    Generator p δ ω (vector p δ ω) F := by
  have hs (z : Coord) (h : ¬active δ z.1) : vector p δ ω z = 0 := by
    apply vector_zero p c.pos
    by_cases h₀ : δ/2 ≤ |z.1|
    · exact Or.inr (lt_of_not_ge (fun hu => h ⟨h₀,hu⟩))
    · exact Or.inl (lt_of_not_ge h₀)
  exact ⟨(smooth_vector p c.pos ω 0).continuous,hs,
    fun z hz t => F.sign c.pos hs t z hz,
    fun d hd => vector_translate p δ ω d hd.1 hd.2.1 hd.2.2,F.level c.pos hw⟩

def flow (c : Annulus b δ ω) (p : Choice) (hw : 0 < ω) : Flow (vector p δ ω) :=
  Classical.choice (contact_flow p c.pos hw)

def contact (c : Annulus b δ ω) (p : Choice) (hw : 0 < ω) :
    Isotopy b (p.angles δ b c.phase) :=
  c.isotopy (c.contact_generator p hw (c.flow p hw))

theorem uniform_time {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, dist ((c.contact p hw).G t q) q < ε := by
  apply eventually_all_labels
  intro q
  have hg : Continuous (fun x : ℝ × Label => dist ((c.contact p hw).G x.1 x.2) x.2) :=
    (c.joint (c.contact_generator p hw (c.flow p hw))).dist continuous_snd
  have h : dist ((c.contact p hw).G 0 q) q < ε := by
    rw [(c.contact p hw).start,dist_self]
    exact he
  rw [← nhds_prod_eq]
  exact (hg.continuousAt (x := (0,q))).eventually (gt_mem_nhds h)

theorem scheduled (C R : ℝ) {ε : ℝ} (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Q t) :
    ∃ R' : ℝ, ∃ s : Speeds (c.contact p hw) p C R',
      R < s.L ∧ Q (1/s.L) ∧ ∀ q, dist ((c.contact p hw).G (1/s.L) q) q < ε := by
  have ht : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (hQ.and (c.uniform_time p hw he)))
  obtain ⟨s⟩ := c.select (c.contact_generator p hw (c.flow p hw)) C (max R B)
  have hh := hB s.L ((le_max_right _ _).trans s.large.le)
  exact ⟨max R B,s,lt_of_le_of_lt (le_max_left _ _) s.large,
    hh.1 (one_div_pos.mpr s.positive),hh.2⟩

theorem exists_scheduled (C R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R' : ℝ, ∃ s : Speeds (c.contact p hw) p C R',
      R < s.L ∧ ∀ q, dist ((c.contact p hw).G (1/s.L) q) q < ε := by
  obtain ⟨r,s,h,_,he⟩ := c.scheduled p hw C R he (Q := fun _ => True)
    (Eventually.of_forall (fun _ _ => trivial))
  exact ⟨r,s,h,he⟩

end Annulus
end Twisted.Schedule

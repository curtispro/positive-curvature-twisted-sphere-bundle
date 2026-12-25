import FamBandChart

/-!
# The actual descended one-parameter family of diffeomorphisms

This supplies the forward and inverse smoothness in the angular chart
API, also after a smooth change of radial parameter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule
open Resonant Glide Hopf.AngularCharts Filter Topology
open scoped ContDiff

namespace Annulus
variable {b : Cylinder} {ρ w : ℝ} {p : Choice} {v : Coord → Coord}
    {F : Flow v} (c : Annulus b ρ w) (g : Generator p ρ w v F)

include g in
theorem descend_add (t u : ℝ) (q : Label) :
    c.descend F (t+u) q = c.descend F t (c.descend F u q) := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hx,he⟩ := c.pick_spec h
    conv_lhs => rw [← he,c.lift g hx,F.add]
    conv_rhs => rw [← he,c.lift g hx,c.lift g (c.stays g hx u)]
  · have ho : ¬active ρ (b.clairaut q) := fun hq => h (c.wide _ hq)
    rw [c.stationary g ho,c.stationary g ho,c.stationary g ho]

def relabel (t : ℝ) (_ : Generator p ρ w v F) : Label ≃ Label where
  toFun := c.descend F t
  invFun := c.descend F (-t)
  left_inv := by
    intro q
    rw [← c.descend_add ‹Generator p ρ w v F›,neg_add_cancel,c.start ‹Generator p ρ w v F›]
  right_inv := by
    intro q
    rw [← c.descend_add ‹Generator p ρ w v F›,add_neg_cancel,c.start ‹Generator p ρ w v F›]

end Annulus

namespace Spin

theorem smooth_descent {b : Cylinder} {ρ w a P : ℝ} (ha : 0 < a) (c : Annulus b ρ w)
    (hproj : c.project = point a P) (hW : c.W = zone a) (hm : b.clairaut = roundClairaut)
    {p : Choice} {F : Flow (vector p ρ w)} (g : Generator p ρ w (vector p ρ w) F)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere fun t q => (c.descend F (r t) q).val)
      LabelExtension.regularLabels := by
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have hc : Continuous (fun y : ℝ × Atlas.X => m y.2) :=
    (smooth_m 0).continuous.comp continuous_snd
  by_cases h : roundClairaut q ∈ zone a
  · obtain ⟨U,hsU,hU⟩ := exists_chart ha P q h.2
    have hq : (U x).1 ∈ c.W := by rw [hW,(hU q h.2).1]; exact h
    have hy := c.stays g hq (r t)
    rw [hW] at hy
    let V := fun y : ℝ × Atlas.X => F.G (r y.1) (U y.2)
    have hV : ContDiffAt ℝ n V (t,x) :=
      (contDiff_infty.mp (F.smooth_contact c.pos) n).contDiffAt.comp (t,x)
        (f := fun y : ℝ × Atlas.X => (r y.1,U y.2))
        (((contDiff_infty.mp hr n).comp contDiff_fst).contDiffAt.prodMk
          ((hsU n).comp (t,x) contDiffAt_snd))
    have hT : ContDiffAt ℝ n (fun y => (point a P (V y)).val) (t,x) :=
      (smooth_point ha P (z := V (t,x)) hy.2 n).comp (t,x) hV
    refine hT.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have he : ∀ᶠ y in 𝓝 (t,x), m y.2 ∈ zone a :=
      (hc.tendsto (t,x)).eventually ((zone_open a).mem_nhds h)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : (U y.2).1 ∈ c.W := by rw [hW,(hU l h₂.2).1]; exact h₂
    have h₄ : c.project (U y.2) = l := by rw [hproj]; exact (hU l h₂.2).2
    change onSphere _ (y.1,l.val) = _
    rw [onSphere_eq]
    have h₅ := c.lift g h₃ (r y.1)
    rw [h₄,hproj] at h₅
    exact congrArg Subtype.val h₅
  · have hq : ¬active ρ (m x) := fun ha' => h (hW ▸ c.wide _ ha')
    have hga : IsClosed {u : ℝ | active ρ u} :=
      (isClosed_le continuous_const continuous_id.abs).inter
        (isClosed_le continuous_id.abs continuous_const)
    have he : ∀ᶠ y in 𝓝 (t,x), ¬active ρ (m y.2) :=
      (hc.tendsto (t,x)).eventually (hga.isOpen_compl.mem_nhds hq)
    refine contDiffAt_snd.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : ¬active ρ (b.clairaut l) := by rw [hm]; exact h₂
    change onSphere _ (y.1,l.val) = _
    rw [onSphere_eq]
    exact congrArg Subtype.val (c.stationary g h₃ (r y.1))


/-- The forward and inverse angular maps for any smooth schedule. -/
theorem smooth_relabel {b : Cylinder} {ρ w a P : ℝ} (ha : 0 < a) (c : Annulus b ρ w)
    (hproj : c.project = point a P) (hW : c.W = zone a) (hm : b.clairaut = roundClairaut)
    {p : Choice} {F : Flow (vector p ρ w)} (g : Generator p ρ w (vector p ρ w) F)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    SmoothForward (fun t => c.relabel (r t) g) ∧ SmoothInverse (fun t => c.relabel (r t) g) :=
  ⟨smooth_descent ha c hproj hW hm g hr, smooth_descent ha c hproj hW hm g hr.neg⟩

end Spin
end Twisted.Schedule
end

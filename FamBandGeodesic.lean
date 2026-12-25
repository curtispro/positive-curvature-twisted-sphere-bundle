import FamBandGlue
import FamBandPull

/-!
# Strict contact on the label sphere

The differential is specified by its action on arbitrary differentiable
curves through a label. This avoids any dependence on how a map is
extended off the sphere.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Schedule.Spin
open Resonant Glide Filter Topology

theorem descent_contact {b : Cylinder} {ρ w a P : ℝ} (ha : 0 < a)
    (c : Annulus b ρ w) (hproj : c.project = point a P) (hW : c.W = zone a)
    (hm : b.clairaut = roundClairaut) {p : Choice} {F : Flow (vector p ρ w)}
    (g : Generator p ρ w (vector p ρ w) F) (t : ℝ)
    {γ : ℝ → Label} {v : Atlas.X} (hγ : HasDerivAt (fun u => (γ u).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun u => (c.descend F t (γ u)).val) v' 0 ∧
      alpha a P (c.descend F t (γ 0)).val v' = alpha a P (γ 0).val v := by
  have hc : ContinuousAt (fun s => roundClairaut (γ s)) 0 :=
    (smooth_m 0).continuous.continuousAt.comp (f := fun s => (γ s).val) hγ.continuousAt
  by_cases h : roundClairaut (γ 0) ∈ zone a
  · obtain ⟨U,hsU,hU⟩ := exists_chart ha P (γ 0) h.2
    let Z := fun s => U (γ s).val
    let z := Z 0
    have hz : z.1 ∈ c.W := by
      change (U (γ 0).val).1 ∈ c.W
      rw [hW,(hU (γ 0) h.2).1]; exact h
    have hy := c.stays g hz t
    rw [hW] at hy
    have h₀ : |z.1| < 1 := by rw [hW] at hz; exact hz.2
    let l := fderiv ℝ U (γ 0).val v
    have hl : HasDerivAt Z l 0 :=
      ((hsU 1).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hG := (F.smooth_fixed (smooth_vector p c.pos w) t 1).differentiable le_rfl z
    let l' := fderiv ℝ (F.G t) z l
    have hl' : HasDerivAt (fun s => F.G t (Z s)) l' 0 :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl
    have he : ∀ᶠ s in 𝓝 (0:ℝ), roundClairaut (γ s) ∈ zone a :=
      hc.eventually ((zone_open a).mem_nhds h)
    have h₁ : (fun s => (γ s).val) =ᶠ[𝓝 0] fun s => develop a P (Z s) := by
      filter_upwards [he] with s hs
      exact congrArg Subtype.val (hU (γ s) hs.2).2.symm
    have h₂ : (fun s => (c.descend F t (γ s)).val) =ᶠ[𝓝 0]
        fun s => develop a P (F.G t (Z s)) := by
      filter_upwards [he] with s hs
      have h₃ : (U (γ s).val).1 ∈ c.W := by
        rw [hW,(hU (γ s) hs.2).1]; exact hs
      have hh := c.lift g h₃ t
      rw [hproj,(hU (γ s) hs.2).2] at hh
      exact congrArg Subtype.val hh
    have hx : DifferentiableAt ℝ (develop a P) z :=
      (smooth_point ha P h₀ 1).differentiableAt le_rfl
    have hx' : DifferentiableAt ℝ (develop a P) (F.G t z) :=
      (smooth_point ha P hy.2 1).differentiableAt le_rfl
    have hv := hγ.unique ((hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl).congr_of_eventuallyEq h₁)
    refine ⟨_,(hx'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl' rfl).congr_of_eventuallyEq h₂,?_⟩
    have ee : (γ 0).val = develop a P z := h₁.eq_of_nhds
    have ee' : (c.descend F t (γ 0)).val = develop a P (F.G t z) := h₂.eq_of_nhds
    rw [ee',ee,hv]
    change pullForm a P l' (F.G t z) = pullForm a P l z
    rw [contact_coordinates ha P hy.2,contact_coordinates ha P h₀]
    exact F.strict_contact c.pos t z l
  · have hq : ¬active ρ (roundClairaut (γ 0)) := fun ha' => h (hW ▸ c.wide _ ha')
    have hga : IsClosed {u : ℝ | active ρ u} := isClosed_Icc.preimage continuous_id.abs
    have he : ∀ᶠ s in 𝓝 (0:ℝ), ¬active ρ (roundClairaut (γ s)) :=
      hc.eventually (hga.isOpen_compl.mem_nhds hq)
    have h₁ : (fun s => (c.descend F t (γ s)).val) =ᶠ[𝓝 0] (fun s => (γ s).val) := by
      filter_upwards [he] with s hs
      exact congrArg Subtype.val (c.stationary g (by rw [hm]; exact hs) t)
    exact ⟨v,hγ.congr_of_eventuallyEq h₁,congrArg (fun x => alpha a P x v) h₁.eq_of_nhds⟩

theorem Plan.strict {n : ℕ} {u ρ C : ℝ} {p : Choice}
    (x : Plan n u ρ C p) (t : ℝ)
    {γ : ℝ → Label} {v : Atlas.X} (hγ : HasDerivAt (fun s => (γ s).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun s => (x.G t (γ s)).val) v' 0 ∧
      alpha (u^2) (amplitude n) (x.G t (γ 0)).val v' =
        alpha (u^2) (amplitude n) (γ 0).val v := by
  let c := (initialSetup n x.hu x.hρ x.hs x.h).chart
  exact descent_contact (P := amplitude n) (sq_pos_of_pos x.hu) c rfl rfl rfl
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n))) t hγ

end Twisted.Schedule.Spin
end

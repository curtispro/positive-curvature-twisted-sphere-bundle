import FamAdaptive

/-! A small compactly supported perturbation of the identity is
uniformly small in the norm of the first derivative. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Tilt
open Filter Topology

local notation "E" => ℝ × Atlas.X

private theorem tube {K : Set E} (hK : IsCompact K) (P : ℝ → E → Prop)
    (h : ∀ x ∈ K, ∀ᶠ z : ℝ × E in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, P t x := by
  let S := {z : ℝ × E | P z.1 z.2}
  have he : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior he
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton 0))] with t ht
  intro x hx
  exact (show (t,x) ∈ S from interior_subset (hsub (show (t,x) ∈ U ×ˢ V from ⟨ht,hv hx⟩)))

variable {K : Set E} (F : ℝ → E → E)
  (h0 : F 0 = id)
  (hs : ∀ x, ∀ k : ℕ, ContDiffAt ℝ k (Function.uncurry F) (0,x))
  (hK : IsCompact K)
  (hout : ∀ t, ∀ x ∉ K, F t x = x)

include hs hK hout in
theorem eventually_smooth (k : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContDiff ℝ k (F t) := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, ContDiffAt ℝ k (F t) x := by
    apply tube hK
    intro x _
    filter_upwards [(hs x k).eventually (by simp)] with z hz
    exact hz.comp (f := fun y : E => (z.1,y)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [h] with t ht
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ K
  · exact ht x hx
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hout t y hy

include h0 hs hK hout in
theorem derivative_small :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, ‖fderiv ℝ (F t - id) x‖ ≤ (1/2:ℝ) := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, ‖fderiv ℝ (F t - id) x‖ ≤ (1/2:ℝ) := by
    apply tube hK
    intro x _
    let G : (ℝ × E) → E → E := fun z => F z.1 - id
    have hg : ContDiffAt ℝ 1 (Function.uncurry G) ((0,x),x) := by
      have hp : ContDiffAt ℝ 1 (fun z : (ℝ × E) × E => (z.1.1,z.2)) ((0,x),x) := by
        fun_prop
      exact ((hs x 1).comp (f := fun z : (ℝ × E) × E => (z.1.1,z.2)) ((0,x),x) hp).sub contDiffAt_snd
    have hd : ContinuousAt (fun z : ℝ × E => ‖fderiv ℝ (F z.1 - id) z.2‖) (0,x) :=
      (hg.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by simp)).continuousAt.norm
    have he : ‖fderiv ℝ (F 0 - id) x‖ < (1/2:ℝ) := by simp [h0]
    filter_upwards [hd.eventually (gt_mem_nhds he)] with y hy using le_of_lt hy
  filter_upwards [h] with t ht
  intro x
  by_cases hx : x ∈ K
  · exact ht x hx
  have he : F t - id =ᶠ[𝓝 x] (0 : E → E) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hout t y hy]
  rw [he.fderiv_eq]
  simp

end Twisted.Tilt
end




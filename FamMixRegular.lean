import FamMixPull

/-! Smooth extension of a bilinear regular-cylinder correction. Joint
    differentiability is required only after applying the bilinear form
    to two vector arguments. No values off the spin sphere matter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Twisted.Glide.Mix
open Atlas Hopf Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {A : ℝ → Label ≃ Label}
  {F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ}

theorem core_zero (A : ℝ → Label ≃ Label)
    (h0 : ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → F (t,q.val) = 0)
    (c : Chart) (x : Atlas.X) (hx : Atlas.w x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, pullback A F c y i j = 0 := by
  obtain ⟨δ,hδ,h⟩ := h0
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  have he : ∀ᶠ y in 𝓝 x, chartDepth c y < δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hx]; exact hδ))
  filter_upwards [he] with y hy
  intro i j
  by_cases hw : Atlas.w y = 0
  · simp only [pullback,if_pos hw]
  have h₁ : time c y < δ ∨ Real.pi - δ < time c y := by
    rw [chartDepth_eq c hw] at hy
    split at hy
    · exact Or.inr (by linarith)
    · exact Or.inl hy
  simp only [pullback,if_neg hw,inverseMap_eq A c hw,
    h (time c y) (inverseLabel A c y hw) (time_regular c hw) h₁,LinearMap.zero_apply]

theorem regular_pullback (hi : SmoothInverse A)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n
      (fun z : (ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X) => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ LabelExtension.regularLabels})
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (i j : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun y => pullback A F c y i j) x := by
  let f := fun y => (inverseMap A c y,
    fderiv ℝ (inverseMap A c) y (Atlas.e i),
    fderiv ℝ (inverseMap A c) y (Atlas.e j))
  let s : Set ((ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X)) :=
    {z | z.1 ∈ LabelExtension.regularLabels}
  have h₁ := inverseMap_smooth hi c hw
  have hd := h₁.fderiv_right (m := ∞) (by simp)
  have hf : ContDiffAt ℝ n f x :=
    contDiffAt_infty.mp (h₁.prodMk ((hd.clm_apply (contDiffAt_const (c:=Atlas.e i))).prodMk
      (hd.clm_apply (contDiffAt_const (c:=Atlas.e j))))) n
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ s := by
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
    change inverseMap A c y ∈ LabelExtension.regularLabels
    rw [inverseMap_eq A c hy]
    exact ⟨time_regular c hy,(inverseLabel A c y hy).property⟩
  have h := ((hF n _ hs.self_of_nhds).comp x hf.contDiffWithinAt
    (Set.mapsTo_preimage f s)).contDiffAt hs
  apply h.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  simp only [pullback,if_neg hy,Function.comp_apply,f]

theorem pullback_smooth (hi : SmoothInverse A)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n
      (fun z : (ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X) => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ LabelExtension.regularLabels})
    (h0 : ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → F (t,q.val) = 0)
    (c : Chart) (i j : I4) (n : ℕ) :
    ContDiff ℝ n (fun y => pullback A F c y i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hw : Atlas.w x = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [core_zero A h0 c x hw] with y hy
    exact hy i j
  exact regular_pullback hi hF c hw i j n

theorem variation (hi : SmoothInverse A)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n
      (fun z : (ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X) => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ LabelExtension.regularLabels})
    (h0 : ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → F (t,q.val) = 0)
    (hs : ∀ t (q : Label), regular t → ∀ u v, F (t,q.val) u v = F (t,q.val) v u) :
    Atlas.Variation (pullback A F) :=
  ⟨pullback_smooth hi hF h0,pullback_symmetric A hs,pullback_compatible hi F⟩

end Twisted.Glide.Mix

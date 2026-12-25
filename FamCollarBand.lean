import FamCollarSection

/-! Match the compact-band estimate to the same physical coordinate and
the ordinary derivatives used by the cylinder Levi-Civita calculation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.FamCollar
open Filter Topology PolarCalculation ScaledBlocks
variable {t ε r ρ : ℝ}

theorem first_profile_eq (ht : regular t) : RoundBlocks.profile t = f₁ t := by
  rw [RoundBlocks.profile,show (1:ℝ)/2 * Real.sin t^2 = Real.sin t^2/2 by ring,
    ← f₁_orbit ht,Real.sqrt_sq (f₁_pos ht).le]

theorem band_form (ht : regular t) (ξ : Vec) :
    (interiorBlocks t).value ξ = RoundBlocks.referenceForm t (ξ 1) (ξ 0) (ξ 2) (ξ 4) (ξ 3) := by
  have ha : RoundBlocks.profile =ᶠ[𝓝 t] f₁ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using first_profile_eq hx
  have hb : RoundBlocks.reflected =ᶠ[𝓝 t] f₂ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using first_profile_eq (reflected_regular hx)
  simp only [RoundBlocks.referenceForm,ha.eq_of_nhds,hb.eq_of_nhds,ha.deriv_eq,hb.deriv_eq,
    ha.deriv.deriv_eq,hb.deriv.deriv_eq,interiorBlocks,Blocks.value,cyclic,RoundBlocks.form,
    RoundBlocks.cyclicA,RoundBlocks.cyclicC,form,rate₁,rate₂,rad₁,rad₂]
  ring

theorem compact_band (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, ρ ≤ t → ρ ≤ reflected t → ∀ ξ : Vec,
      κ * mass 1 1 ξ ≤ (interiorBlocks t).value ξ := by
  have hs : Set.Icc ρ (Real.pi-ρ) ⊆ Set.Ioo 0 Real.pi := by
    intro x hx
    exact ⟨hρ.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hρ)⟩
  obtain ⟨κ,hκ,hb⟩ := RoundBlocks.interior_band isCompact_Icc hs
  refine ⟨κ,hκ,?_⟩
  intro t ht ht' ξ
  have hx : t ∈ Set.Icc ρ (Real.pi-ρ) := ⟨ht,by unfold reflected at ht'; linarith⟩
  rw [band_form (hs hx)]
  convert hb t hx (ξ 1) (ξ 0) (ξ 2) (ξ 4) (ξ 3) using 1
  unfold mass
  ring

theorem end_model (κ : ℝ) {x : ℝ} (hx : 0 < x)
    (h : Expansion (χ ε r x) (Twisted.Profile.dot (χ ε r) x) (Twisted.Profile.dot (Twisted.Profile.dot (χ ε r)) x)
      (1/256) x (blocks ε r x)) :
    Weighted.Model κ x (weight ε r x) (blocks ε r x).value := by
  refine .endRegion (E := 0) hx rfl h le_rfl ?_ ?_
  · intro i j; norm_num
  · intro ξ; simp [perturbation]

end Twisted.FamCollar
end

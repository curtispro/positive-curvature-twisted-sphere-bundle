import StepRescale
import StepMirror
import StepInterior

/-!
# A single matching width for the two ends

The reflected spin coordinate is negative, so the compact angular set
must contain the full interval from −2π to 2π. Away from the collars the
loss is zero. At either end, subtracting the ideal density costs at most
the supremum of its continuous radial extension.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.First9
open PolarCalculation Radial.Scaled

def Small (U V : ℝ → Label → ℝ → ℝ → ℝ) : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ q : Label,
    ∀ s ∈ Rescale9.angles, ∀ t : ℝ, 0 < t → t ≤ 3*δ →
      |spinQ (U δ q) (V δ q) s t| ≤ C

theorem radial_bound : ∃ C : ℝ, 0 < C ∧ ∀ t, regular t → |radialH t| ≤ C := by
  have hc := density_cont.comp radial_cont (Set.mapsTo_image radialMap _)
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hc.mul speed_cont)
  refine ⟨|M|+1,by positivity,?_⟩
  intro t ht
  have hb := hM t (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
  rw [Real.norm_eq_abs] at hb
  rw [radialH,orbit_identity _ (radial_interior ht)]
  exact hb.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

theorem ideal_bound : ∃ C : ℝ, 0 < C ∧ ∀ p, special p → ∀ s t, regular t →
    |RealMoments.density p s t| ≤ C := by
  obtain ⟨C,hC,h⟩ := radial_bound
  refine ⟨C,hC,?_⟩
  intro p hp s t ht
  obtain ⟨o,φ,x,he⟩ := Level8.euler_of_special hp
  rw [RealMoments.density_model he,ModelMoments.density_formula o φ x s ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Real.sin (s+Level8.θ o φ x))),
    abs_of_nonneg (sq_nonneg (Real.cos (s+Level8.θ o φ x)))]
  have ha := mul_le_mul_of_nonneg_right (h t ht) (sq_nonneg (Real.sin (s+Level8.θ o φ x)))
  have hb := mul_le_mul_of_nonneg_right (h (Real.pi-t) (reflected_regular ht))
    (sq_nonneg (Real.cos (s+Level8.θ o φ x)))
  apply (add_le_add ha hb).trans
  rw [← mul_add,Real.sin_sq_add_cos_sq,mul_one]

theorem joint_loss (hl : Small u v)
    (hr : Small (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q))) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ q, special q →
      ∀ t ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) (2*Real.pi),
        |loss δ q t s| ≤ C := by
  obtain ⟨L,ε,hL,hε,hleft⟩ := hl
  obtain ⟨R,η,hR,hη,hright⟩ := hr
  obtain ⟨M,hM,hideal⟩ := ideal_bound
  refine ⟨max L R + M,min ε η,by positivity,lt_min hε hη,?_⟩
  intro δ hδ hsmall q hq t _ s hs
  have hs' : s ∈ Rescale9.angles :=
    ⟨le_trans (neg_nonpos.mpr (by positivity)) hs.1,hs.2⟩
  have hn : -s ∈ Rescale9.angles :=
    ⟨neg_le_neg hs.2,le_trans (neg_nonpos.mpr hs.1) (by positivity)⟩
  obtain ⟨hε',hη'⟩ := lt_min_iff.mp hsmall
  unfold loss
  split_ifs with ht
  · by_cases hm : 2*δ < t ∧ 2*δ < Real.pi-t
    · rw [middle hδ hm.1 hm.2,sub_self,abs_zero]
      positivity
    have hb : |matchedDensity δ q s t| ≤ max L R := by
      unfold matchedDensity
      by_cases ht' : t ≤ 3*δ
      · exact (hleft δ hδ hε' q s hs' t ht.1 ht').trans (le_max_left L R)
      have ht'' : Real.pi-t ≤ 3*δ := by
        by_contra! hc
        exact hm ⟨by linarith,by linarith⟩
      have hh : regular (Real.pi-t) := reflected_regular ht
      have h := hright δ hδ hη' q (-s) hn (Real.pi-t) hh.1 ht''
      rw [spinQ_mirror _ _ _ hh,neg_neg,sub_sub_cancel] at h
      exact h.trans (le_max_right L R)
    exact (abs_sub _ _).trans (add_le_add hb (hideal q hq s t ht))
  · rw [abs_zero]
    positivity

theorem joint (hl : Small u v)
    (hr : Small (fun δ q => mirror (v δ q)) (fun δ q => mirror (u δ q))) :
    ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ p, special p → ∀ i, 1/2 < total d p i := by
  obtain ⟨C,ε,hC,hε,h⟩ := joint_loss hl hr
  exact width_of_bound hε hC h

end Twisted.First9
end

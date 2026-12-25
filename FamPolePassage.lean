import FamPoleMode

/- The two spin phases agree with the chosen Abel data on the whole
   oscillation, including the clamped southern half and both turns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
variable {u ρ v t : ℝ} {n : ℕ} {p : Choice}

lemma passage_at (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side)
    (hv : u ≤ v) (h1 : v < 1) (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (α : ℝ) :
    field P i (flow (u^2) (amplitude n) (t*ratio (n+3)) (L (α/2) (meridian v))).val =
      signal (n+3) P.f i v (order n/2*α) (t*ratio (n+3)) := by
  have h₀ := hu.trans_le hv
  have hv' : |v| < 1 := by rwa [abs_of_pos h₀]
  have hq : u^2 ≤ roundClairaut (meridian v) ^ 2 := by rw [meridian_level hv'];gcongr
  rw [flow_left (sq_pos_of_pos hu),at_clock hu _ _ _ hq,glide,meridian_drift hu hv' hv]
  let x := left (az v (2*t)/(2*order n)) (raw v t)
  change field P i (left (α/2) x) = _
  have he : (order n:ℝ)*(α/2) = order n/2*α := by ring
  by_cases hc : 0 < cos (2*t)
  · have hp : pos n x * P.f i true (h x) =
        mode (n+3) 1 v (P.f i true) (t*ratio (n+3)) :=
      (northern_mode h₀ h1 hc hl hr n _).1
    have hn : neg n x * P.f i false (h x) =
        mode (n+3) (-1) v (P.f i false) (t*ratio (n+3)) :=
      (northern_mode h₀ h1 hc hl hr n _).2
    rw [field,pos_left,neg_left,h_left,he,mul_assoc,mul_assoc _ (neg n x),hp,hn,signal]
  · have hz : z (raw v t) ≤ 0 := by
      rw [raw_z hv']
      exact mul_nonpos_of_nonneg_of_nonpos (height_pos h₀ h1).le (le_of_not_gt hc)
    have hs : z (left (α/2) x) ≤ 0 := by rw [z_left];unfold x;rw [z_left];exact hz
    have hf (e : Bool) : P.f i e 1 = 0 := by
      by_contra h
      have h' := P.support i e (subset_tsupport _ h)
      linarith [h'.2]
    rw [south hρ _ _ _ hs]
    simp [signal,mode_eq,latitude_raw h₀ h1,h,max_eq_right hz,hf]

theorem passage (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) : Passage P := by
  intro i v hv h1 α s
  have hv' : |v| < 1 := by rwa [abs_of_pos (hu.trans_le hv)]
  have hp := ratio_pos (n:=n+3) (by omega)
  have hc := Resonant.period_pos (n:=n+3) (by omega)
  let q := L (α/2) (meridian v)
  have hq : u^2 ≤ roundClairaut q ^ 2 := by
    change u^2 ≤ m (left (α/2) (meridian v).val)^2
    rw [m_left,show m (meridian v).val=v from meridian_level hv']
    gcongr
  have hf := period_field hu P i q hq
  rw [period_eq hu n q hq] at hf
  have hg := (P.average i v (order n/2*α) hv h1.le).periodic
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico hc s (-Resonant.period (n+3)/2)
  let s' := s-k • Resonant.period (n+3)
  have hl : -π ≤ 2*(s'/ratio (n+3)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    unfold s'
    unfold Resonant.period at *
    linarith
  have hr : 2*(s'/ratio (n+3)) ≤ π := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    unfold s'
    unfold Resonant.period at *
    linarith
  have he := passage_at hu hρ P i hv h1 hl hr α
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact (hf.sub_zsmul_eq k).symm.trans (he.trans (hg.sub_zsmul_eq k))

end Twisted.Schedule.Spin.BandJet
end

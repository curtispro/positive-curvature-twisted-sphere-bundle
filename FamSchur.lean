import Section4

/-! Uniform loss after minimizing on the four slope directions. This uses
the same weighted blocks and row estimates as the all-plane estimate.
No inverse with a uniform lower spectral bound is required. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open ScaledBlocks

variable {B : Quadratic} {H : Six → Six → ℝ} {κ C x w : ℝ}

theorem Rows.schur_bound (h : Rows C x w H)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) (hw : 0 ≤ w) (hb : w ≤ 2)
    (v : Vec) :
    (2*mixedRow H v)^2 ≤ 80*C^2*mass x w v := by
  let a (i : Fin 5) := (H 5 i.castSucc + H i.castSucc 5) / 2
  have ha (i : Fin 5) : |a i| ≤ 2*C*collar x w i.castSucc := by
    have h₁ := h.bound hc hx hu hw hb 5 i.castSucc
    have h₂ := h.bound hc hx hu hw hb i.castSucc 5
    rw [show collar x w 5 = 0 from rfl,zero_add] at h₁
    rw [show collar x w 5 = 0 from rfl,add_zero] at h₂
    unfold a
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₁,h₂,abs_add_le (H 5 i.castSucc) (H i.castSucc 5)]
  have hm : (∑ i : Fin 5, (collar x w i.castSucc * v i)^2) = mass x w v := by
    simp [Fin.sum_univ_succ,collar,mass,mul_pow,Real.sq_sqrt hw]
    ring
  have h₂ : (∑ i : Fin 5, (a i * v i)^2) ≤ (2*C)^2 * mass x w v := by
    rw [← hm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow,mul_pow (collar x w i.castSucc),← mul_assoc,← mul_pow (2*C) (collar x w i.castSucc)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((ha i).trans (le_abs_self _))) (sq_nonneg _)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 5 => (1:ℝ)) (fun i => a i * v i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at hh
  change (2 * ∑ i : Fin 5, a i * v i)^2 ≤ _
  linarith only [hh,h₂]

theorem Model.mass_bound {F : Vec → ℝ} (h : Model κ x w F) (hw : 0 ≤ w) (v : Vec) :
    min κ (1/512) * mass x w v ≤ F v := by
  let ξ : Six → ℝ := ![v 0,v 1,v 2,v 3,v 4,0]
  have hv : transverse ξ = v := by funext i; fin_cases i <;> rfl
  have h' := h.lower hw ξ
  rw [← mass_eq hw,hv] at h'
  exact h'

def ceilingLoss (κ C : ℝ) := 20*C^2/min κ (1/512)

theorem weighted_loss (hk : 0 < κ) (hc : 0 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hw : 0 ≤ w) (hb : w ≤ 2)
    (hB : Model κ x w (fun v => B v v)) (hH : Rows C x w H)
    (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) :
    schurLoss B (mixedRow H) ≤ ceilingLoss κ C := by
  have hp : 0 < min κ (1/512) := by positivity
  have he : ceilingLoss κ C = (80*C^2/min κ (1/512))/4 := by
    unfold ceilingLoss
    ring
  rw [he]
  apply schurLoss_upper hpd (by positivity)
  intro v _
  refine (hH.schur_bound hc hx hu hw hb v).trans ?_
  exact (show 80*C^2*mass x w v =
      80*C^2/min κ (1/512)*(min κ (1/512)*mass x w v) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left (hB.mass_bound hw v) (by positivity))

theorem minimized (k : ℝ) (hs : ∀ u v, B u v = B v u)
    (hpd : ∀ v : Vec, v ≠ 0 → 0 < B v v) (H : Six → Six → ℝ) :
    IsLeast {r : ℝ | ∃ v : Vec, v 3 = 0 ∧ r = k+B v v+2*mixedRow H v}
      (k - schurLoss B (mixedRow H)) := by
  have hp (v) : 0 ≤ B v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpd v hv).le
  obtain ⟨h₁,h₂⟩ := schur_minimum hs hp (schurSolution_mem B (mixedRow H))
    (schurSolution_stationary (mixedRow H) hpd)
  rw [schurLoss_eq _ hpd]
  refine ⟨⟨-schurSolution B (mixedRow H),by simp [schurSolution_mem],by linarith only [h₂]⟩,?_⟩
  rintro r ⟨v,hv,rfl⟩
  linarith only [h₁ v hv]
end Twisted.Weighted
end

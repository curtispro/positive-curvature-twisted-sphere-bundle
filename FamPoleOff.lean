import FamPoleChosen

/- Physical longitude modes have conjugate nontrivial return multipliers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant BandRealization
open scoped ComplexConjugate
variable {n : ℕ} {p : Choice} {ρ u : ℝ}

lemma translate (hu : 0 < u) (n : ℕ) (q : Label) (t : ℝ) :
    flow (u^2) (amplitude n) (t + τ (u^2) (amplitude n) q) q =
      L (angle (u^2) (amplitude n) q) (flow (u^2) (amplitude n) t q) := by
  rw [flow_add (sq_pos_of_pos hu),turn,flow_left (sq_pos_of_pos hu)]
  rfl

lemma off (hu : 0 < u) (hρ : 0 < ρ) (hd : u < ρ/2)
    (P : Profiles (n+3) p ρ u) (i : Side) (q : Label) (ζ θ s : ℝ)
    (hq : |roundClairaut q| < u) :
    PoleData i (p.angular ρ (roundClairaut q) ζ)
      (fun t => (wave (-θ) * field P i (flow (u^2) (amplitude n) (s+t) q).val).re) := by
  let f := fun t => (flow (u^2) (amplitude n) (s+t) q).val
  let r := angle (u^2) (amplitude n) q
  let T := τ (u^2) (amplitude n) q
  let z := wave (order n*r)
  have ho : Odd (order n) := ⟨n+2,by rw [order_eq];omega⟩
  have hn : z ≠ 1 := by
    intro h
    have h' := (phase_odd _ ho (Glide.δ (u^2) (amplitude n) q)).symm.trans h
    have he := ((high_modes n (sq_pos_of_pos hu)).2 q).mp h'
    nlinarith [sq_abs (roundClairaut q), abs_nonneg (roundClairaut q)]
  have hs (t : ℝ) : f (t+T) = left r (f t) := by
    unfold f T
    rw [← add_assoc,translate hu]
    rfl
  let U := fun t => wave (-θ) * (pos n (f t) * P.f i true (h (f t)))
  let V := fun t => wave (-θ) * (neg n (f t) * P.f i false (h (f t)))
  apply PoleData.nonresonant (τ := T) (ρ := z) (U := U) (V := V)
  · rw [Choice.angular_size,cutoff_left hρ (hq.trans hd).le];norm_num
  · exact hn
  · exact phase_norm _
  · intro t
    unfold U z
    rw [hs,pos_left,h_left]
    ring
  · intro t
    unfold V z
    rw [hs,neg_left,h_left,← conj_wave (order n*r)]
    change _ = conj _ * _
    ring
  · intro t
    rw [field,mul_add,Complex.add_re]

lemma period_field (hu : 0 < u) (P : Profiles (n+3) p ρ u) (i : Side)
    (q : Label) (hq : u^2 ≤ roundClairaut q ^ 2) :
    Function.Periodic (fun t => field P i (flow (u^2) (amplitude n) t q).val)
      (τ (u^2) (amplitude n) q) := by
  let b := angle (u^2) (amplitude n) q
  have ho : Odd (order n) := ⟨n+2,by rw [order_eq];omega⟩
  have hw : wave (order n * b) = 1 :=
    (phase_odd _ ho (Glide.δ (u^2) (amplitude n) q)).trans
      (((high_modes n (sq_pos_of_pos hu)).2 q).mpr hq)
  intro t
  dsimp only
  rw [translate hu]
  simp only [L,field,h_left,pos_left,neg_left,← conj_wave]
  simp only [b] at hw
  rw [hw,map_one,one_mul,one_mul]

end Twisted.Schedule.Spin.BandJet
end

import FamPoleRotate

/- Spin reversal, including its longitude on the specific westward
   section used in the angular ODE. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Twisted.End8 (spinI rotateI)
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization

def rev := spinI (-(π/2))

lemma rev_m (q : Label) : m (rev q).val = -m q.val := by
  simp [rev,m,spinI,rotateI]
  ring

lemma rev_y (q : Label) : y (rev q).val = -y q.val := by
  simp [rev,y,spinI,rotateI];ring

lemma rev_energy (q : Label) : W (rev q).val = W q.val := by
  rw [W,W,rev_m,rev_y,neg_sq,neg_sq]

lemma rev_spin (q : Label) (t : ℝ) : Hopf.spin t (rev q) = rev (Hopf.spin (-t) q) := by
  apply Subtype.ext
  funext j; fin_cases j <;> simp [rev,spinI,rotateI,Hopf.spin,Hopf.rotate] <;> ring

lemma rev_W (q : Label) (t : ℝ) :
    W (Hopf.rotate t (rev q).val) = W (Hopf.rotate (-t) q.val) := by
  change W (Hopf.spin t (rev q)).val = W (Hopf.spin (-t) q).val
  rw [rev_spin,rev_energy]

lemma rev_time (a p : ℝ) (q : Label) (t : ℝ) :
    (Glide.clock a).time t (p,(rev q).val) = -(Glide.clock a).time (-t) (p,q.val) := by
  let f := fun s => 1+p^2 * Glide.cap a (W (Hopf.rotate s q.val))
  change (∫ s in (0:ℝ)..t, 1+p^2 * Glide.cap a (W (Hopf.rotate s (rev q).val))) =
    -(∫ s in (0:ℝ)..-t, f s)
  simp_rw [rev_W]
  change (∫ s in (0:ℝ)..t, f (-s)) = _
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

lemma rev_bend (a p : ℝ) (q : Label) (t : ℝ) :
    bend a t (p,(rev q).val) = bend a (-t) (p,q.val) := by
  let f := fun s => p^2*m q.val * quotient a (W (Hopf.rotate s q.val))
  change (∫ s in (0:ℝ)..t, p^2*m (rev q).val * quotient a (W (Hopf.rotate s (rev q).val))) =
    (∫ s in (0:ℝ)..-t, f s)
  simp_rw [rev_W,rev_m,mul_neg,neg_mul]
  change (∫ s in (0:ℝ)..t, -f (-s)) = _
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_symm,neg_neg]

lemma rev_flow (a p t : ℝ) (q : Label) :
    flow a p t (rev q) = rev (flow a p (-t) q) := by
  obtain ⟨s,hs⟩ := (Glide.clock a).onto t (p,(rev q).val)
  rw [← hs,at_time,rev_time,neg_neg,at_time,glide,glide,rev_bend,rev_spin]
  exact L_spinI _ _ _

lemma rev_meridian {v : ℝ} (hv : |v| < 1) :
    rev (meridian v) = L (-(π/2)) (meridian (-v)) := by
  apply Subtype.ext
  funext j; fin_cases j <;>
    simp [rev,spinI,rotateI,meridian,clamp_eq hv,clamp_eq (show |-v| < 1 by rwa [abs_neg]),
      L,left,r,s,sub_eq_add_neg]

lemma rev_chart {v u : ℝ} (hv : |v| < 1) (p α t : ℝ) :
    flow (u^2) p t (L (α/2) (meridian (-v))) =
      rev (flow (u^2) p (-t) (L ((α+π)/2) (meridian v))) := by
  rw [← rev_flow,show rev (L ((α+π)/2) (meridian v)) =
    L ((α+π)/2) (rev (meridian v)) from (L_spinI _ _ _).symm,
    rev_meridian hv,← L_add,show (α+π)/2+-(π/2) = α/2 by ring]

lemma rev_field {n : ℕ} {p : Choice} {ρ u : ℝ} (P : Profiles (n+3) p ρ u)
    (i : Side) (q : Label) :
    field P i (rev q).val = -Complex.I * field P i q.val := by
  simp only [rev,spinI,spin,show wave (-(π/2)) = -Complex.I by simp [wave_eq]]

end Twisted.Schedule.Spin.BandJet
end

import FamPoleMeans

/- The plateau clock and integrated longitude correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background

lemma order_pos (n : ℕ) : 0 < (order n:ℝ) := by linarith [large n]

lemma ratio_eq (n : ℕ) : ratio (n+3) = 1+1/(order n : ℝ) := by
  have he : (order n : ℝ) = 2*((n:ℝ)+3)-1 := by rw [order_eq];push_cast;ring
  have hd : (order n:ℝ) ≠ 0 := (order_pos n).ne'
  unfold ratio
  push_cast
  rw [← he,show 2*((n:ℝ)+3)=order n+1 by linarith]
  field_simp

lemma period_eq {u : ℝ} (hu : 0 < u) (n : ℕ) (q : Label)
    (hq : u^2 ≤ roundClairaut q ^ 2) :
    τ (u^2) (amplitude n) q = Resonant.period (n+3) := by
  rw [Resonant.period,ratio_eq]
  exact plateau_time (sq_pos_of_pos hu) (order_pos n) _ hq

lemma at_clock {u : ℝ} (hu : 0 < u) (n : ℕ) (q : Label) (t : ℝ)
    (hq : u^2 ≤ roundClairaut q ^ 2) :
    flow (u^2) (amplitude n) (t*ratio (n+3)) q = glide (u^2) (amplitude n) t q := by
  have he : (Glide.clock (u^2)).time t (amplitude n,q.val) = t*ratio (n+3) := by
    simp [Clock.time,Glide.clock,track,elapsed,cap_on_plateau (sq_pos_of_pos hu) q hq,
      intervalIntegral.integral_const,ratio_eq,amplitude,sq_size (order_pos n)]
    ring
  rw [← he,at_time]

def height (v : ℝ) := √(1-v^2)

lemma meridian_z {v : ℝ} (hv : |v| < 1) : z (meridian v).val = height v := by
  have he : y (meridian v).val = 0 := by simp [y,meridian]
  have hm : m (meridian v).val = v := meridian_level hv
  have hs := unit (meridian v)
  rw [Glide.W,he,hm] at hs
  have hp : 0 ≤ z (meridian v).val := by simp [z,meridian,r,s]; positivity
  rw [height,show 1-v^2 = z (meridian v).val ^ 2 from by linarith,sqrt_sq hp]

lemma meridian_y (v : ℝ) : y (meridian v).val = 0 := by simp [y,meridian]

lemma meridian_drift {u v : ℝ} (hu : 0 < u) (hv : |v| < 1) (hl : u ≤ v)
    (n : ℕ) (t : ℝ) :
    bend (u^2) t (amplitude n,(meridian v).val) =
      (2*t + phaseAngle (height v * cos (2*t)) (-(height v * sin (2*t))) v) /
        (2*order n) := by
  let q := meridian v
  let Y := fun s => y (Hopf.rotate s q.val)
  let Z := fun s => z (Hopf.rotate s q.val)
  have hm : m q.val = v := meridian_level hv
  have hw : u^2 ≤ roundClairaut q ^ 2 := by rw [meridian_level hv];gcongr
  have h0 : 0 < v := hu.trans_le hl
  have he : bend (u^2) t (amplitude n,q.val) = amplitude n^2 *
      (∫ s in (0:ℝ)..t, v/(Y s^2+v^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change amplitude n^2*m q.val * quotient (u^2) (Glide.W (Hopf.rotate s q.val)) = _
    rw [quotient,cap_on_plateau (sq_pos_of_pos hu) q hw,Glide.W,m_spin,hm]
    unfold Y;ring
  have hh (s : ℝ) : HasDerivAt (fun r => phaseAngle (Z r) (Y r) v / 2 + r)
      (v/(Y s^2+v^2)) s := by
    have h := spin_energy q s
    rw [hm] at h
    apply (((phaseAngle_hasDerivAt h0 h (dz q.val s) (dy q.val s)).div_const 2).fun_add
      (hasDerivAt_id' s)).congr_deriv
    unfold Y;ring
  have cy : Continuous Y := continuous_iff_continuousAt.mpr (fun s => (dy q.val s).continuousAt)
  have hc : Continuous (fun s => v/(Y s^2+v^2)) :=
    continuous_const.div ((cy.pow 2).add continuous_const) (fun s => by positivity)
  have hz : phaseAngle (Z 0) (Y 0) v = 0 := by simp [phaseAngle,Y,y_spin,q,meridian_y]
  have hY : Y t = -(height v * sin (2*t)) := by simp [Y,q,y_spin,meridian_z hv,meridian_y]
  have hZ : Z t = height v * cos (2*t) := by simp [Z,q,z_spin,meridian_z hv,meridian_y]
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh s)
    (hc.intervalIntegrable _ _),hz,hY,hZ,amplitude,sq_size (order_pos n)]
  have ho := order_pos n
  field_simp
  ring

end Twisted.Schedule.Spin.BandJet
end

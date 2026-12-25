import FamPoleOff

/- At zero target amplitude the actual angle may be tapered. Twisting
   the zero-mean complex signal by the angle discrepancy keeps mean zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant BandRealization

def full (i : Side) (A : Angular) : ℝ := match i with
  | .minus => -(3 * arcsin A.frame.s) + A.ε * Band.dp A.frame A.x A.y
  | .plus => arcsin A.frame.s + A.ε * Band.dq A.frame A.x A.y

lemma project (b x c s : ℝ) (Z : ℂ) (hc : cos b = c) (hs : sin b = s) :
    (wave (-(b+x)) * Z).re = projected c s x Z.re Z.im := by
  simp [wave_eq,-Complex.ofReal_cos,-Complex.ofReal_sin,cos_add,sin_add,hc,hs,projected]
  ring

lemma rotate (i : Side) (A : Angular) (hA : 0 < A.frame.c) (Z : ℂ) :
    (wave (-full i A) * Z).re = rotated A i Z.re Z.im := by
  have hc : cos (arcsin A.frame.s) = A.frame.c := by
    rw [cos_arcsin,show 1-A.frame.s^2 = A.frame.c^2 from by linarith [A.frame.circle],
      sqrt_sq hA.le]
  have hs : sin (arcsin A.frame.s) = A.frame.s :=
    sin_arcsin (by nlinarith [A.frame.circle]) (by nlinarith [A.frame.circle])
  cases i
  · apply project
    · rw [cos_neg,cos_three_mul,hc,Band.a,←A.frame.align]
      linear_combination 4*A.frame.c * A.frame.circle
    · rw [sin_neg,sin_three_mul,hs,Band.b,←A.frame.align]
      linear_combination 4*A.frame.s * A.frame.circle
  · exact project _ _ _ _ _ hc hs

lemma full_eq {u ρ t m : ℝ} (ht : 0 < t) (ht' : t < 1) (hd : u < ρ/2)
    (i : Side) (ζ : ℝ) (hm : active ρ m) :
    full i ((smallChoice t ht).angular ρ m ζ) = Normal.argument i u ρ t m ζ := by
  have h₁ : min (1/8) (t/8) = t/8 := min_eq_right (by linarith)
  have h₂ : min (1/2) (t/2) = t/2 := min_eq_right (by linarith)
  cases i <;> by_cases he : m < 0 <;>
    simp only [full,smallChoice,Normal.argument,Normal.taper_one hd hm,Choice.angular,
      Choice.orient,he,Schedule.reverse,Band.ofSmallSin,h₁,h₂,Band.dp,Band.dq,
      Band.a,Band.b,Band.r,Band.t,if_pos,one_mul,neg_mul,mul_neg] <;> simp

lemma project_mean {n : ℕ} {g : ℝ → ℂ} {z : ℂ} {u ρ t m : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hρ : 0 < ρ) (hd : u < ρ/2)
    (i : Side) (ζ : ℝ) (hg : Mean (n+3) g z)
    (hx : z.re = componentX ((smallChoice t ht).angular ρ m ζ) i)
    (hy : z.im = componentY ((smallChoice t ht).angular ρ m ζ) i) :
    PoleData i ((smallChoice t ht).angular ρ m ζ)
      (fun s => (wave (-Normal.argument i u ρ t m ζ) * g s).re) := by
  let A := (smallChoice t ht).angular ρ m ζ
  let v := Normal.argument i u ρ t m ζ
  let D := wave (full i A - v)
  have hc : 0 < A.frame.c := by
    have := (smallChoice_bounds ht).2.2.1
    simp [A,Choice.angular,Choice.orient]
    split <;> exact this
  have hv : D*z = z := by
    by_cases hm : active ρ m
    · have hh : full i A = v := full_eq ht ht' hd i ζ hm
      simp [D,hh,wave]
    · have hz : z = 0 := by
        apply Complex.ext <;> cases i <;>
          simp [hx,hy,componentX,componentY,Choice.angular,inactive hρ hm]
      rw [hz,mul_zero]
  have h := (hg.mul D).poles (by omega) i A (by rw [hv];exact hx) (by rw [hv];exact hy)
  have he (s : ℝ) : rotated A i (D*g s).re (D*g s).im = (wave (-v) * g s).re := by
    have hh : wave (-full i A)*D = wave (-v) := by
      change Level8.phase _ * Level8.phase _ = Level8.phase _
      rw [← Level8.phase_add]; congr 1; ring
    rw [← rotate i A hc,← mul_assoc,hh]
  simp_rw [he] at h
  exact h

end Twisted.Schedule.Spin.BandJet
end

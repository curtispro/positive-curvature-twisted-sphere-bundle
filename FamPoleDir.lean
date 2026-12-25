import FamPoleAngle
/- The meridian azimuth and the direction of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
open scoped ComplexConjugate


def az (v b : ℝ) :=
  b + phaseAngle (height v * cos b) (-(height v * sin b)) v

def signed (b x : ℝ) := if 0 ≤ sin b then x else -x
def dir (v d b : ℝ) := signed b (arccos (v/d))

lemma signed_bound {x b : ℝ} (hx : 0 ≤ x) :
    -(π/2) ≤ signed b (arccos x) ∧ signed b (arccos x) ≤ π/2 := by
  unfold signed
  have := arccos_nonneg x
  have := arccos_le_pi_div_two.mpr hx
  split <;> constructor <;> linarith

lemma height_sq {v : ℝ} (hv : 0 < v) (h1 : v < 1) : height v ^ 2 = 1-v^2 := by
  exact sq_sqrt (by nlinarith)

lemma height_pos {v : ℝ} (hv : 0 < v) (h1 : v < 1) : 0 < height v :=
  sqrt_pos.mpr (by nlinarith)

lemma north_range {b : ℝ} (hl : -π ≤ b) (hr : b ≤ π) (hc : 0 < cos b) :
    -(π/2) < b ∧ b < π/2 := by
  constructor
  · by_contra! h
    have hh := cos_nonpos_of_pi_div_two_le_of_le (x:=-b) (by linarith) (by linarith [pi_pos])
    rw [cos_neg] at hh
    exact hc.not_ge hh
  · exact lt_of_not_ge fun h => hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos]))

lemma az_eq {v d b : ℝ} (hv : 0 < v) (h1 : v < 1) (hd : 0 < d)
    (he : d^2=1-(height v*cos b)^2) (hl : -π ≤ b) (hr : b ≤ π) (hc : 0 < cos b) :
    az v b = signed b (arccos (Longitude.argument v d)) := by
  have hu := height_pos hv h1
  have hx := (phaseAngle_trig hv hd (height_sq hv h1) he).1
  have eq : Longitude.argument v d = cos (az v b) := by
    rw [Longitude.argument,az,hx,show 1-d^2=(height v*cos b)^2 by linarith,
      sqrt_sq (by positivity)]
    change v * (height v*cos b) / (d * height v) = _
    field_simp
  obtain ⟨hp,hq⟩ := north_range hl hr hc
  let D := -(height v * cos b) * -(height v * sin b) / ((-(height v * sin b))^2+v^2+v)
  change b + arctan D = _
  rw [eq,signed]
  change b + arctan D = if _ then arccos (cos (b+arctan D)) else -arccos (cos (b+arctan D))
  split
  · rename_i h
    have h₁ : 0 ≤ b := le_of_not_gt fun h' =>
      h.not_gt (sin_neg_of_neg_of_neg_pi_lt h' (by linarith [pi_pos]))
    have h₂ : 0 ≤ arctan D := arctan_nonneg.mpr (by unfold D;rw [neg_mul_neg]; positivity)
    rw [arccos_cos (by positivity) (by linarith [arctan_lt_pi_div_two D])]
  · rename_i h
    have h₁ : b < 0 := lt_of_not_ge fun h' => h (sin_nonneg_of_nonneg_of_le_pi h' hr)
    have h₂ : arctan D < 0 := lt_of_not_ge fun h' => by
      have h₃ := arctan_nonneg.mp h'
      unfold D at h₃
      exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity))
        (neg_pos.mpr (mul_neg_of_pos_of_neg hu (lt_of_not_ge h)))) (by positivity)).not_ge h₃
    rw [← cos_neg (b+arctan D),arccos_cos (by linarith) (by linarith [neg_pi_div_two_lt_arctan D]),neg_neg]

lemma dir_trig {v d b : ℝ} (hv : 0 < v) (h1 : v < 1) (hd : 0 < d)
    (he : d^2=1-(height v*cos b)^2) :
    cos (dir v d b) = v/d ∧ sin (dir v d b) = height v*sin b/d := by
  have h₁ : d^2=v^2+(height v*sin b)^2 := by
    rw [he,mul_pow,mul_pow,height_sq hv h1]
    linear_combination (v^2-1)*sin_sq_add_cos_sq b
  have hvd : v/d ≤ 1 := (div_le_one hd).mpr (by nlinarith [sq_nonneg (height v*sin b)])
  have h₂ : 1-(v/d)^2=(height v*sin b/d)^2 := by field_simp;linarith
  have h₃ : cos (arccos (v/d)) = v/d := cos_arccos (by have : 0 < v/d := (by positivity);linarith) hvd
  have h₄ : sin (arccos (v/d)) = |height v*sin b/d| := by rw [sin_arccos,h₂,sqrt_sq_eq_abs]
  unfold dir signed
  split
  · exact ⟨h₃, h₄.trans (abs_of_nonneg (by unfold height;positivity))⟩
  · rename_i hh
    have h : height v*sin b/d < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (height_pos hv h1) (lt_of_not_ge hh)) hd
    rw [cos_neg,sin_neg,h₃,h₄,abs_of_neg h,neg_neg]
    exact ⟨rfl,rfl⟩

end Twisted.Schedule.Spin.BandJet
end

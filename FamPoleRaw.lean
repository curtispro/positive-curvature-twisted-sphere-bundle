import FamPoleComplex
/- The meridian azimuth and the direction of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
open scoped ComplexConjugate


lemma raw_bounds {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    0 < z (raw v t) ∧ z (raw v t) < 1 := by
  rw [raw_z (by rwa [abs_of_pos hv])]
  have hu := height_pos hv h1
  constructor
  · positivity
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hu.le (cos_le_one _))
      (by nlinarith [height_sq hv h1])

lemma raw_sq {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    let d := h (raw v t)
    0 < d ∧ d^2=1-(height v*cos (2*t))^2 := by
  obtain ⟨hs,hq⟩ := raw_bounds hv h1 hc
  have hu : 0 < 1-z (raw v t)^2 := by nlinarith
  dsimp only [h]
  rw [max_eq_left hs.le,sq_sqrt hu.le,← raw_z (by rwa [abs_of_pos hv] : |v|<1)]
  exact ⟨sqrt_pos.mpr hu,rfl⟩

lemma lon_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    lon (raw v t) = wave (az v (2*t)) := by
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  obtain ⟨hC,hS⟩ := phaseAngle_trig hv hd (height_sq hv h1) he
  rw [lon,raw_uv (by rwa [abs_of_pos hv] : |v|<1)]
  apply Complex.ext
  · rw [wave_re,az,hC,Complex.div_ofReal_re]
  · rw [wave_im,az,hS,Complex.div_ofReal_im]

lemma orient_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    U (raw v t) * conj (V (raw v t)) / h (raw v t) =
      wave (-dir v (h (raw v t)) (2*t)) := by
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  obtain ⟨hC,hS⟩ := dir_trig hv h1 hd he
  rw [raw_dir (by rwa [abs_of_pos hv] : |v|<1)]
  apply Complex.ext
  · rw [wave_re,cos_neg,hC,Complex.div_ofReal_re]
  · rw [wave_im,sin_neg,hS,Complex.div_ofReal_im,← neg_div]

lemma raw_halves {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) :
    let x := raw v t
    let a := az v (2*t)
    let b := dir v (h x) (2*t)
    U x / g x = wave ((a-b)/2) ∧ V x / k x = wave ((a+b)/2) := by
  let x := raw v t
  have hv' : |v| < 1 := by rwa [abs_of_pos hv]
  obtain ⟨hs,hq⟩ := raw_bounds hv h1 hc
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  have hk : 0 < k x := sqrt_pos.mpr (by change 0 < 1-z (raw v t);linarith)
  have hg : 0 < g x := sqrt_pos.mpr (by change 0 < 1+z (raw v t);linarith)
  have hh : g x * k x = h x := by
    unfold x g k h
    rw [← Real.sqrt_mul (by linarith),max_eq_left hs.le,show (1+z (raw v t))*(1-z (raw v t))=
      1-z (raw v t)^2 by ring]
  apply halves
  · have hn : V x * conj (V x) = (k x : ℂ)^2 :=
      V_norm (Hopf.spin t (meridian v)) hq
    rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,hn,sq,div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') (Complex.ofReal_ne_zero.mpr hk.ne')
  · rw [div_mul_div_comm,← Complex.ofReal_mul,hh]
    exact lon_raw hv h1 hc
  · rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,← Complex.ofReal_mul,hh]
    exact orient_raw hv h1 hc
  · rw [Complex.div_ofReal_re]
    obtain ⟨h₁,h₂⟩ := north_range hl hr hc
    exact div_pos (raw_positive hv' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) hg
  · rw [az_eq hv h1 hd he hl hr hc]
    exact signed_bound (by unfold Longitude.argument; positivity)
  · exact signed_bound (by positivity)

end Twisted.Schedule.Spin.BandJet
end

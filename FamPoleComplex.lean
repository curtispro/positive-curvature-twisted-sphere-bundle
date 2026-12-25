import FamPoleDir
/- The meridian azimuth and the direction of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
open scoped ComplexConjugate


def raw (v t : ℝ) := Hopf.rotate t (meridian v).val

lemma raw_z {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    z (raw v t) = height v * cos (2*t) := by
  simp [raw,z_spin,meridian_z hv,meridian_y]

lemma raw_polar {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    raw v t = ![r v*cos t,-s v*sin t,-s v*cos t,r v*sin t] := by
  simpa [L_zero] using polar hv 0 t

lemma raw_uv {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    U (raw v t) * V (raw v t) = ⟨v*cos (2*t),sin (2*t)⟩ := by
  have hr : r v^2=(1+v)/2 := Real.sq_sqrt (by linarith [(abs_lt.mp hv).1])
  have hs : s v^2=(1-v)/2 := Real.sq_sqrt (by linarith [(abs_lt.mp hv).2])
  rw [raw_polar hv]
  apply Complex.ext <;> simp [U,V,Real.cos_two_mul,Real.sin_two_mul]
  · linear_combination (cos t^2-sin t^2)*(hr-hs) - v*sin_sq_add_cos_sq t
  · linear_combination 2*(cos t*sin t)*(hr+hs)

lemma raw_dir {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    U (raw v t) * conj (V (raw v t)) = ⟨v,-(height v*sin (2*t))⟩ := by
  have hx (x : Atlas.X) : U x * conj (V x) = ⟨m x,y x⟩ := by
    apply Complex.ext <;> simp [U,V,m,y] <;> ring
  have hm : m (meridian v).val = v := meridian_level hv
  simp [hx,raw,m_spin,hm,y_spin,meridian_z hv,meridian_y]

lemma raw_positive {v t : ℝ} (hv : |v| < 1) (ht : t ∈ Set.Ioo (-(π/2)) (π/2)) :
    0 < (U (raw v t)).re := by
  have hr : 0 < r v := sqrt_pos.mpr (by linarith [(abs_lt.mp hv).1])
  have hs : 0 < s v := sqrt_pos.mpr (by linarith [(abs_lt.mp hv).2])
  have hc := cos_pos_of_mem_Ioo ht
  rw [raw_polar hv]
  simp [U]
  nlinarith [mul_pos hr hc,mul_pos hs hc]

lemma V_norm (q : Label) (hq : z q.val < 1) :
    V q.val * conj (V q.val) = (k q.val : ℂ)^2 := by
  have h := q.property
  simp only [Fin.sum_univ_succ] at h
  change q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))) = 1 at h
  rw [← Complex.ofReal_pow,k,sq_sqrt (by linarith)]
  apply Complex.ext <;> simp [V,z]
  · linear_combination h
  · ring

lemma wave_plus (a b : ℝ) : wave a * wave b = wave (a+b) :=
  (Level8.phase_add _ _).symm

lemma wave_re (a : ℝ) : (wave a).re = cos a := by
  simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma wave_im (a : ℝ) : (wave a).im = sin a := by
  simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma halves {P Q : ℂ} {a b : ℝ} (hv : Q * conj Q = 1)
    (h₁ : P * Q = wave a) (h₂ : P * conj Q = wave (-b))
    (hp : 0 < P.re) (ha : -(π/2) ≤ a ∧ a ≤ π/2) (hb : -(π/2) ≤ b ∧ b ≤ π/2) :
    P = wave ((a-b)/2) ∧ Q = wave ((a+b)/2) := by
  have he : P^2=wave ((a-b)/2)^2 := by
    rw [sq (wave _),wave_plus,show (a-b)/2 + (a-b)/2=a+-b by ring,← wave_plus,
      ← h₁,← h₂,mul_mul_mul_comm,hv,mul_one,sq]
  have hf : P = wave ((a-b)/2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
    · exact hh
    rw [hh,Complex.neg_re,wave_re] at hp
    have hn := Real.cos_nonneg_of_mem_Icc (x:=(a-b)/2)
      ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
    linarith
  refine ⟨hf, mul_left_cancel₀ (a:=P) ?_ ?_⟩
  · intro h
    rw [h,Complex.zero_re] at hp
    exact hp.false
  · rw [h₁,hf,wave_plus,show (a-b)/2+(a+b)/2=a by ring]

end Twisted.Schedule.Spin.BandJet
end

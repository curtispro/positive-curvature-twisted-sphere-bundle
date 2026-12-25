import FamPoleRaw
/- The meridian azimuth and the direction of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
open scoped ComplexConjugate


lemma mode_eq (n : ℕ) (σ v t : ℝ) (f : ℝ → ℂ) :
    let d := latitude (n+3) v (t * ratio (n+3))
    mode (n+3) σ v f (t * ratio (n+3)) =
      wave (σ * (((n+3:ℕ):ℝ) * signed (2*t) (arccos (Longitude.argument v d))) -
        dir v d (2*t) / 2) * f d := by
  have he : 2*(t * ratio (n+3))/ratio (n+3) = 2*t := by
    have hp := ratio_pos (n:=n+3) (by omega)
    field_simp
  dsimp only
  rw [mode,he]
  split <;> rename_i hh
  · simp only [signed,dir,if_pos hh,passageValue,Resonant.phase]
  · simp only [signed,dir,if_neg hh,Resonant.phase]
    congr 2
    ring

lemma latitude_raw {v : ℝ} (hv : 0 < v) (h1 : v < 1) (n : ℕ) (t : ℝ) :
    latitude (n+3) v (t * ratio (n+3)) = h (raw v t) := by
  have he : 2*(t*ratio (n+3))/ratio (n+3) = 2*t := by
    have hp := ratio_pos (n:=n+3) (by omega)
    field_simp
  have hv' : |v|<1 := by rwa [abs_of_pos hv]
  rw [latitude,north,he,h,raw_z hv',← height_sq hv h1,← mul_pow,
    mul_max_of_nonneg _ _ (height_pos hv h1).le,mul_zero]

lemma twisted_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (n : ℕ) :
    let x := raw v t
    let a := az v (2*t)
    let b := dir v (h x) (2*t)
    let y := left (a/(2*order n)) x
    pos n y = wave ((n+3:ℕ)*a-b/2) ∧ neg n y = wave (-((n+3:ℕ)*a)-b/2) := by
  obtain ⟨hU,hV⟩ := raw_halves hv h1 hc hl hr
  have hp := order_pos n
  have he : (order n:ℝ)*(az v (2*t)/(2*order n))=az v (2*t)/2 := by field_simp
  have hw : wave (az v (2*t))^(n+2) = wave ((n+2:ℕ)*az v (2*t)) :=
    (Level8.phase_mul _ _).symm
  dsimp only
  rw [pos_left,neg_left,he,pos,neg,hU,hV,lon_raw hv h1 hc,hw,
    wave_plus,wave_plus,wave_plus,conj_wave,wave_plus]
  constructor <;> congr 1 <;> push_cast <;> ring

lemma northern_mode {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (n : ℕ) (f : ℝ → ℂ) :
    let x := raw v t
    let y := left (az v (2*t)/(2*order n)) x
    pos n y * f (h y) = mode (n+3) 1 v f (t*ratio (n+3)) ∧
    neg n y * f (h y) = mode (n+3) (-1) v f (t*ratio (n+3)) := by
  obtain ⟨hp,hn⟩ := twisted_raw hv h1 hc hl hr n
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  simp only [mode_eq,latitude_raw hv h1,h_left,hp,hn,one_mul,neg_one_mul,
    ← az_eq hv h1 hd he hl hr hc,and_self]

end Twisted.Schedule.Spin.BandJet
end

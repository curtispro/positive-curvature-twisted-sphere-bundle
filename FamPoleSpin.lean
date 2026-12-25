import FamGap

/- Smooth spin-one normal covectors for both high longitude modes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant
open scoped ContDiff ComplexConjugate

def U (x : Atlas.X) : ℂ := ⟨x 0 - x 2, x 3 + x 1⟩
def V (x : Atlas.X) : ℂ := ⟨x 0 + x 2, x 3 - x 1⟩

lemma U_spin (t : ℝ) (x : Atlas.X) : U (rotateI t x) = wave t * U x := by
  apply Complex.ext <;> simp [U,rotateI,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

lemma V_spin (t : ℝ) (x : Atlas.X) : V (rotateI t x) = wave (-t) * V x := by
  apply Complex.ext <;> simp [V,rotateI,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

lemma U_left (t : ℝ) (x : Atlas.X) : U (left t x) = wave t * U x := by
  apply Complex.ext <;> simp [U,left,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

lemma V_left (t : ℝ) (x : Atlas.X) : V (left t x) = wave t * V x := by
  apply Complex.ext <;> simp [V,left,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

lemma U_smooth : ContDiff ℝ ∞ U := by
  unfold U; simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 0 - x 2) (by fun_prop)).add ((Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 3 + x 1) (by fun_prop)).mul contDiff_const)

lemma V_smooth : ContDiff ℝ ∞ V := by
  unfold V; simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 0 + x 2) (by fun_prop)).add ((Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 3 - x 1) (by fun_prop)).mul contDiff_const)

lemma conj_wave (t : ℝ) : conj (wave t) = wave (-t) := by
  apply Complex.ext <;> simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma wave_cancel (t : ℝ) : wave t * wave (-t) = 1 := by
  change Level8.phase t * Level8.phase (-t) = 1
  rw [← Level8.phase_add,add_neg_cancel]
  simp [Level8.phase]

def h (x : Atlas.X) := √(1 - (max (z x) 0)^2)
def g (x : Atlas.X) := √(1 + z x)
def k (x : Atlas.X) := √(1 - z x)

def lon (x : Atlas.X) : ℂ := (U x * V x) / h x
def pos (n : ℕ) (x : Atlas.X) : ℂ := U x / g x * lon x ^ (n+2)
def neg (n : ℕ) (x : Atlas.X) : ℂ := conj (V x / k x * lon x ^ (n+2))

lemma lon_spin (t : ℝ) (x : Atlas.X) : lon (rotateI t x) = lon x := by
  rw [lon,lon,U_spin,V_spin,h,h,z_I,mul_mul_mul_comm,wave_cancel,one_mul]

lemma pos_spin (n : ℕ) (t : ℝ) (x : Atlas.X) :
    pos n (rotateI t x) = wave t * pos n x := by
  rw [pos,pos,U_spin,lon_spin,g,g,z_I,mul_div_assoc,mul_assoc]

lemma neg_spin (n : ℕ) (t : ℝ) (x : Atlas.X) :
    neg n (rotateI t x) = wave t * neg n x := by
  rw [neg,neg,V_spin,lon_spin,k,k,z_I,mul_div_assoc,mul_assoc,map_mul,conj_wave,neg_neg]

lemma lon_left (t : ℝ) (x : Atlas.X) : lon (left t x) = wave t^2 * lon x := by
  rw [lon,lon,U_left,V_left,h,h,z_left,mul_mul_mul_comm,mul_div_assoc,sq (wave t)]

lemma wave_power (n : ℕ) (t : ℝ) : wave t * (wave t^2)^(n+2) = wave (order n*t) := by
  rw [← pow_mul,← pow_succ']
  have he : 2 * (n+2) + 1 = order n := by unfold order;omega
  rw [he]
  exact (Level8.phase_mul _ _).symm

lemma pos_left (n : ℕ) (t : ℝ) (x : Atlas.X) :
    pos n (left t x) = wave (order n*t) * pos n x := by
  rw [pos,pos,U_left,lon_left,g,g,z_left,mul_div_assoc,mul_pow,mul_mul_mul_comm,wave_power]

lemma neg_left (n : ℕ) (t : ℝ) (x : Atlas.X) :
    neg n (left t x) = wave (-(order n*t)) * neg n x := by
  rw [neg,neg,V_left,lon_left,k,k,z_left,mul_div_assoc,mul_pow,mul_mul_mul_comm,wave_power,
    map_mul,conj_wave]

end Twisted.Schedule.Spin.BandJet
end

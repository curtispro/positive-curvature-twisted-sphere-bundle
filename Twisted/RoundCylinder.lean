import Twisted.HopfCoords
import Twisted.SpinFlow

/-!
# Round spin cylinder on the odd bundle

On each regular orbit write a label as a unit complex pair (a,b). The two
finite fiber charts have base coordinates b/a and a/b. To differentiate
at a label, keep its chart fixed for nearby labels even if the rule that
selects a chart would switch to the other chart.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf
open scoped ComplexConjugate
open Complex (I)
open Atlas (pack)

theorem a_spin (s : ℝ) (q : Label) :
    a (spin s q) = Real.cos s * a q + Real.sin s * (I * conj (b q)) := by
  apply Complex.ext <;> simp [a,b,spin,rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem b_spin (s : ℝ) (q : Label) :
    b (spin s q) = Real.cos s * b q + Real.sin s * (-I * conj (a q)) := by
  apply Complex.ext <;> simp [a,b,spin,rotate,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem a_hasDerivAt (q : Label) :
    HasDerivAt (fun s => a (spin s q)) (I * conj (b q)) 0 := by
  simp_rw [a_spin]
  simpa using (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (a q)).fun_add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (I * conj (b q))))

theorem b_hasDerivAt (q : Label) :
    HasDerivAt (fun s => b (spin s q)) (-I * conj (a q)) 0 := by
  simp_rw [b_spin]
  simpa using (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (b q)).fun_add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (-I * conj (a q))))

theorem wronskian (q : Label) :
    I * conj (b q) * b q - a q * (-I * conj (a q)) = I := by
  calc
    _ = I * (a q * conj (a q) + b q * conj (b q)) := by ring
    _ = _ := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, unit,
        Complex.ofReal_one, mul_one]

theorem ratioA_hasDerivAt {q : Label} (ha : a q ≠ 0) :
    HasDerivAt (fun s => b (spin s q) / a (spin s q)) (-I / (a q)^2) 0 := by
  apply ((b_hasDerivAt q).fun_div (a_hasDerivAt q) (by simpa [spin_zero] using ha)).congr_deriv
  rw [spin_zero]
  congr 1
  linear_combination -(wronskian q)

theorem ratioB_hasDerivAt {q : Label} (hb : b q ≠ 0) :
    HasDerivAt (fun s => a (spin s q) / b (spin s q)) (I / (b q)^2) 0 := by
  apply ((a_hasDerivAt q).fun_div (b_hasDerivAt q) (by simpa [spin_zero] using hb)).congr_deriv
  rw [spin_zero, wronskian]

theorem pack_hasDerivAt {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => pack (f s) (g s)) (pack df dg) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg

theorem pack_independent {x y : ℂ} (z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i j : Fin 4, pack 0 x i * pack y z j ≠ pack 0 x j * pack y z i := by
  have h1 : ∃ i : Fin 4, pack 0 x i ≠ 0 := by
    by_cases hr : x.re = 0
    · exact ⟨3, fun hi => hx (Complex.ext hr hi)⟩
    · exact ⟨2, hr⟩
  have h2 : ∃ j : Fin 4, pack 0 x j = 0 ∧ pack y z j ≠ 0 := by
    by_cases hr : y.re = 0
    · exact ⟨1, rfl, fun hi => hy (Complex.ext hr hi)⟩
    · exact ⟨0, rfl, hr⟩
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj,hj'⟩ := h2
  refine ⟨i,j,?_⟩
  rw [hj,zero_mul]
  exact mul_ne_zero hi hj'

def ρ (t : ℝ) : ℝ := Real.tan (t/2)
def slope (t : ℝ) : ℝ := (1 + ρ t ^ 2) / 2

theorem half_mem {t : ℝ} (ht : regular t) :
    t/2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h0,hπ⟩ := ht
  constructor <;> linarith

theorem ρ_pos {t : ℝ} (ht : regular t) : 0 < ρ t :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1) (half_mem ht).2

theorem ρ_injective {s t : ℝ} (hs : regular s) (ht : regular t) (h : ρ s = ρ t) : s = t := by
  have he := Real.strictMonoOn_tan.injOn (half_mem hs) (half_mem ht) h
  linarith

theorem ρ_reflect (t : ℝ) : ρ (Real.pi - t) = (ρ t)⁻¹ := by
  rw [ρ,sub_div,Real.tan_pi_div_two_sub,ρ]

theorem slope_pos (t : ℝ) : 0 < slope t := by
  unfold slope
  positivity

theorem ρ_hasDerivAt {t : ℝ} (ht : regular t) : HasDerivAt ρ (slope t) t := by
  have hc := (Real.cos_pos_of_mem_Ioo (half_mem ht)).ne'
  apply ((Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id' t).div_const 2)).congr_deriv
  rw [← Real.inv_one_add_tan_sq hc, one_div, inv_inv, slope, ρ]
  ring

theorem ρ_smooth {t : ℝ} (ht : regular t) (n : ℕ) : ContDiffAt ℝ n ρ t :=
  (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (half_mem ht)).ne').comp t
    (contDiffAt_id.div_const 2)

def source (c : Bool) (q : Label) : ℂ := if c then b q else a q

def patch (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  if c then pack (a q / b q) (ρ t * b q)
  else pack (b q / a q) (ρ t * a q)

def radial (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  pack 0 (slope t * source c q)

def angular (c : Bool) (t : ℝ) (q : Label) : Atlas.X :=
  if c then pack (I / (b q)^2) (ρ t * (-I * conj (a q)))
  else pack (-I / (a q)^2) (ρ t * (I * conj (b q)))

theorem radial_deriv (c : Bool) {t : ℝ} (ht : regular t) (q : Label) :
    HasDerivAt (fun s => patch c s q) (radial c t q) t := by
  cases c
  · exact pack_hasDerivAt (hasDerivAt_const t (b q / a q))
      ((ρ_hasDerivAt ht).ofReal_comp.mul_const (a q))
  · exact pack_hasDerivAt (hasDerivAt_const t (a q / b q))
      ((ρ_hasDerivAt ht).ofReal_comp.mul_const (b q))

theorem angular_deriv {c : Bool} (t : ℝ) {q : Label} (h : source c q ≠ 0) :
    HasDerivAt (fun s => patch c t (spin s q)) (angular c t q) 0 := by
  cases c
  · exact pack_hasDerivAt (ratioA_hasDerivAt (q := q) h)
      ((a_hasDerivAt q).const_mul (ρ t : ℂ))
  · exact pack_hasDerivAt (ratioB_hasDerivAt (q := q) h)
      ((b_hasDerivAt q).const_mul (ρ t : ℂ))

theorem source_ne (q : Label) : source (chart q).1 q ≠ 0 := by
  by_cases ha : a q = 0
  · simpa only [chart,ha,if_pos,source,if_true] using b_ne ha
  · simp [chart,ha,source]

theorem patch_eq (t : ℝ) (q : Label) : patch (chart q).1 t q = point (ρ t) q := by
  unfold chart point
  split <;> rfl

theorem frame_independent {c : Bool} (t : ℝ) {q : Label} (h : source c q ≠ 0) :
    ∃ i j : Fin 4, radial c t q i * angular c t q j ≠ radial c t q j * angular c t q i := by
  have ht := mul_ne_zero (Complex.ofReal_ne_zero.mpr (slope_pos t).ne') h
  cases c
  · exact pack_independent _ ht (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (pow_ne_zero 2 (show a q ≠ 0 from h)))
  · exact pack_independent _ ht (div_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (show b q ≠ 0 from h)))

def cylinder : Cylinder where
  φ := spin
  chart := fun _ q => chart q
  point := fun t q => point (ρ t) q
  T := fun t q => radial (chart q).1 t q
  X := fun t q => angular (chart q).1 t q
  clairaut := roundClairaut
  start := spin_zero
  flow := spin_add
  conserved := spin_conserved
  continuousFlow := spin_continuous
  smoothFlow := ⟨fun p => rotate p.1 p.2, rotate_smooth, fun _ _ => rfl⟩
  independent := fun t q _ => frame_independent t (source_ne q)

theorem cylinder_injective : cylinder.RegularInjective := by
  intro s t p q hs ht h
  obtain ⟨he,hq⟩ := injective (p := p) (q := q) (ρ_pos hs) (ρ_pos ht) h
  exact ⟨ρ_injective hs ht he,hq⟩

theorem T_deriv {t : ℝ} (ht : regular t) (q : Label) :
    HasDerivAt (fun s => cylinder.point s q) (cylinder.T t q) t := by
  simpa only [patch_eq] using radial_deriv (chart q).1 ht q

theorem X_deriv (t : ℝ) (q : Label) :
    HasDerivAt (fun s => patch (chart q).1 t (spin s q)) (cylinder.X t q) 0 :=
  angular_deriv t (source_ne q)

def coordinates : OrbitCoordinates cylinder :=
  OrbitCoordinates.of_injective cylinder_injective

end Twisted.Hopf
end

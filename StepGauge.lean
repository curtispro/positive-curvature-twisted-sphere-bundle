import StepKernel
import StepWeights
import StepPhase
import Section6

/-!
# The round gauge of Sections 5 and 9

The arguments Fp and Y₁ are already in common labels. The profile c
contains its simple pole at the left end, and d the analogous one at
the right end. Only interior values are used for these two functions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Gauge9
open Kernel9 Filter Topology
open scoped ContDiff

def generatorJ (x : Atlas.X) : Atlas.X := ![-x 2,-x 3,x 0,x 1]

def rotateJ (u : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos u • x + Real.sin u • generatorJ x

theorem rotateJ_sq (u : ℝ) (x : Atlas.X) :
    (∑ i, rotateJ u x i ^ 2) = ∑ i, x i ^ 2 := by
  have h₁ : (rotateJ u x 0)^2 + (rotateJ u x 2)^2 = x 0^2 + x 2^2 := by
    simpa [rotateJ,generatorJ,sub_eq_add_neg] using Hopf.rotate_pair u (x 0) (x 2)
  have h₂ : (rotateJ u x 1)^2 + (rotateJ u x 3)^2 = x 1^2 + x 3^2 := by
    simpa [rotateJ,generatorJ,sub_eq_add_neg] using Hopf.rotate_pair u (x 1) (x 3)
  simp only [Fin.sum_univ_succ]
  change (rotateJ u x 0)^2 + ((rotateJ u x 1)^2 + ((rotateJ u x 2)^2 +
      ((rotateJ u x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [h₁,h₂]

def spinJ (u : ℝ) (q : Label) : Label := ⟨rotateJ u q.val,(rotateJ_sq u q.val).trans q.property⟩

def I (F : Label → ℝ) := along End8.spinI F
def J (F : Label → ℝ) := along spinJ F
def K (F : Label → ℝ) := along Hopf.spin F

def χ (t : ℝ) := Real.smoothTransition (2-4*t)
def z (t : ℝ) := Hopf.ρ t ^ 2
def f₁sq (t : ℝ) := Radial.Scaled.a (Radial.Scaled.radialMap t)
def f₂sq (t : ℝ) := f₁sq (Real.pi-t)

def g₁ (u : ℝ) := 3/4 - 1 / (4*(z u+4))
def g₂ (u : ℝ) := 1 + (z u)^2 / (4*z u+1)
def G₁ (t : ℝ) := -(Hopf.ρ t)⁻¹/2 + ∫ u in (0:ℝ)..t, g₁ u
def G₂ (t : ℝ) := ∫ u in (0:ℝ)..t, g₂ u

def A (Fm : Label → ℝ) (q : Label) : ℝ := -U Fm q / 2
def R (Fp : Label → ℝ) (q : Label) : ℝ := U Fp q / 2

def c₀ (Y₁ : Label → ℝ) (q : Label) : ℝ :=
  -Radial.Scaled.slope 0 * primitive Y₁ q
def dπ (Y₂ : Label → ℝ) (q : Label) : ℝ :=
  Radial.Scaled.slope 0 * primitive Y₂ q

def a (Fm Fp : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  -(deriv bMinus t * U Fm q + deriv bPlus t * U Fp q) / 2

def b (Fm Fp : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  (bMinus t * primitive Fm q + bPlus t * primitive Fp q) / 2

def c (Fm Fp Y₁ _Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  χ t * (-G₁ t * I (A Fm) q + c₀ Y₁ q) + χ (Real.pi-t) * G₂ (Real.pi-t) * I (R Fp) q

def d (Fm Fp _Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  χ t * (-G₂ t * J (A Fm) q) + χ (Real.pi-t) * (G₁ (Real.pi-t) * J (R Fp) q + dπ Y₂ q)

def TI (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  f₁sq t * deriv (fun u => c Fm Fp Y₁ Y₂ u q) t + I (a Fm Fp t) q

def TJ (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  f₂sq t * deriv (fun u => d Fm Fp Y₁ Y₂ u q) t + J (a Fm Fp t) q

def LKI (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  I (b Fm Fp t) q + f₁sq t * K (c Fm Fp Y₁ Y₂ t) q + 2*(1-f₁sq t)*d Fm Fp Y₁ Y₂ t q

def LKJ (Fm Fp Y₁ Y₂ : Label → ℝ) (t : ℝ) (q : Label) : ℝ :=
  J (b Fm Fp t) q + f₂sq t * K (d Fm Fp Y₁ Y₂ t) q - 2*(1-f₂sq t)*c Fm Fp Y₁ Y₂ t q


variable {t : ℝ}

theorem reflected_regular (ht : regular t) : regular (Real.pi-t) :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem z_pos (ht : regular t) : 0 < z t := sq_pos_of_pos (Hopf.ρ_pos ht)

theorem f₁sq_eq (ht : regular t) :
    f₁sq t = z t * (z t+4) / ((z t)^2 + 4*z t + 1) := by
  have hr := Hopf.ρ_pos ht
  have hx : Radial.Scaled.radialMap t = Hopf.ρ t / (1+Hopf.ρ t) := by
    have hc := Real.cos_pos_of_mem_Ioo (Hopf.half_mem ht)
    have hd := Radial.Scaled.radial_den (Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩)
    apply (eq_div_iff (show 1+Hopf.ρ t ≠ 0 by positivity)).mpr
    rw [Radial.Scaled.radialMap, Hopf.ρ, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have he : 1 - Hopf.ρ t / (1+Hopf.ρ t) = 1 / (1+Hopf.ρ t) := by field_simp; ring
  rw [f₁sq,hx]
  unfold Radial.Scaled.a Radial.Scaled.U Radial.Scaled.F Radial.Scaled.P Radial.Scaled.s z
  rw [he]
  field_simp
  ring

theorem f₂sq_eq (ht : regular t) :
    f₂sq t = (4*z t+1) / ((z t)^2 + 4*z t + 1) := by
  have hz := z_pos ht
  have he : z (Real.pi-t) = (z t)⁻¹ := by rw [z,Hopf.ρ_reflect,inv_pow,z]
  rw [f₂sq,f₁sq_eq (reflected_regular ht),he]
  field_simp
  ring

theorem f₁sq_pos (ht : regular t) : 0 < f₁sq t := by
  have hz := z_pos ht
  rw [f₁sq_eq ht]
  positivity

theorem f₂sq_pos (ht : regular t) : 0 < f₂sq t :=
  f₁sq_pos (reflected_regular ht)

theorem f₂sq_reflect (t : ℝ) : f₂sq (Real.pi-t) = f₁sq t := by rw [f₂sq,sub_sub_cancel]

theorem z_continuous : ContinuousOn z (Set.Ioo (-Real.pi) Real.pi) := by
  intro y hy
  have hc := Real.cos_pos_of_mem_Ioo (x := y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact (((Real.hasDerivAt_tan hc.ne').continuousAt.comp
    (f := fun s => s/2) (continuousAt_id.div_const 2)).pow 2).continuousWithinAt

private theorem deriv_integral {g : ℝ → ℝ} (ht : regular t)
    (h : ContinuousOn g (Set.Ioo (-Real.pi) Real.pi)) :
    HasDerivAt (fun u => ∫ y in (0:ℝ)..u, g y) (g t) t := by
  have hs : Set.Icc 0 t ⊆ Set.Ioo (-Real.pi) Real.pi :=
    Set.Icc_subset_Ioo (neg_lt_zero.mpr Real.pi_pos) ht.2
  have hm : t ∈ Set.Ioo (-Real.pi) Real.pi := hs ⟨ht.1.le,le_rfl⟩
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (h.mono hs).intervalIntegrable_of_Icc ht.1.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo h t hm
  · exact h.continuousAt (isOpen_Ioo.mem_nhds hm)

theorem G₁_derivative (ht : regular t) : HasDerivAt G₁ (f₁sq t)⁻¹ t := by
  have hc : ContinuousOn g₁ (Set.Ioo (-Real.pi) Real.pi) := by
    unfold g₁
    refine continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (z_continuous.add continuousOn_const)) ?_)
    intro u _
    unfold z
    positivity
  have hp := Hopf.ρ_pos ht
  have hd := (((Hopf.ρ_hasDerivAt ht).inv hp.ne').neg.div_const 2).add (deriv_integral ht hc)
  apply hd.congr_deriv
  rw [f₁sq_eq ht]
  unfold g₁ Hopf.slope z
  field_simp
  ring

theorem G₂_derivative (ht : regular t) : HasDerivAt G₂ (f₂sq t)⁻¹ t := by
  have hc : ContinuousOn g₂ (Set.Ioo (-Real.pi) Real.pi) := by
    unfold g₂
    refine continuousOn_const.add ((z_continuous.pow 2).div
      ((continuousOn_const.mul z_continuous).add continuousOn_const) ?_)
    intro u _
    unfold z
    positivity
  apply (deriv_integral ht hc).congr_deriv
  rw [f₂sq_eq ht,g₂]
  have hz := z_pos ht
  field_simp
  ring


theorem χ_one (ht : t ≤ 1/4) : χ t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem χ_zero (ht : 1/2 ≤ t) : χ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

variable (Fm Fp Y₁ Y₂ : Label → ℝ)

theorem a_left (ht : t < 1/4) : a Fm Fp t = A Fm := by
  have hm : bMinus =ᶠ[𝓝 t] id := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact bMinus_left hy.le
  have hp : bPlus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact (left_profiles hy).2.1
  funext q
  simp only [a,A,hm.deriv_eq,hp.deriv_eq,deriv_id,deriv_const,one_mul,zero_mul,add_zero]

theorem a_right (ht : Real.pi-1/4 < t) : a Fm Fp t = R Fp := by
  have hm : bMinus =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (right_profiles hy).1
  have hp : bPlus =ᶠ[𝓝 t] (fun y => Real.pi-y) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact bPlus_right hy.le
  funext q
  rw [a,hm.deriv_eq,hp.deriv_eq,deriv_const,((hasDerivAt_id' t).const_sub Real.pi).deriv,R]
  ring

theorem c_left (ht : t < 1/4) (q : Label) :
    c Fm Fp Y₁ Y₂ t q = -G₁ t * I (A Fm) q + c₀ Y₁ q := by
  simp only [c,χ_one ht.le,χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ Real.pi-t),
    one_mul,zero_mul,add_zero]

theorem d_left (ht : t < 1/4) (q : Label) :
    d Fm Fp Y₁ Y₂ t q = -G₂ t * J (A Fm) q := by
  simp only [d,χ_one ht.le,χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ Real.pi-t),
    one_mul,zero_mul,add_zero]

theorem c_right (ht : Real.pi-1/4 < t) (q : Label) :
    c Fm Fp Y₁ Y₂ t q = G₂ (Real.pi-t) * I (R Fp) q := by
  simp only [c,χ_one (by linarith : Real.pi-t ≤ 1/4),
    χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ t),one_mul,zero_mul,zero_add]

theorem d_right (ht : Real.pi-1/4 < t) (q : Label) :
    d Fm Fp Y₁ Y₂ t q = G₁ (Real.pi-t) * J (R Fp) q + dπ Y₂ q := by
  simp only [d,χ_one (by linarith : Real.pi-t ≤ 1/4),
    χ_zero (by linarith [Real.pi_gt_three] : 1/2 ≤ t),one_mul,zero_mul,zero_add]

theorem left_collar (ht : regular t) (hl : t < 1/4) (q : Label) :
    TI Fm Fp Y₁ Y₂ t q = 0 ∧ TJ Fm Fp Y₁ Y₂ t q = 0 := by
  have hc : (fun u => c Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (-G₁) u * I (A Fm) q + c₀ Y₁ q) := by
    filter_upwards [Iio_mem_nhds hl] with u hu using c_left Fm Fp Y₁ Y₂ hu q
  have hd : (fun u => d Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (-G₂) u * J (A Fm) q) := by
    filter_upwards [Iio_mem_nhds hl] with u hu using d_left Fm Fp Y₁ Y₂ hu q
  constructor
  · rw [TI,a_left Fm Fp hl,hc.deriv_eq,
      (((G₁_derivative ht).neg.mul_const (I (A Fm) q)).add_const (c₀ Y₁ q)).deriv]
    field_simp [(f₁sq_pos ht).ne']
    ring
  · rw [TJ,a_left Fm Fp hl,hd.deriv_eq,((G₂_derivative ht).neg.mul_const (J (A Fm) q)).deriv]
    field_simp [(f₂sq_pos ht).ne']
    ring

theorem right_collar (ht : regular t) (hr : Real.pi-1/4 < t) (q : Label) :
    TI Fm Fp Y₁ Y₂ t q = 0 ∧ TJ Fm Fp Y₁ Y₂ t q = 0 := by
  have hc : (fun u => c Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (G₂ ∘ fun y => Real.pi-y) u * I (R Fp) q) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu using c_right Fm Fp Y₁ Y₂ hu q
  have hd : (fun u => d Fm Fp Y₁ Y₂ u q) =ᶠ[𝓝 t]
      (fun u => (G₁ ∘ fun y => Real.pi-y) u * J (R Fp) q + dπ Y₂ q) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu using d_right Fm Fp Y₁ Y₂ hu q
  have h₁ := (G₁_derivative (reflected_regular ht)).comp t
    (h := fun u : ℝ => Real.pi-u) ((hasDerivAt_id' t).const_sub Real.pi)
  have h₂ := (G₂_derivative (reflected_regular ht)).comp t
    (h := fun u : ℝ => Real.pi-u) ((hasDerivAt_id' t).const_sub Real.pi)
  constructor
  · rw [TI,a_right Fm Fp hr,hc.deriv_eq,(h₂.mul_const (I (R Fp) q)).deriv]
    simp only [f₂sq_reflect]
    field_simp [(f₁sq_pos ht).ne']
    ring
  · rw [TJ,a_right Fm Fp hr,hd.deriv_eq,((h₁.mul_const (J (R Fp) q)).add_const (dπ Y₂ q)).deriv]
    have he : f₁sq (Real.pi-t) = f₂sq t := rfl
    rw [he]
    field_simp [(f₂sq_pos ht).ne']
    ring


/-- The gauge in the flat plane removes all three of its entries. -/
theorem TT (t : ℝ) (q : Label) :
    2 * deriv (fun u => a Fm Fp u q) t = kTT Fm Fp t q := by
  have hm := (contDiff_infty_iff_deriv.mp bMinus_smooth).2.differentiable (by simp) t
  have hp := (contDiff_infty_iff_deriv.mp bPlus_smooth).2.differentiable (by simp) t
  have hd := (((hm.hasDerivAt.mul_const (U Fm q)).fun_add
    (hp.hasDerivAt.mul_const (U Fp q))).neg.div_const 2).deriv
  change deriv (fun u => a Fm Fp u q) t = _ at hd
  rw [hd, kTT, secondD, secondD]
  ring

theorem TK (hm : Continuous Fm) (hom : Kernel9.Odd Fm)
    (hp : Continuous Fp) (hop : Kernel9.Odd Fp) (t : ℝ) (q : Label) :
    deriv (fun u => b Fm Fp u q) t + K (a Fm Fp t) q = 0 := by
  have hd := (((bMinus_smooth.differentiable (by simp) t).hasDerivAt.mul_const
    (primitive Fm q)).fun_add
    ((bPlus_smooth.differentiable (by simp) t).hasDerivAt.mul_const
    (primitive Fp q))).div_const 2
  have he := ((((U_hasDerivAt hm hom q 0).const_mul (deriv bMinus t)).fun_add
    ((U_hasDerivAt hp hop q 0).const_mul (deriv bPlus t))).neg.div_const 2).deriv
  have hd := hd.deriv
  change deriv (fun u => b Fm Fp u q) t = _ at hd
  change K (a Fm Fp t) q = _ at he
  rw [hd, he, Hopf.spin_zero]
  ring

theorem KK (hm : Continuous Fm) (hom : Kernel9.Odd Fm)
    (hp : Continuous Fp) (hop : Kernel9.Odd Fp) (t : ℝ) (q : Label) :
    2 * K (b Fm Fp t) q = kXX Fm Fp t q := by
  have he := ((((primitive_hasDerivAt hm hom q 0).const_mul (bMinus t)).fun_add
    ((primitive_hasDerivAt hp hop q 0).const_mul (bPlus t))).div_const 2).deriv
  change K (b Fm Fp t) q = _ at he
  rw [he, Hopf.spin_zero, kXX]
  ring

theorem target_left (hc : Continuous Y₁) (ho : Kernel9.Odd Y₁) (q : Label) :
    -K (c₀ Y₁) q = Radial.Scaled.slope 0 * Y₁ q := by
  have hd := ((primitive_hasDerivAt hc ho q 0).const_mul (-Radial.Scaled.slope 0)).deriv
  change K (c₀ Y₁) q = _ at hd
  rw [hd, Hopf.spin_zero]
  ring

theorem target_right (hc : Continuous Y₂) (ho : Kernel9.Odd Y₂) (q : Label) :
    K (dπ Y₂) q = Radial.Scaled.slope 0 * Y₂ q := by
  have hd := ((primitive_hasDerivAt hc ho q 0).const_mul (Radial.Scaled.slope 0)).deriv
  change K (dπ Y₂) q = _ at hd
  rw [hd, Hopf.spin_zero]

end Twisted.Gauge9
end

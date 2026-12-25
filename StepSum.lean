import StepActualY
import StepEuler

/-!
# Summing the spectral output on the three distinguished levels

Linearity of the Fourier synthesis lets us sum the integer columns before
taking real parts. The common denominator in the interpolation table is
removed exactly, including the additional square root on the meridians.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Level8
open Spectral8 Interpolation

private theorem synth_add (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (a b : Fin 10 → ℂ) :
    synth o φ x ℓ (fun i => a i + b i) = synth o φ x ℓ a + synth o φ x ℓ b := by
  cases o <;> simp only [synth,mul_add,Finset.sum_add_distrib,add_div]

private theorem synth_list (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (l : List Term) :
    (l.map fun t => synth o φ x ℓ (fun i => column ℓ i t)).sum =
      synth o φ x ℓ (fun i => (l.map fun t => column ℓ i t).sum) := by
  induction l with
  | nil => cases o <;> simp [synth]
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (synth_add o φ x ℓ (fun i => column ℓ i t)
      (fun i => (l.map fun t => column ℓ i t).sum)).symm

private def coeff (ℓ : ℕ) (t : Term) : ℤ := if ℓ = 3 then coeff3 t else coeff1 t

private theorem sum_scaled (ℓ : ℕ) (i : Fin 10) (l : List Term) :
    (l.map fun t => End8.scale ℓ * ((entry ℓ i t : ℂ) *
        (coeff ℓ t : ℂ) / (commonScale : ℂ))).sum =
      End8.scale ℓ * (((l.foldr (fun t a => entry ℓ i t * coeff ℓ t + a) (0:ℤ) : ℤ) : ℂ) /
        (commonScale : ℂ)) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,List.foldr_cons,ih,Int.cast_add,Int.cast_mul,
      add_div,mul_add]

private theorem sum_column {ℓ : ℕ} (hl : ℓ = 3 ∨ ℓ = 1) (i : Fin 10) :
    (terms.map fun t => column ℓ i t).sum =
      End8.scale ℓ * (normalized ℓ (coeff ℓ) i : ℂ) := by
  have h : terms.map (fun t => column ℓ i t) =
      terms.map (fun t => End8.scale ℓ * ((entry ℓ i t : ℂ) *
        (coeff ℓ t : ℂ) / (commonScale : ℂ))) := by
    apply List.map_congr_left
    intro t ht
    have hn := (degrees ht).1
    exact column_eq i ht (by omega)
  rw [h,sum_scaled,normalized,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  rfl

private theorem synth_real (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (w : Fin 10 → ℚ) (b : ℝ) :
    (synth o φ x ℓ (fun i => (b:ℂ) * (w i : ℂ))).re = b * series o φ x ℓ w := by
  have hp (u : ℝ) (a : ℚ) :
      (phase u * ((b:ℂ) * (a:ℂ))).re = b * ((a:ℝ) * Real.cos u) := by
    rw [phase_formula,← Complex.ofReal_ratCast]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  cases o
  · simp only [synth,series,Complex.div_ofReal_re,Complex.re_sum,hp,
      ← Finset.mul_sum,mul_div_assoc]
  · exact hp _ _
  · exact hp _ _

private theorem sum_real {o : Orbit} {q : Label} {φ x : ℝ} (he : Euler o q φ x)
    {ℓ : ℕ} (hl : ℓ = 3 ∨ ℓ = 1) :
    ((terms.map fun t => End8.rep ℓ t.n (weightedY ℓ t) q.val).sum).re =
      (if ℓ = 3 then Real.sqrt 2 else 1) * series o φ x ℓ (normalized ℓ (coeff ℓ)) := by
  have h : terms.map (fun t => End8.rep ℓ t.n (weightedY ℓ t) q.val) =
      terms.map (fun t => synth o φ x ℓ (fun i => column ℓ i t)) :=
    List.map_congr_left (fun _ ht => he.column_synth hl ht)
  rw [h,synth_list]
  have hs : End8.scale ℓ = ((if ℓ = 3 then Real.sqrt 2 else 1 : ℝ) : ℂ) := by
    by_cases hℓ : ℓ = 3 <;> simp [End8.scale,hℓ]
  simp_rw [sum_column hl,hs]
  exact synth_real _ _ _ _ _ _

/-- The spectral operator on the actual real endpoint polynomial has
the Fourier expansion prescribed by the two interpolation tables. -/
theorem y_minus {o : Orbit} {q : Label} {φ x : ℝ} (he : Euler o q φ x) :
    Spectral8.realY End8.minus q = Y₂ o φ x := by
  rw [realY_expansion,Complex.add_re,sum_real he (Or.inl rfl),sum_real he (Or.inr rfl)]
  simp only [Y₂,if_true,show (1:ℕ) ≠ 3 by decide,if_false,one_mul]
  rfl

theorem y_minus_cos {o : Orbit} {q : Label} {φ x : ℝ} (he : Euler o q φ x) :
    Spectral8.realY End8.minus q = Real.cos (θ o φ x) :=
  (y_minus he).trans (table o φ x)

end Twisted.Level8
end

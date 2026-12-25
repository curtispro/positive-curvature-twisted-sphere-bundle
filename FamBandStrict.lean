import FamBandContact
import FamBandVariation

/-!
# Preservation of the contact form

On the universal cover of each resonant annulus the actual differential
of every time map preserves ds + (m/2) dλ. The proof differentiates
the pullback along the variational equation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Resonant
open Schedule
open scoped ContDiff

def form (q a : Cover) : ℝ := a.2.2 + q.1 * a.2.1 / 2

variable {p : Choice} {δ w : ℝ}

theorem form_vector (p : Choice) (δ w : ℝ) (q : Cover) :
    form q (vector p δ w q) = H p δ w q := by
  simp only [vector,form]
  ring

theorem form_deriv {x y : ℝ → Cover} {a b : Cover} {t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun s => form (x s) (y s)) (form (x t) b + a.1 * (y t).2.1 / 2) t := by
  have h₁ : HasDerivAt (fun s => (x s).1) a.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ hx
  have h₂ : HasDerivAt (fun s => (y s).2) b.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ hy
  have h₃ : HasDerivAt (fun s => (y s).2.1) b.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h₂
  have h₄ : HasDerivAt (fun s => (y s).2.2) b.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h₂
  exact (h₄.fun_add ((h₁.fun_mul h₃).div_const 2)).congr_deriv (by unfold form; ring)

theorem dH_flow (p : Choice) (hd : 0 < δ) (w : ℝ) (q a : Cover) :
    fderiv ℝ (H p δ w) q a =
      ((vector p δ w q).2.1 * a.1 - (vector p δ w q).1 * a.2.1) / 2 := by
  have hz : fderiv ℝ (H p δ w) q (0,0,1) = 0 := by
    have hg : HasDerivAt (fun s => (q.1,q.2.1,s)) (0,0,1) q.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have h := (smooth_H p hd w).differentiable (by simp) q
    exact (h.hasFDerivAt.comp_hasDerivAt_of_eq _ hg rfl).unique
      (hasDerivAt_const q.2.2 (H p δ w q))
  have he (l : Cover →L[ℝ] ℝ) :
      l a = a.1 * l (1,0,0) + a.2.1 * l (0,1,0) + a.2.2 * l (0,0,1) := by
    have ha : a.1 • ((1,0,0) : Cover) + a.2.1 • ((0,1,0) : Cover) +
        a.2.2 • ((0,0,1) : Cover) = a := by ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul] using (congrArg l ha).symm
  rw [he,hz]
  simp only [vector]
  ring

theorem contact_infinitesimal (p : Choice) (hd : 0 < δ) (w : ℝ) (q a : Cover) :
    form q (fderiv ℝ (vector p δ w) q a) + (vector p δ w q).1 * a.2.1 / 2 = 0 := by
  let x := fun s : ℝ => q + s • a
  have hx : HasDerivAt x a 0 := by
    simpa [x] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add q
  have he : q = x 0 := by simp [x]
  have hv := (smooth_vector p hd w 1).differentiable le_rfl q
  have h₁ := form_deriv hx (hv.hasFDerivAt.comp_hasDerivAt_of_eq _ hx he)
  have hH := (smooth_H p hd w).differentiable (by simp) q
  have h₂ := hH.hasFDerivAt.comp_hasDerivAt_of_eq _ hx he
  simp only [Function.comp_apply,form_vector,← he] at h₁
  have h₃ := h₁.unique h₂
  rw [dH_flow p hd w] at h₃
  linarith

theorem Flow.smooth_contact (F : Flow (vector p δ w)) (hd : 0 < δ) :
    ContDiff ℝ ∞ (fun z : ℝ × Cover => F.G z.1 z.2) := F.smooth (smooth_vector p hd w)

theorem Flow.strict_contact (F : Flow (vector p δ w)) (hd : 0 < δ) (t : ℝ) (x a : Cover) :
    form (F.G t x) (fderiv ℝ (F.G t) x a) = form x a := by
  let u := fun s => form (F.G s x) (fderiv ℝ (F.G s) x a)
  have hu (s : ℝ) : HasDerivAt u 0 s := by
    have h := form_deriv (F.ode x s) (F.variation (smooth_vector p hd w) x a s)
    exact h.congr_deriv (contact_infinitesimal p hd w _ _)
  have h0 : u 0 = form x a := by
    unfold u
    rw [F.start,show F.G 0 = id from funext F.start,fderiv_id]
    rfl
  exact (is_const_of_deriv_eq_zero (fun s => (hu s).differentiableAt)
    (fun s => (hu s).deriv) t 0).trans h0

end Twisted.Resonant
end

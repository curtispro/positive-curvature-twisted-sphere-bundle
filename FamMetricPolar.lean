import GeoConclusion
import StepCore
/-! The horizontal length in an arbitrary affine chart, computed from the
complex determinant of the unit spinor and its differential. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

private theorem primary_rel (c : Chart) {p : E} (hw : w p ≠ 0) :
    primary (!c.1) (labelValue c p) = z p * primary c.1 (labelValue c p) := by
  have ha : z (affine c p) = z p := by
    rcases c with ⟨b,_|_⟩ <;> simp [affine, changeFiber, pack_z]
  obtain ⟨h1,h2⟩ := scaled_primary c hw
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne')
  rw [h2,mul_left_comm (Hopf.radius c p : ℂ),h1,ha]

private theorem primary_deriv (b : Bool) {s : ℝ → E} {v : E} (h : HasDerivAt s v 0) :
    HasDerivAt (fun t => primary b (s t)) (primary b v) 0 := by
  have hv := hasDerivAt_pi.mp h
  cases b
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((hv 0).prodMk (hv 1))
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((hv 2).prodMk (hv 3).neg)

private theorem primary_diff (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let V := (fderiv ℝ (ambientCoords c) p u).2
    primary (!c.1) V = z u * primary c.1 (labelValue c p) + z p * primary c.1 V := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs : HasDerivAt (fun s => labelValue c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have hz : HasDerivAt (fun t => z (γ t)) (z u) 0 := primary_deriv false hg
  have h := (primary_deriv (!c.1) hs).unique
    ((hz.fun_mul (primary_deriv c.1 hs)).congr_of_eventuallyEq (by
      filter_upwards [hg.continuousAt.eventually
        (w_smooth.continuous.continuousAt.eventually_ne hn)] with t ht
      exact primary_rel c ht))
  rw [h0] at h
  exact h

private theorem primary_aux (b : Bool) (q v : E) :
    Complex.normSq (primary b q * primary (!b) v - primary (!b) q * primary b v) =
      σ₃ q v ^ 2 + σ₂ q v ^ 2 := by
  cases b <;> simp [primary,z,Complex.normSq_apply,σ₃,σ₂] <;> ring

theorem base_length (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let q := labelValue c p
    let V := (fderiv ℝ (ambientCoords c) p u).2
    σ₃ q V ^ 2 + σ₂ q V ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4 := by
  let q := labelValue c p
  let V := (fderiv ℝ (ambientCoords c) p u).2
  have he : primary c.1 q * primary (!c.1) V - primary (!c.1) q * primary c.1 V =
      z u * (primary c.1 q) ^ 2 := by
    unfold q V
    rw [primary_diff c hw,primary_rel c hw]
    ring
  have hsum (b : Bool) : Complex.normSq (primary b q) + Complex.normSq (primary (!b) q) =
      σ₀ q q := by
    cases b <;> simp [primary,z,Complex.normSq_apply,σ₀] <;> ring
  have hnorm : Complex.normSq (primary c.1 q) * End8.Core.D c p ^ 2 = 1 := by
    rw [D_sq,mul_add,mul_one,mul_comm _ (Complex.normSq (z p)),← Complex.normSq_mul,
      ← primary_rel c hw, hsum]
    exact σ₀_unit (label c p hw)
  change σ₃ q V ^ 2 + σ₂ q V ^ 2 = _
  rw [← primary_aux c.1,he,Complex.normSq_mul,map_pow,eq_div_iff (pow_ne_zero _ (D_pos c p).ne')]
  calc
    _ = Complex.normSq (z u) * (Complex.normSq (primary c.1 q) * End8.Core.D c p ^ 2)^2 := by ring
    _ = _ := by rw [hnorm,Complex.normSq_apply,z]; dsimp; ring

end Twisted.RoundAtlas
end

import FamBandFlow
import FamBudget

/-!
# The strict-contact vector field in annulus coordinates

Coordinates are (m, λ, s) with contact form ds + (m/2) dλ.
The longitude origin absorbs the constant westward phase shift.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Resonant
open Schedule BandRealization Filter Topology Set
open scoped ContDiff NNReal

abbrev Cover := ℝ × ℝ × ℝ

def H (p : Choice) (δ w : ℝ) (q : Cover) : ℝ :=
  hamiltonian (p.orient q.1) (cutoff δ |q.1| * Real.cos (w*q.2.1))
    (cutoff δ |q.1| * Real.sin (w*q.2.1)) p.ε q.1 w

def vector (p : Choice) (δ w : ℝ) (q : Cover) : Cover :=
  let du := fderiv ℝ (H p δ w) q
  (-2 * du (0,1,0), 2 * du (1,0,0), H p δ w q - q.1 * du (1,0,0))

variable {δ w : ℝ} {p : Choice}

theorem H_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| ≤ δ/2 ∨ 1-δ/2 ≤ |q.1|) : H p δ w q = 0 := by
  have he := h.elim (cutoff_left hd) (cutoff_right hd)
  simp [H, he, hamiltonian, phasePrimitive_zero]

theorem H_eventually_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| < δ/2 ∨ 1-δ/2 < |q.1|) :
    H p δ w =ᶠ[𝓝 q] fun _ => 0 := by
  have hh : ContinuousAt (fun x : Cover => |x.1|) q := continuous_fst.abs.continuousAt
  rcases h with h|h
  · filter_upwards [hh.eventually_lt continuousAt_const h] with y hy
    exact H_zero p hd w (Or.inl hy.le)
  · filter_upwards [continuousAt_const.eventually_lt hh h] with y hy
    exact H_zero p hd w (Or.inr hy.le)

theorem vector_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| < δ/2 ∨ 1-δ/2 < |q.1|) : vector p δ w q = 0 := by
  have he := H_eventually_zero p hd w h
  simp [vector,he.eq_of_nhds,he.fderiv_eq]

theorem smooth_H (p : Choice) (hd : 0 < δ) (w : ℝ) :
    ContDiff ℝ ∞ (H p δ w) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hw : w = 0
  · subst w
    have hz : H p δ 0 = fun _ => 0 := by ext; simp [H,hamiltonian]
    rw [hz]; exact contDiffAt_const
  by_cases hm : q.1 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (H_eventually_zero p hd w
      (Or.inl (by rw [hm,abs_zero]; positivity)))
  have hor : ∀ᶠ x : Cover in 𝓝 q, p.orient x.1 = p.orient q.1 := by
    rcases lt_or_gt_of_ne hm with h|h
    · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const h] with y hy
      simp [Choice.orient,show y.1 < 0 from hy,h]
    · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h] with y hy
      simp [Choice.orient,(show 0 < y.1 from hy).not_gt,h.not_gt]
  let f : Cover → ℝ := fun x =>
    hamiltonian (p.orient q.1) (cutoff δ |x.1| * Real.cos (w*x.2.1))
      (cutoff δ |x.1| * Real.sin (w*x.2.1)) p.ε x.1 w
  have he : H p δ w =ᶠ[𝓝 q] f := by
    filter_upwards [hor] with x hx
    unfold H f; rw [hx]
  have hc : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1|) q :=
    (cutoff_smooth δ).contDiffAt.comp q (contDiffAt_fst.abs hm)
  have hx : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1| * Real.cos (w*x.2.1)) q :=
    hc.mul (by fun_prop)
  have hy : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1| * Real.sin (w*x.2.1)) q :=
    hc.mul (by fun_prop)
  have hp : ContDiffAt ℝ ∞ (fun x : Cover => -Real.pi / (4*x.1*w)) q :=
    contDiffAt_const.div (by fun_prop) (by simp [hm,hw])
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  unfold f hamiltonian
  apply hp.mul
  unfold phasePrimitive Band.dp Band.p Band.dq
  fun_prop

theorem smooth_vector (p : Choice) (hd : 0 < δ) (w : ℝ) (n : ℕ) :
    ContDiff ℝ n (vector p δ w) := by
  have hc := smooth_H p hd w
  have h : ContDiff ℝ n (fderiv ℝ (H p δ w)) := (contDiff_infty.mp hc (n+1)).fderiv_right (by exact_mod_cast le_rfl)
  have hc' : ContDiff ℝ n (H p δ w) := contDiff_infty.mp hc n
  unfold vector
  fun_prop


theorem longitude_deriv (p : Choice) (hd : 0 < δ) (hw : 0 < w) (q : Cover)
    (hm : q.1 ≠ 0) :
    fderiv ℝ (H p δ w) q (0,1,0) =
    -Real.pi * longitude (p.angular δ q.1 (w*q.2.1)) / (4*q.1) := by
  let X := fun t => cutoff δ |q.1| * Real.cos (w*t)
  let Y := fun t => cutoff δ |q.1| * Real.sin (w*t)
  have h₀ := (hasDerivAt_id' q.2.1).const_mul w
  have hx : HasDerivAt X (-w * Y q.2.1) q.2.1 :=
    (h₀.cos.const_mul _).congr_deriv (by unfold Y; ring)
  have hy : HasDerivAt Y (w * X q.2.1) q.2.1 :=
    (h₀.sin.const_mul _).congr_deriv (by unfold X; ring)
  have hg : HasDerivAt (fun t => (q.1,t,q.2.2)) (0,1,0) q.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hH := (smooth_H p hd w).differentiable (by simp) q
  exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq q.2.1 hg rfl).unique
    (hamiltonian_deriv (p.orient q.1) p.ε hw.ne' hm hx hy)

theorem vector_level (p : Choice) (hd : 0 < δ) (hw : 0 < w) (q : Cover) :
    2 * q.1 * (vector p δ w q).1 =
    Real.pi * longitude (p.angular δ q.1 (w*q.2.1)) := by
  by_cases hm : q.1 = 0
  · have hz := cutoff_left (m := 0) hd (by linarith)
    simp [hm,longitude,Choice.angular,hz,Band.transfer,Band.p,Band.dp,Band.dq]
  simp only [vector,longitude_deriv p hd hw q hm]
  field_simp
  ring

theorem Flow.level (F : Flow (vector p δ w)) (hd : 0 < δ) (hw : 0 < w)
    (q : Cover) (t : ℝ) :
    HasDerivAt (fun u => (F.G u q).1^2)
      (Real.pi * longitude (p.angular δ (F.G t q).1 (w*(F.G t q).2.1))) t := by
  have he : HasDerivAt (fun u => (F.G u q).1) (vector p δ w (F.G t q)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (F.ode q t)
  apply (he.pow 2).congr_deriv
  simpa using vector_level p hd hw (F.G t q)


theorem H_translate (p : Choice) (δ w : ℝ) (d : Cover) (hm : d.1 = 0)
    (hc : Real.cos (w*d.2.1) = 1) (hs : Real.sin (w*d.2.1) = 0) (q : Cover) :
    H p δ w (q+d) = H p δ w q := by
  simp [H,mul_add,hm,Real.cos_add,Real.sin_add,hc,hs]

private theorem df_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cover → E} (d : Cover) (h : ∀ q, f (q+d) = f q) (q : Cover) :
    fderiv ℝ f (q+d) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right,show (fun q => f (q+d)) = f from funext h]

theorem vector_translate (p : Choice) (δ w : ℝ) (d : Cover) (hm : d.1 = 0)
    (hc : Real.cos (w*d.2.1) = 1) (hs : Real.sin (w*d.2.1) = 0) (q : Cover) :
    vector p δ w (q+d) = vector p δ w q := by
  have h := H_translate p δ w d hm hc hs
  simp only [vector,df_translate d h,h,Prod.fst_add,hm,add_zero]

private theorem bound_periodic {E : Type*} [NormedAddCommGroup E]
    (hw : 0 < w) {f : Cover → E} (hc : Continuous f)
    (hs : ∀ x : Cover, 1 < |x.1| → f x = 0)
    (ht : ∀ d : Cover, d.1 = 0 → Real.cos (w*d.2.1) = 1 →
      Real.sin (w*d.2.1) = 0 → ∀ q, f (q+d) = f q) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C := by
  let T := 2*Real.pi/w
  have hT : 0 < T := by unfold T; positivity
  have hcpt : IsCompact (Icc (-1:ℝ) 1 ×ˢ (Icc (0:ℝ) T ×ˢ ({0}:Set ℝ))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨C,hC⟩ := hcpt.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨|C|,abs_nonneg _⟩,?_⟩
  intro q
  by_cases h : 1 < |q.1|
  · rw [hs q h,norm_zero]; exact abs_nonneg _
  have ha : w*T = 2*Real.pi := by unfold T; field_simp
  have hp : Function.Periodic (fun t => f (q.1,t,0)) T := by
    intro t
    simpa using ht (0,T,0) rfl (by simp [ha]) (by simp [ha]) (q.1,t,0)
  have hz : f q = f (q.1,q.2.1,0) := by
    simpa using ht (0,0,q.2.2) rfl (by simp) (by simp) (q.1,q.2.1,0)
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico hT q.2.1 0
  rw [zero_add] at hy
  rw [hz,he]
  exact (hC (q.1,y,0) ⟨abs_le.mp (le_of_not_gt h),⟨hy.1,hy.2.le⟩,rfl⟩).trans (le_abs_self _)

theorem contact_flow (p : Choice) (hd : 0 < δ) (hw : 0 < w) :
    Nonempty (Flow (vector p δ w)) := by
  have hc := smooth_vector p hd w 1
  have ht := vector_translate p δ w
  have hv (x : Cover) (h : 1 < |x.1|) : vector p δ w x = 0 :=
    vector_zero p hd w (Or.inr (by linarith))
  have hdv (x : Cover) (h : 1 < |x.1|) : fderiv ℝ (vector p δ w) x = 0 := by
    have he : vector p δ w =ᶠ[𝓝 x] fun _ => 0 := by
      have hh : ContinuousAt (fun x : Cover => |x.1|) x := continuous_fst.abs.continuousAt
      filter_upwards [continuousAt_const.eventually_lt hh h] with y hy
      exact hv y hy
    rw [he.fderiv_eq]; simp
  obtain ⟨B,hB⟩ := bound_periodic hw hc.continuous hv ht
  obtain ⟨K,hK⟩ := bound_periodic hw (hc.continuous_fderiv le_rfl) hdv
    (fun d hm hcos hsin => df_translate d (ht d hm hcos hsin))
  exact Flow.exists_flow (lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable le_rfl)
    (C := K) hK) hB

end Twisted.Resonant
end

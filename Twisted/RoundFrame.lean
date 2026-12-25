import Twisted.RoundCharts
import Twisted.OrbitMetric

/-!
# Differential of the inverse cylinder and the round coframes

The two displayed coframes are the reference case of Section 3 with
zero angle changes and right translation through π/4. All coordinate
and derivative statements here are on the regular cylinder.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff

theorem ambient_recover {c : Chart} {p : X} {q : Label} {t : ℝ} (ht : regular t)
    (h : SamePoint (chart q) (point (ρ t) q) c p) :
    ambientCoords c p = (t,q.val) := by
  obtain ⟨he,hq⟩ := recover ht (nonzero_of_samePoint ht h) h
  exact Prod.ext he (congrArg Subtype.val hq)

theorem ambient_change {c d : Chart} {p : X} (hw : w p ≠ 0) (h : overlap c d p)
    (v : X) :
    fderiv ℝ (ambientCoords d) (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
      fderiv ℝ (ambientCoords c) p v := by
  have he : ambientCoords d ∘ chartChange c d =ᶠ[𝓝 p] ambientCoords c := by
    filter_upwards [(overlap_isOpen c d).eventually_mem h] with y hy
    have hh : overlap c d y := hy
    exact Prod.ext (time_eq hh.samePoint).symm (labelValue_eq hh.samePoint).symm
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hf : ContDiffAt ℝ ∞ (ambientCoords d) (chartChange c d p) :=
    coord_smooth d ((regular_iff h.samePoint).mp hw)
  rw [fderiv_comp p (hf.differentiableAt (by simp)) (chartChange_differentiable h)] at hd
  exact congrArg (fun L : X →L[ℝ] ℝ × X => L v) hd

theorem ambient_T {t : ℝ} (ht : regular t) (q : Label) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) (cylinder.T t q) = (1,0) := by
  have hf : ContDiffAt ℝ ∞ (ambientCoords (chart q)) (point (ρ t) q) :=
    coord_smooth _ (point_nonzero (ρ_pos ht) q)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (T_deriv ht q)
  have he : (fun s => (s,q.val)) =ᶠ[𝓝 t]
      ambientCoords (chart q) ∘ (fun s => cylinder.point s q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (ambient_recover (q := q) (t := s) hs (SamePoint.refl _ _)).symm
  exact (hd.congr_of_eventuallyEq he).unique
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))

theorem ambient_X {t : ℝ} (ht : regular t) (q : Label) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) (cylinder.X t q) =
      (0,generator q.val) := by
  have hf : ContDiffAt ℝ ∞ (ambientCoords (chart q)) (patch (chart q).1 t (spin 0 q)) := by
    rw [spin_zero,patch_eq]
    exact coord_smooth _ (point_nonzero (ρ_pos ht) q)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (X_deriv t q)
  have he : (fun s => (t,(spin s q).val)) =ᶠ[𝓝 0]
      ambientCoords (chart q) ∘ (fun s => patch (chart q).1 t (spin s q)) := by
    filter_upwards [source_spin_ne (source_ne q)] with s hs
    have hc : chart q = ((chart q).1,false) := Prod.ext rfl (chart_fiber q)
    have h := patch_rep hs t
    rw [← hc] at h
    exact (ambient_recover ht h).symm
  have hx := (hasDerivAt_const 0 t).prodMk (spin_hasDerivAt q 0)
  simpa only [spin_zero,patch_eq] using (hd.congr_of_eventuallyEq he).unique hx

theorem ambient_frame {c : Chart} {p : X} {l : OrbitPoint}
    (he : coordinates.read c p = some l) :
    fderiv ℝ (ambientCoords c) p l.T = (1,0) ∧
    fderiv ℝ (ambientCoords c) p l.X = (0,generator l.q.val) := by
  have hw : w p ≠ 0 := fun h => by rw [coordinates_none.mpr h] at he; contradiction
  rw [coordinates_known c hw, Option.some.injEq] at he
  subst l
  let q := label c p hw
  let t := time c p
  have ht : regular t := time_regular c hw
  have hp : SamePoint (chart q) (point (ρ t) q) c p := cover c hw
  obtain ⟨ho,hp'⟩ := samePoint_iff_change.mp hp
  have hh := ambient_change (point_nonzero (ρ_pos ht) q) ho
  rw [hp'] at hh
  exact ⟨(hh _).trans (ambient_T ht q), (hh _).trans (ambient_X ht q)⟩

def σ₀ (q v : X) : ℝ := q 0*v 0 + q 1*v 1 + q 2*v 2 + q 3*v 3
def σ₁ (q v : X) : ℝ := -q 1*v 0 + q 0*v 1 + q 3*v 2 - q 2*v 3
def σ₂ (q v : X) : ℝ := -q 2*v 0 - q 3*v 1 + q 0*v 2 + q 1*v 3
def σ₃ (q v : X) : ℝ := -q 3*v 0 + q 2*v 1 - q 1*v 2 + q 0*v 3

theorem σ₀_unit (q : Label) : σ₀ q.val q.val = 1 := by
  have hu := q.property
  simp [Fin.sum_univ_succ] at hu
  change q.val 0 ^ 2 + (q.val 1 ^ 2 + (q.val 2 ^ 2 + q.val 3 ^ 2)) = 1 at hu
  unfold σ₀
  convert hu using 1
  ring

theorem σ₁_rotate (q v : X) :
    σ₁ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = σ₂ q v := by
  simp only [σ₁, σ₂, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₂]; ring)) (σ₂ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem σ₂_rotate (q v : X) :
    σ₂ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = -σ₁ q v := by
  simp only [σ₁, σ₂, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₁]; ring)) -(σ₁ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem σ₃_rotate (q v : X) :
    σ₃ (rotate (Real.pi/4) q) (rotate (Real.pi/4) v) = σ₃ q v := by
  simp only [σ₃, rotate, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gen0, gen1, gen2, gen3]
  linear_combination (norm := (simp only [σ₃]; ring)) (σ₃ q v / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- Both endpoint coframes in the common round spin label. -/
def coframe (q : X) (v : ℝ × X) : Background.Components :=
  ⟨v.1, σ₃ q v.2, σ₂ q v.2, -σ₁ q v.2, -σ₁ q v.2, -σ₂ q v.2⟩

theorem right_coframe (q : Label) (v : ℝ × X) :
    let q' := (spin (Real.pi/4) q).val
    let v' := rotate (Real.pi/4) v.2
    (coframe q.val v).α = σ₃ q' v' ∧ (coframe q.val v).βR = σ₂ q' v' ∧
      (coframe q.val v).γR = -σ₁ q' v' := by
  exact ⟨(σ₃_rotate _ _).symm,(σ₂_rotate _ _).symm,congrArg Neg.neg (σ₁_rotate _ _).symm⟩

theorem coframe_flat (q : Label) (u v : ℝ) :
    coframe q.val (u, v • generator q.val) = ⟨u,v,0,0,0,0⟩ := by
  have he : σ₃ q.val (v • generator q.val) = v := by
    calc
      _ = v * σ₀ q.val q.val := by simp [σ₀,σ₃]; ring
      _ = v := by rw [σ₀_unit,mul_one]
  have hi : σ₁ q.val (v • generator q.val) = 0 := by simp [σ₁]; ring
  have hj : σ₂ q.val (v • generator q.val) = 0 := by simp [σ₂]; ring
  simp only [coframe,he,hi,hj,neg_zero]

def component (t : ℝ) (q : Label) (v : X) : Background.Components :=
  coframe q.val (fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) v)

theorem flatPair (t : ℝ) (q : Label) (u v : ℝ) (ht : regular t) :
    component t q (u • cylinder.T t q + v • cylinder.X t q) = ⟨u,v,0,0,0,0⟩ := by
  rw [component, map_add, map_smul, map_smul, ambient_T ht, ambient_X ht]
  simpa using coframe_flat q u v

theorem σ₀_tangent {f : ℝ → X} {v : X} (hf : HasDerivAt f v 0)
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), σ₀ (f s) (f s) = 1) : σ₀ (f 0) v = 0 := by
  have h := hasDerivAt_pi.mp hf
  have h₀ := (h 0).fun_mul (h 0)
  have h₁ := (h 1).fun_mul (h 1)
  have h₂ := (h 2).fun_mul (h 2)
  have h₃ := (h 3).fun_mul (h 3)
  have hd := ((h₀.fun_add h₁).fun_add h₂).fun_add h₃
  have he := (hd.congr_of_eventuallyEq (f₁ := fun _ => 1) (EventuallyEq.symm hu)).unique
    (hasDerivAt_const 0 1)
  unfold σ₀
  linarith only [he]

theorem ambient_tangent {c : Chart} {p : X} (hw : w p ≠ 0) (v : X) :
    σ₀ (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = 0 := by
  let γ : ℝ → X := fun s => p + s • v
  have hg : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc : ContDiffAt ℝ ∞ (ambientCoords c) (γ 0) := coord_smooth _ hn
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 hd
  have ht : σ₀ (labelValue c (γ 0)) (fderiv ℝ (ambientCoords c) (γ 0) v).2 = 0 := by
    apply σ₀_tangent (f := fun s => labelValue c (γ s)) hs
    filter_upwards [hg.continuousAt.eventually
      (w_smooth.continuous.continuousAt.eventually_ne hn)] with s h
    exact σ₀_unit (label c (γ s) h)
  rw [h0] at ht
  exact ht

theorem σ_norm (q v : X) :
    σ₀ q v ^ 2 + σ₁ q v ^ 2 + σ₂ q v ^ 2 + σ₃ q v ^ 2 = σ₀ q q * σ₀ v v := by
  unfold σ₀ σ₁ σ₂ σ₃
  ring

theorem σ_separate (q : Label) (v : X) (h0 : σ₀ q.val v = 0)
    (h1 : σ₁ q.val v = 0) (h2 : σ₂ q.val v = 0) (h3 : σ₃ q.val v = 0) : v = 0 := by
  have h := σ_norm q.val v
  rw [h0,h1,h2,h3,σ₀_unit] at h
  simp only [σ₀, ← sq] at h
  funext i
  change v i = 0
  fin_cases i <;> (first | change v 0 = 0 | change v 1 = 0 | change v 2 = 0 | change v 3 = 0) <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
    sq_nonneg (v 2), sq_nonneg (v 3)]

theorem coframe_separated (q : Label) (w : ℝ × X) (hv : w ≠ 0)
    (hn : σ₀ q.val w.2 = 0) : (coframe q.val w).separated := by
  have h : w.1 ≠ 0 ∨ σ₃ q.val w.2 ≠ 0 ∨ σ₁ q.val w.2 ≠ 0 ∨ σ₂ q.val w.2 ≠ 0 := by
    by_contra! he
    exact hv (Prod.ext he.1 (σ_separate q w.2 hn he.2.2.1 he.2.2.2 he.2.1))
  simp only [Background.Components.separated,coframe,neg_ne_zero]
  tauto

theorem component_separated (t : ℝ) (q : Label) (v : X) (ht : regular t)
    (hv : v ≠ 0) : (component t q v).separated := by
  have hw := point_nonzero (ρ_pos ht) q
  have hi := ambientCoords_fderiv_injective (chart q) hw
  have hq : labelValue (chart q) (point (ρ t) q) = q.val :=
    congrArg Prod.snd (ambient_recover (q := q) ht (SamePoint.refl _ _))
  apply coframe_separated q
  · exact fun he => hv (hi (he.trans (map_zero _).symm))
  · rw [← hq]
    exact ambient_tangent hw v

theorem component_flat_metric (χ mix : ℝ → ℝ) (t : ℝ) (q : Label) (u v : ℝ)
    (ht : regular t) :
    Background.squared χ mix t
      (component t q (u • cylinder.T t q + v • cylinder.X t q)) = u^2 + v^2 := by
  rw [flatPair _ _ _ _ ht, Background.flat_restriction]

theorem cylinder_presentation : Background.HopfPresentation cylinder :=
  fun _ _ _ => SamePoint.refl _ _

theorem rotate_deriv {f : ℝ → X} {v : X} {s : ℝ} (hf : HasDerivAt f v s) (θ : ℝ) :
    HasDerivAt (fun r => rotate θ (f r)) (rotate θ v) s := by
  have hg : HasDerivAt (fun r => generator (f r)) (generator v) s := by
    have h := hasDerivAt_pi.mp hf
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (h 3).neg
    · exact h 2
    · exact (h 1).neg
    · exact h 0
  exact (hf.const_smul (Real.cos θ)).fun_add (hg.const_smul (Real.sin θ))

theorem right_deriv {f : ℝ → Label} {v : X} {s : ℝ}
    (hf : HasDerivAt (fun r => (f r).val) v s) :
    HasDerivAt (fun r => (spin (Real.pi / 4) (f r)).val) (rotate (Real.pi / 4) v) s :=
  rotate_deriv hf _

/-- Components in an arbitrary chart, with label and velocity both
obtained from the inverse Hopf coordinates. -/
def chartComponent (c : Chart) (p v : X) : Background.Components :=
  coframe (labelValue c p) (fderiv ℝ (ambientCoords c) p v)

theorem chartComponent_change {c d : Chart} {p : X} (hw : w p ≠ 0) (h : overlap c d p)
    (v : X) :
    chartComponent d (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
    chartComponent c p v := by
  rw [chartComponent, ambient_change hw h, ← labelValue_eq h.samePoint, chartComponent]

theorem chartComponent_selected {t : ℝ} (ht : regular t) (q : Label) (v : X) :
    chartComponent (chart q) (point (ρ t) q) v = component t q v := by
  have hq : labelValue (chart q) (point (ρ t) q) = q.val :=
    congrArg Prod.snd (ambient_recover (q := q) ht (SamePoint.refl _ _))
  rw [chartComponent,hq,component]

theorem chartComponent_separated {c : Chart} {p : X} (hw : w p ≠ 0)
    {v : X} (hv : v ≠ 0) : (chartComponent c p v).separated := by
  have hi := ambientCoords_fderiv_injective c hw
  exact coframe_separated (label c p hw) _
    (fun h => hv (hi (h.trans (map_zero _).symm))) (ambient_tangent hw v)

theorem chartComponent_flat {c : Chart} {p : X} {l : OrbitPoint}
    (he : coordinates.read c p = some l) (u v : ℝ) :
    chartComponent c p (u • l.T + v • l.X) = ⟨u,v,0,0,0,0⟩ := by
  have hw : w p ≠ 0 := fun h => by rw [coordinates_none.mpr h] at he; contradiction
  have hq : labelValue c p = l.q.val := by
    rw [coordinates_known c hw,Option.some.injEq] at he
    subst l
    rfl
  obtain ⟨hT,hX⟩ := ambient_frame he
  rw [chartComponent,hq,map_add,map_smul,map_smul,hT,hX]
  simpa using coframe_flat l.q u v

end Twisted.Hopf
end

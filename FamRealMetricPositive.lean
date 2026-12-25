import FamRealMetricPaths
import FamMetricBackground

/-! Positive definiteness of the two deformed orbit forms and of
    the interpolation, proved directly on chart vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem push_forms (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    let q := Q G j (s 0)
    let w := dQ G j (s 0) v
    let y := (A (time₀ j) (s 0)).val
    let u := pushV G j (s 0) v
    warp a p y (Core.tangent y u) =
      Pole.rotate (-(2*shift G j (s 0))) ![alpha a p q.val w,beta a p q.val w] ∧
    vert a p (l G j) q.val w = -σ₁ y u + addSpin a p y (Core.tangent y u) := by
  dsimp only
  rw [turn_at he]
  exact shifted_form a p (l G j) (Q G j (s 0)) (dQ G j (s 0) v)
    (path_tangent (s:=fun t => Q G j (s t)) (dQ_path G j hs))

theorem forms_sep (hi : SmoothInverse A) (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0)
    (hK : alpha a p (Q G j (s 0)).val (dQ G j (s 0) v) = 0)
    (hJ : beta a p (Q G j (s 0)).val (dQ G j (s 0) v) = 0)
    (hI : vert a p (l G j) (Q G j (s 0)).val (dQ G j (s 0) v) = 0) : v = 0 := by
  obtain ⟨h₁,h₂⟩ := push_forms he j hs
  rw [hK,hJ] at h₁
  let q := A (time₀ j) (s 0)
  let u := pushV G j (s 0) v
  have hh : Core.tangent q.val u = 0 :=
    warped_inj a p q _ (h₁.trans (by funext i; fin_cases i <;> simp [Pole.rotate]))
  have h2 : σ₂ q.val u = 0 := congrFun hh 1
  have h3 : σ₃ q.val u = 0 := congrFun hh 0
  have h1 : σ₁ q.val u = 0 := by
    rw [hI,show Core.tangent (A (time₀ j) (s 0)).val _ = 0 from hh] at h₂
    simpa [addSpin,area,eq_comm,q,u] using h₂
  have h0 : σ₀ q.val u = 0 :=
    σ₀_tangent (push_path he j hs) (Eventually.of_forall fun _ => σ₀_unit _)
  have hn := σ_norm q.val u
  rw [h0,h1,h2,h3,σ₀_unit] at hn
  apply push_inj hi he j hs
  change u = 0
  unfold σ₀ at hn
  funext i
  fin_cases i <;> simp <;> nlinarith only [hn,sq_nonneg (u 0),sq_nonneg (u 1),
    sq_nonneg (u 2),sq_nonneg (u 3)]

theorem coeff_pos (ε b : ℝ) {t : ℝ} (ht : regular t) :
    0 < coeff ε b t := by
  rw [coeff,FamCollar.χ,Profile.extend_pos _ _ _ ht.1,RoundAtlas.right_squared ε b ht]
  change 0 < Real.sqrt (RadialBlock.collar _ _) ^ 2
  exact sq_pos_of_pos (Real.sqrt_pos.mpr (FamCollar.positive_square ε b ht))

def energy (a p ε b t : ℝ) (l : X → ℝ) (q : Label) (v : Params) :=
  v.1^2 + alpha a p q.val v.2^2 + coeff ε b t * beta a p q.val v.2^2 +
    fSquared t * vert a p l q.val v.2^2

theorem energy_pos (hi : SmoothInverse A) (he : Ends A G) (ε b : ℝ)
    (j : Bool) {s : ℝ → Label} {v : Params}
    (hs : HasDerivAt (fun t => (s t).val) v.2 0)
    {t : ℝ} (ht : regular t) (hv : v ≠ 0) :
    0 < energy a p ε b t (l G j) (Q G j (s 0)) (v.1,dQ G j (s 0) v.2) := by
  have hf : 0 < fSquared t := by rw [RoundAtlas.fSquared_eq ht]; exact Gauge9.f₁sq_pos ht
  have hc := coeff_pos ε b ht
  let w := dQ G j (s 0) v.2
  let q := Q G j (s 0)
  by_contra! h
  apply hv
  dsimp only [energy] at h
  have hk := sq_nonneg (alpha a p q.val w)
  have hx := sq_nonneg v.1
  have hj := mul_nonneg hc.le (sq_nonneg (beta a p q.val w))
  have hu := mul_nonneg hf.le (sq_nonneg (vert a p (l G j) q.val w))
  have heq : v.1 = 0 := by nlinarith only [h,hk,hx,hj,hu]
  refine Prod.ext heq (forms_sep hi he j hs ?_ ?_ ?_)
  · nlinarith only [h,hk,hx,hj,hu]
  · by_contra hh
    have hpos := mul_pos hc (sq_pos_of_ne_zero hh)
    linarith only [h,hk,hx,hpos,hu]
  · by_contra hh
    have hpos := mul_pos hf (sq_pos_of_ne_zero hh)
    linarith only [h,hk,hx,hj,hpos]

theorem split (hg : Strict G) (ε b t : ℝ)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    forms G ε b (t,(s 0).val) v v =
    (1-ramp t) * energy a p ε b t G.l (s 0) v +
      ramp t * energy a p ε b (Real.pi-t) G.r (G.Q (s 0)) (v.1,fderiv ℝ G.R (s 0).val v.2) := by
  simp only [forms_apply,energy,G.restrict,hg s _ hs]
  ring

theorem forms_pos (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G) (ε b : ℝ)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0)
    {t : ℝ} (ht : regular t) (hv : v ≠ 0) :
    0 < forms G ε b (t,(s 0).val) v v := by
  rw [split hg ε b t hs]
  have hl := energy_pos hi he ε b false hs ht hv
  have hr := energy_pos hi he ε b true hs (Gauge9.reflected_regular ht) hv
  have h0 : 0 ≤ ramp t := Real.smoothTransition.nonneg _
  have h1 : ramp t ≤ 1 := Real.smoothTransition.le_one _
  rcases h0.eq_or_lt with h|h
  · rw [← h,sub_zero,zero_mul,add_zero,one_mul]
    exact hl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hl.le) (mul_pos h hr)

theorem definite (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
    (he : Ends A G) (hg : Strict G) (ε b : ℝ)
    (c : Chart) (x v : X) (hv : v ≠ 0) :
    0 < eval (metric G A ε b) c x v v := by
  by_cases hw : Atlas.w x = 0
  · rw [eval_core G A ε b c hw]
    exact add_pos_of_pos_of_nonneg (RoundAtlas.definite c x v hv) (stretch_nonneg _ _ _ _ _)
  rw [eval_regular G A ε b c hw,inverseMap_eq A c hw]
  obtain ⟨s,hs,hv',_⟩ := read_path hi c hw v
  rw [← hs]
  apply forms_pos hi he hg ε b (s:=s) hv' (time_regular c hw)
  intro hh
  apply hv
  apply (Glide.angular ha p hf hi).inverseMap_fderiv_injective hf hi c hw
  rw [hh,map_zero]

end Twisted.Metric10
end


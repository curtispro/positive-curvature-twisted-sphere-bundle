import GeoLie
import StepInterior

/-! Pointwise regularity and the removal of the two spin derivative terms in
the gauge expression. The radial derivatives remain inside the average. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Geo
open First9 Gauge9 Kernel9 PolarCalculation MeasureTheory Filter Topology
open scoped ContDiff

variable {f g : FieldOnCylinder} {δ t : ℝ} {q : Label}

theorem va_regular : RegularField va := a_regular fm_smooth fp_smooth
theorem vb_regular : RegularField vb := b_regular fm_smooth fp_smooth
theorem vc_regular : RegularField vc := c_regular (Y₂ := y₂) fm_smooth fp_smooth y₁_smooth
theorem vd_regular : RegularField vd := d_regular (Y₁ := y₁) fm_smooth fp_smooth y₂_smooth
theorem kk_regular : RegularField kk := (coeffs_regular 0).kk
theorem tt_regular : RegularField tt := (coeffs_regular 0).tt

theorem V_regular (hf : RegularField f) : RegularField (V f) :=
  (((va_regular.mul hf.radial_deriv).add (vb_regular.mul hf.alongK)).add
    (vc_regular.mul hf.alongI)).add (vd_regular.mul hf.alongJ)

theorem lieKK_regular (δ : ℝ) : RegularField (lieKK δ) := by
  have h2 := RegularField.const 2
  have hc := vc_regular.alongK.sub (h2.mul vd_regular)
  have hd := vd_regular.alongK.add (h2.mul vc_regular)
  have hi := (ki_regular δ).add ((ki_regular δ).sub li_regular)
  have hj := (kj_regular δ).add ((kj_regular δ).sub lj_regular)
  exact ((((V_regular kk_regular).add ((h2.mul hc).mul hi)).add ((h2.mul hd).mul hj)).add
    ((h2.mul vb_regular.alongK).mul kk_regular))

theorem lieTT_regular : RegularField lieTT :=
  (V_regular tt_regular).add ((RegularField.const 2).mul
    (((va_regular.radial_deriv.mul tt_regular).add (vc_regular.radial_deriv.mul ti_regular)).add
      (vd_regular.radial_deriv.mul tj_regular)))

theorem lieTK_regular (δ : ℝ) : RegularField (lieTK δ) := by
  have h2 := RegularField.const 2
  have hc := vc_regular.alongK.sub (h2.mul vd_regular)
  have hd := vd_regular.alongK.add (h2.mul vc_regular)
  have hi := (ki_regular δ).add ((ki_regular δ).sub li_regular)
  have hj := (kj_regular δ).add ((kj_regular δ).sub lj_regular)
  exact (((((vb_regular.radial_deriv.mul kk_regular).add (vc_regular.radial_deriv.mul hi)).add
    (vd_regular.radial_deriv.mul hj)).add (va_regular.alongK.mul tt_regular)).add
      (hc.mul ti_regular)).add (hd.mul tj_regular)

theorem along_orbit (F : Label → ℝ) (q : Label) (s : ℝ) :
    K F (Hopf.spin s q) = deriv (fun u => F (Hopf.spin u q)) s := by
  unfold K along
  simp only [← Hopf.spin_add]
  rw [deriv_comp_add_const (fun y => F (Hopf.spin y q)) s (0:ℝ),zero_add]

theorem spin_smooth (hf : RegularField f) (ht : regular t) (q : Label) :
    ContDiff ℝ ∞ (fun s => f t (Hopf.spin s q)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (SmoothSpin.field hf q (s,t) ht).comp s
    (f := fun r : ℝ => (r,t)) (contDiffAt_id.prodMk contDiffAt_const)

theorem spin_integrable (hf : RegularField f) (ht : regular t) (q : Label) :
    IntervalIntegrable (fun s => f t (Hopf.spin s q)) volume 0 (2*Real.pi) :=
  (spin_smooth hf ht q).continuous.intervalIntegrable _ _

theorem spin_integral_X (hf : RegularField f) (ht : regular t) (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, X f t (Hopf.spin s q)) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => f t (Hopf.spin s q)) (f' := fun s => X f t (Hopf.spin s q))
    (fun s _ => by simp only [X,along_orbit]; exact
      ((spin_smooth hf ht q).differentiable (by simp) s).hasDerivAt)
    (spin_integrable hf.alongK ht q)
  have hp : Hopf.spin (2*Real.pi) q = Hopf.spin 0 q := by
    simpa only [zero_add] using Hopf.spin_period q 0
  exact h.trans (by simp only [hp,sub_self])

theorem regular_div (hf : RegularField f) (hg : RegularField g)
    (hne : ∀ t q, regular t → g t q ≠ 0) (hne_all : ∀ t, regular t → ∀ q p, g t q = g t p) :
    RegularField (fun t q => f t q / g t q) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  let p : Label := ⟨![1,0,0,0],by norm_num [Fin.sum_univ_succ]⟩
  refine ⟨fun z => F z / G (z.1,p.val), fun z hz => (hF z hz).div
    ((hG (z.1,p.val) hz).comp z (f:=fun z : ℝ × Atlas.X => (z.1,p.val))
      (contDiffAt_fst.prodMk contDiffAt_const)) ?_,?_⟩
  · simp only [eg _ _ hz]
    exact hne _ _ hz
  · intro t q ht
    simp only [ef _ _ ht,eg _ _ ht,hne_all _ ht p q]

theorem regular_sq (hf : RegularField f) : RegularField (fun t q => (f t q)^2) := by
  simp only [sq]
  exact hf.mul hf

theorem regular_cost {R c A : ℝ → ℝ} (hR : SmoothTime R) (hc : SmoothTime c)
    (hA : SmoothTime A) (hd : ∀ {t}, regular t → 0 < R t * A t - c t ^ 2)
    (hf : RegularField f) (hg : RegularField g) :
    RegularField (fun t q => cost (R t) (c t) (A t) (f t q) (g t q)) := by
  have hr := RegularField.radial hR
  have ha := RegularField.radial hA
  have h := RegularField.radial hc
  have h₁ := ha.mul (regular_sq hf)
  have h₂ := (((RegularField.const 2).mul h).mul hf).mul hg
  have h₃ := hr.mul (regular_sq hg)
  exact regular_div ((h₁.sub h₂).add h₃) ((hr.mul ha).sub (regular_sq h))
    (fun _ _ ht => (hd ht).ne') (fun _ _ _ _ => rfl)

def fu (δ : ℝ) : FieldOnCylinder := ki δ - li
def fv (δ : ℝ) : FieldOnCylinder := kj δ - lj

def fB (a : ℝ → ℝ) (f : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T f t q / (2*a t)
def fC₁ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  (X f t q - 2*g t q) / f₁ t
def fC₂ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  (X g t q + 2*f t q) / f₂ t
def fG₁ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T (fC₁ f g) t q - (X (fB f₁ f) t q - lam₃ t * fB f₂ g t q)
def fG₂ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T (fC₂ f g) t q - (X (fB f₂ g) t q + lam₃ t * fB f₁ f t q)

def fQ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  fB f₁ f t q ^ 2 + fB f₂ g t q ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (T (fB f₁ f) t q) (fG₂ f g t q) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (T (fB f₂ g) t q) (-fG₁ f g t q)

theorem fQ_regular (hf : RegularField f) (hg : RegularField g) : RegularField (fQ f g) := by
  have h1 := RegularField.radial f₁_smooth
  have h2 := RegularField.radial f₂_smooth
  have h := RegularField.const 2
  have hb : RegularField (fB f₁ f) := regular_div hf.radial_deriv (h.mul h1)
    (fun _ _ ht => mul_ne_zero two_ne_zero (f₁_pos ht).ne') (fun _ _ _ _ => rfl)
  have hc : RegularField (fB f₂ g) := regular_div hg.radial_deriv (h.mul h2)
    (fun _ _ ht => mul_ne_zero two_ne_zero (f₂_pos ht).ne') (fun _ _ _ _ => rfl)
  have hd : RegularField (fC₁ f g) := regular_div (hf.alongK.sub (h.mul hg)) h1
    (fun _ _ ht => (f₁_pos ht).ne') (fun _ _ _ _ => rfl)
  have he : RegularField (fC₂ f g) := regular_div (hg.alongK.add (h.mul hf)) h2
    (fun _ _ ht => (f₂_pos ht).ne') (fun _ _ _ _ => rfl)
  have hl := RegularField.radial lam₃_smooth
  have hG₁ : RegularField (fG₁ f g) := hd.radial_deriv.sub (hb.alongK.sub (hl.mul hc))
  have hG₂ : RegularField (fG₂ f g) := he.radial_deriv.sub (hc.alongK.add (hl.mul hb))
  exact ((((regular_sq hb).add (regular_sq hc)).sub
    (regular_cost rad₁_smooth off₁_smooth ang₁_smooth det₁_pos hb.radial_deriv hG₂)).sub
    (regular_cost rad₂_smooth off₂_smooth ang₂_smooth det₂_pos hc.radial_deriv hG₁.neg))

theorem fQ_shift (f g : FieldOnCylinder) (q : Label) (s t : ℝ) :
    fQ f g t (Hopf.spin s q) = spinQ
      (fun z r => f r (Hopf.spin z q)) (fun z r => g r (Hopf.spin z q)) s t := by
  simp only [fQ, fB, fG₁, fG₂, fC₁, fC₂, X, T, along_orbit,
    spinQ, spinB, spinG₁, spinG₂]
  rfl

theorem fQ_matched (δ : ℝ) (q : Label) (s t : ℝ) :
    fQ (fu δ) (fv δ) t (Hopf.spin s q) = matchedDensity δ q s t :=
  fQ_shift _ _ _ _ _

theorem matched_eq (δ : ℝ) :
    (fun t q => matchedDensity δ q 0 t) = fQ (fu δ) (fv δ) := by
  funext t q
  rw [← fQ_matched,Hopf.spin_zero]

theorem matched_shift (δ : ℝ) (q : Label) (s t : ℝ) :
    matchedDensity δ (Hopf.spin s q) 0 t = matchedDensity δ q s t := by
  rw [← fQ_matched,Hopf.spin_zero,fQ_matched]

theorem matched_regular (δ : ℝ) : RegularField (fun t q => matchedDensity δ q 0 t) := by
  rw [matched_eq]
  exact fQ_regular ((ki_regular δ).sub li_regular) ((kj_regular δ).sub lj_regular)

theorem matched_integrable (δ : ℝ) (q : Label) (ht : regular t) :
    IntervalIntegrable (fun s => matchedDensity δ q s t) volume 0 (2*Real.pi) := by
  simpa only [matched_shift] using spin_integrable (matched_regular δ) ht q

theorem average {Q : FieldOnCylinder}
    (h : ∀ t q, regular t →
      Q t q = matchedDensity δ q 0 t -
        (X (T (lieTK δ)) t q - T (T (lieKK δ)) t q / 2 - X (X lieTT) t q / 2) / 2)
    (q : Label) (t : ℝ) (ht : regular t) :
    (∫ s in (0:ℝ)..2*Real.pi, Q t (Hopf.spin s q)) / (2*Real.pi) =
      (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
      ((∫ s in (0:ℝ)..2*Real.pi, T (T (lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) / 4 := by
  have h₁ : RegularField (T (lieTK δ)) := (lieTK_regular δ).radial_deriv
  have h₂ : RegularField (T (T (lieKK δ))) := (lieKK_regular δ).radial_deriv.radial_deriv
  have h₃ : RegularField (X lieTT) := lieTT_regular.alongK
  have hi := spin_integrable (f:=X (T (lieTK δ))) h₁.alongK ht q
  have hj := (spin_integrable h₂ ht q).div_const (2:ℝ)
  have hk := (spin_integrable (f:=X (X lieTT)) h₃.alongK ht q).div_const (2:ℝ)
  have hm := matched_integrable δ q ht
  have he : ∀ s, Q t (Hopf.spin s q) = matchedDensity δ q s t -
      (X (T (lieTK δ)) t (Hopf.spin s q) - T (T (lieKK δ)) t (Hopf.spin s q) / 2 -
      X (X lieTT) t (Hopf.spin s q) / 2) / 2 := by
    intro s
    rw [h _ _ ht,matched_shift]
  simp only [he]
  rw [intervalIntegral.integral_sub hm (((hi.sub hj).sub hk).div_const 2),
    intervalIntegral.integral_div,intervalIntegral.integral_sub (hi.sub hj) hk,
    intervalIntegral.integral_sub hi hj,intervalIntegral.integral_div,intervalIntegral.integral_div,
    spin_integral_X h₁ ht q,spin_integral_X h₃ ht q]
  ring

end Twisted.Geo
end

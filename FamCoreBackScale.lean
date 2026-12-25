import FamCoreRowResult
/- Cartesian scale, connection and horizontal part near a zero section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def orient (c : Chart) : ℝ := if c.2 then -1 else 1
def lam (c : Chart) (x : X) := if c.2 then (Core.D c x)⁻¹ else Core.D c x
def scale (c : Chart) (x : X) := 4*lam c x ^2
def norm2 (x : X) := x 2 ^2+x 3 ^2
def innerF (x v : X) := x 2*v 2+x 3*v 3
def areaF (x v : X) := x 2*v 3-x 3*v 2
def qvel (c : Chart) (x v : X) := fderiv ℝ (Core.sectionValue c) x v
def omega (c : Chart) (x v : X) := σ₁ (Core.sectionValue c x) (qvel c x v)
def W (a p : ℝ) (c : Chart) (x v : X) := orient c * (omega c x v - spinC a p c x v)
def slope (c : Chart) (x v : X) := fderiv ℝ (lam c) x v
def radial (c : Chart) (x v : X) := slope c x v / lam c x

lemma orient_sq (c : Chart) : orient c ^ 2=1 := by unfold orient;split <;> norm_num

lemma lam_pos (c : Chart) (x : X) : 0 < lam c x := by
  have h := Core.D_pos c x
  unfold lam
  split <;> positivity

lemma lam_smooth (c : Chart) : ContDiff ℝ ∞ (lam c) := by
  have h := Core.D_smooth c
  unfold lam
  by_cases he : c.2=true
  · simp only [he,if_true]
    exact h.inv (fun x => (Core.D_pos c x).ne')
  · simp only [he];exact h

lemma scale_pos (c : Chart) (x : X) : 0 < scale c x := by
  have h := lam_pos c x
  unfold scale;positivity

lemma scale_eq (c : Chart) (x : X) : scale c x = fiberScale c x := by
  unfold scale lam
  rw [fiberScale_eq,RoundAtlas.vertical]
  split <;> simp

lemma scale_smooth (c : Chart) : ContDiff ℝ ∞ (scale c) := contDiff_const.mul ((lam_smooth c).pow 2)

lemma square_eq (c : Chart) (x : X) : fiberSquare c x = lam c x ^ 2 * norm2 x := by
  rw [fiberSquare,lam]
  split <;> simp only [inv_pow,Core.D_sq,Complex.normSq_apply,norm2,Atlas.w] <;> ring

lemma norm2_zero {x : X} (hx : Atlas.w x = 0) : norm2 x = 0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [norm2,h₁,h₂]

lemma b_repr (c : Chart) (x : X) :
    B c x = (lam c x * x 2) • Core.sectionValue c x +
      (lam c x * (orient c * x 3)) • generatorI (Core.sectionValue c x) := by
  have h : Core.fiber c x = ⟨lam c x*x 2,lam c x*(orient c*x 3)⟩ := by
    unfold Core.fiber lam orient
    split <;> apply Complex.ext <;> simp [Atlas.w,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring
  rw [B,h]

lemma line (x v : X) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

lemma along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ContDiff ℝ ∞ f) (x v : X) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  simpa using ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 (line x v)

lemma dI {q : ℝ → X} {v : X} (hv : HasDerivAt q v 0) :
    HasDerivAt (fun t => generatorI (q t)) (generatorI v) 0 := by
  have h := hasDerivAt_pi.mp hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact h 3
  · exact (h 2).neg

lemma dB (c : Chart) (x v : X) :
    let q := Core.sectionValue c x
    let u := qvel c x v
    let L := lam c x
    let d := slope c x v
    let s := orient c
    fderiv ℝ (B c) x v =
      ((d*x 2+L*v 2) • q + (L*x 2) • u) +
      ((d*(s*x 3)+L*(s*v 3)) • generatorI q + (L*(s*x 3)) • generatorI u) := by
  have h := along (Core.section_smooth c) x v
  have hl := along (lam_smooth c) x v
  have hw := hasDerivAt_pi.mp (line x v)
  have hd := (((hl.fun_mul (hw 2)).fun_smul h).add
    ((hl.fun_mul ((hw 3).const_mul (orient c))).fun_smul (dI h)))
  have he := (along (RoundAtlas.B_smooth c) x v).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => b_repr c _))
  simpa [qvel,slope,add_comm] using he

end Twisted.Metric10.CoreBack
end

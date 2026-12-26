import FamCylinder

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Joint smoothness of the actual one-turn inverse, twice iterated.
    A global extension of the reciprocal avoids demanding nonvanishing
    on nonphysical labels. The parameter is included through the round limit. -/
namespace Twisted.Return7
open Level8 MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

def bumpDen (z : ℂ) : ℝ :=
  Complex.normSq z + Real.smoothTransition (1 - Complex.normSq z)

theorem bumpDen_pos (z : ℂ) : 0 < bumpDen z := by
  unfold bumpDen
  by_cases hz : z = 0
  · simp [hz,Real.smoothTransition.one_of_one_le]
  exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz)
    (Real.smoothTransition.nonneg _)

theorem bumpDen_smooth (n : ℕ) : ContDiff ℝ n bumpDen := by
  have hn : ContDiff ℝ n Complex.normSq := by
    rw [show (⇑Complex.normSq) = (fun z => z.re*z.re+z.im*z.im) from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact hn.add ((contDiff_infty.mp Real.smoothTransition.contDiff n).comp (contDiff_const.sub hn))

def safeInv (z : ℂ) : ℂ := conj z * (((bumpDen z)⁻¹ : ℝ) : ℂ)

theorem safeInv_eq {z : ℂ} (h : 1 < ‖z‖) : safeInv z = z⁻¹ := by
  have hz : 1 ≤ Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  rw [safeInv,bumpDen,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz),
    add_zero,Complex.inv_def]

theorem safeInv_smooth (n : ℕ) : ContDiff ℝ n safeInv :=
  Complex.conjCLE.contDiff.mul
    (Complex.ofRealCLM.contDiff.comp ((bumpDen_smooth n).inv fun z => (bumpDen_pos z).ne'))

theorem multiplier_smooth (ℓ n : ℕ) : ContDiff ℝ n (multiplier ℓ) := by
  have h : ContDiff ℝ n (fun x : ℝ => (ℓ:ℝ)*x/2) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp h).mul (contDiff_const (c := Complex.I))).cexp.neg

abbrev E := ℝ × Atlas.X

structure Family where
  flow : ℝ × E → Atlas.X
  period : E → ℝ
  defect : E → ℝ
  smoothFlow : ∀ n : ℕ, ContDiff ℝ n flow
  smoothPeriod : ∀ n : ℕ, ContDiff ℝ n period
  smoothDefect : ∀ n : ℕ, ContDiff ℝ n defect

namespace Family
variable (A : Family)

def integrand (G : E → ℂ) (p : ℝ × E) :=
  A.period p.2 • G (p.2.1,A.flow (p.1 * A.period p.2,p.2))

def inverse (ℓ : ℕ) (G : E → ℂ) (x : E) : ℂ :=
  (∫ t in (0:ℝ)..1, A.integrand G (t,x)) * safeInv (multiplier ℓ (A.defect x) - 1)

def twice (ℓ : ℕ) (G : E → ℂ) := A.inverse ℓ (A.inverse ℓ G)

theorem inverse_smooth (ℓ : ℕ) {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G)
    (n : ℕ) : ContDiff ℝ n (A.inverse ℓ G) := by
  have hi (k : ℕ) : ContDiff ℝ k (A.integrand G) := by
    have ht := (A.smoothPeriod k).comp (f := fun p : ℝ × E => p.2) contDiff_snd
    exact ht.smul ((hG k).comp (contDiff_snd.fst.prodMk ((A.smoothFlow k).comp
      ((contDiff_fst.mul ht).prodMk contDiff_snd))))
  exact (smooth_label_integral 0 1 n hi).mul ((safeInv_smooth n).comp
      (((multiplier_smooth ℓ n).comp (A.smoothDefect n)).sub contDiff_const))

theorem twice_smooth (ℓ : ℕ) {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G)
    (n : ℕ) : ContDiff ℝ n (A.twice ℓ G) :=
  A.inverse_smooth ℓ (A.inverse_smooth ℓ hG) n

variable {φ : SpinFlow} {τ δ : Label → ℝ} {d p : ℝ} {ℓ : ℕ}

structure Slice (p : ℝ) (φ : SpinFlow) (τ δ : Label → ℝ) : Prop where
  flow : ∀ t (q : Label), A.flow (t,p,q.val) = (φ t q).val
  period : ∀ q : Label, A.period (p,q.val) = τ q
  defect : ∀ q : Label, A.defect (p,q.val) = δ q

variable {A}

theorem Slice.inverse_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d) (hl : ℓ ≤ 3)
    {G : E → ℂ} (hG : Continuous G) (q : Label) :
    A.inverse ℓ G (p,q.val) =
    primitive φ τ (fun r => multiplier ℓ (δ r)) (fun r => G (p,r.val)) q := by
  have hc : Continuous (fun t => G (p,A.flow (t,p,q.val))) :=
    hG.comp (continuous_const.prodMk
      ((A.smoothFlow 0).continuous.comp (Continuous.prodMk_left (p,q.val))))
  have he := intervalIntegral.integral_comp_smul_deriv (a:=0) (b:=1)
    (f:=fun s : ℝ => s*τ q) (f':=fun _ => τ q)
    (fun s _ => by simpa using (hasDerivAt_id' s).mul_const (τ q)) continuousOn_const hc
  simp only [Function.comp_def,zero_mul,one_mul,hs.flow] at he
  simp only [inverse,integrand,hs.period,hs.flow,hs.defect,he,primitive,
    safeInv_eq (low_divisor hl h.large (h.bound q)),div_eq_mul_inv]

theorem Slice.twice_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d) (hl : ℓ ≤ 3)
    {G : E → ℂ} (hG : ∀ n : ℕ, ContDiff ℝ n G) (q : Label) :
    A.twice ℓ G (p,q.val) =
    U φ τ (fun r => multiplier ℓ (δ r)) (fun r => G (p,r.val)) q := by
  rw [twice,hs.inverse_eq h hl (A.inverse_smooth ℓ hG 0).continuous]
  simp only [hs.inverse_eq h hl (hG 0).continuous,U]

end Family
end Twisted.Return7

/-! The two actual end inverses, including their normal quarter turns,
    are restrictions of smooth functions of the deformation and label.
    On compact sets all ambient derivatives converge uniformly. -/
namespace Twisted.Return7
open Level8 End8 MeasureTheory Filter Topology

namespace Family

variable (A : Family)

def base (R : Atlas.X → Atlas.X) (ℓ : ℕ) (z : E) : ℂ :=
  ambient ℓ (R z.2)

def mExt (R : Atlas.X → Atlas.X) (z : E) : ℝ :=
  (A.twice 3 (base R 3) z).re + (A.twice 1 (base R 1) z).re

def pExt (R : Atlas.X → Atlas.X) (z : E) : ℝ :=
  (1 / Real.sqrt 2) * A.mExt (fun x => Hopf.rotate (Real.pi/2) (R x)) z +
    (-1 / Real.sqrt 2) * A.mExt R z

variable {R : Atlas.X → Atlas.X}

theorem base_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (ℓ n : ℕ) :
    ContDiff ℝ n (base R ℓ) :=
  (contDiff_infty.mp (ambient_smooth ℓ) n).comp ((hR n).comp contDiff_snd)

theorem mExt_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (n : ℕ) :
    ContDiff ℝ n (A.mExt R) :=
  (Complex.reCLM.contDiff.comp (A.twice_smooth 3 (base_smooth hR 3) n)).add
    (Complex.reCLM.contDiff.comp (A.twice_smooth 1 (base_smooth hR 1) n))

theorem pExt_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (n : ℕ) :
    ContDiff ℝ n (A.pExt R) := by
  have h : ∀ j : ℕ, ContDiff ℝ j (fun x => Hopf.rotate (Real.pi/2) (R x)) :=
    fun j => (Hopf.rotate_smooth j).comp (f := fun x => (Real.pi/2,R x)) (contDiff_const.prodMk (hR j))
  exact (contDiff_const.mul (A.mExt_smooth h n)).add (contDiff_const.mul (A.mExt_smooth hR n))

variable {A} {φ : SpinFlow} {τ δ : Label → ℝ} {d p : ℝ}
variable {P : Label → Label}

theorem Slice.mExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hR : ∀ n : ℕ, ContDiff ℝ n R) (hv : ∀ q : Label, R q.val = (P q).val)
    (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) (q : Label) :
    A.mExt R (p,q.val) = (h.minusAt P hp he).u q := by
  rw [mExt,hs.twice_eq h (by decide : 3 ≤ 3) (base_smooth hR 3),
    hs.twice_eq h (by decide : 1 ≤ 3) (base_smooth hR 1)]
  simp only [base,hv,Return.minusAt,Solution.rewrite,Solution.linear,Solution.combine,
    Return.solve,Mode.solve,F,one_mul]

theorem Slice.pExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hR : ∀ n : ℕ, ContDiff ℝ n R) (hv : ∀ q : Label, R q.val = (P q).val)
    (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) (q : Label) :
    A.pExt R (p,q.val) = (h.plusAt P hp he).u q := by
  have hr : ∀ j : ℕ, ContDiff ℝ j (fun x => Hopf.rotate (Real.pi/2) (R x)) :=
    fun j => (Hopf.rotate_smooth j).comp (f := fun x => (Real.pi/2,R x)) (contDiff_const.prodMk (hR j))
  have hv' : ∀ r : Label, Hopf.rotate (Real.pi/2) (R r.val) =
      (Hopf.spin (Real.pi/2) (P r)).val := by intro r; rw [hv]; rfl
  have cp : Continuous (fun r => Hopf.spin (Real.pi/2) (P r)) :=
    Hopf.spin_continuous.comp (f := fun r => (Real.pi/2,P r)) (continuous_const.prodMk hp)
  have ep (u : ℝ) (r : Label) : L u (Hopf.spin (Real.pi/2) (P r)) =
      Hopf.spin (Real.pi/2) (P (L u r)) := by rw [L_spin,he]
  rw [pExt,hs.mExt_eq h hr (P := fun r => Hopf.spin (Real.pi/2) (P r)) hv' cp ep,
    hs.mExt_eq h hR hv hp he]
  rfl

end Family
end Twisted.Return7

/-! Twice iterating the tangent map packages all spatial derivatives
    through order two. No differentiability in the sequence parameter
    is needed, even when both members of a composition vary. -/
namespace Twisted.Return7.Jets
open Filter Topology
open scoped Uniformity

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {g : Y → Z} {h : X → Z}

abbrev T (V : Type) := V × V
abbrev J (V : Type) := T (T V)

def tan (f : X → Y) (x : T X) : T Y := (f x.1, fderiv ℝ f x.1 x.2)

def jet (f : X → Y) := tan (tan f)

theorem tan_C1 (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (tan f) :=
  ((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp contDiff_fst).prodMk
    (((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).comp contDiff_fst).clm_apply
      contDiff_snd)

theorem jet_continuous (hf : ContDiff ℝ 2 f) : Continuous (jet f) := by
  have ht := tan_C1 hf
  exact (ht.continuous.comp continuous_fst).prodMk
    ((((ht.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuous).comp
      continuous_fst).clm_apply continuous_snd)

theorem tan_comp (hg : Differentiable ℝ g) (hf : Differentiable ℝ f) :
    tan (g ∘ f) = tan g ∘ tan f := by
  funext x
  simp only [tan,Function.comp_apply,fderiv_comp _ (hg _) (hf _),
    ContinuousLinearMap.comp_apply]

theorem jet_comp (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    jet (g ∘ f) = jet g ∘ jet f := by
  unfold jet
  rw [tan_comp (hg.differentiable (by norm_num)) (hf.differentiable (by norm_num)),
    tan_comp ((tan_C1 hg).differentiable le_rfl) ((tan_C1 hf).differentiable le_rfl)]

def shuffle (x : T Y × T Z) : T (Y × Z) := ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem shuffle_smooth : ContDiff ℝ 1 (shuffle (Y := Y) (Z := Z)) := by
  unfold shuffle
  fun_prop

theorem tan_prod (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    tan (fun x => (f x,h x)) = shuffle ∘ (fun x => (tan f x,tan h x)) := by
  funext x
  rw [tan,(hf x.1).fderiv_prodMk (hh x.1)]
  rfl

def join (x : J Y × J Z) : J (Y × Z) := tan shuffle (shuffle x)

theorem join_continuous : Continuous (join (Y := Y) (Z := Z)) := by
  have ht : ContDiff ℝ 1 (shuffle (Y := Y) (Z := Z)) := shuffle_smooth
  have hc : Continuous (tan (shuffle (Y := Y) (Z := Z))) :=
    (ht.continuous.comp continuous_fst).prodMk
      (((ht.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuous.comp
        continuous_fst).clm_apply continuous_snd)
  exact hc.comp shuffle_smooth.continuous

theorem jet_prod (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) :
    jet (fun x => (f x,h x)) = fun x => join (jet f x,jet h x) := by
  have ht := (tan_C1 hf).differentiable le_rfl
  have hu := (tan_C1 hh).differentiable le_rfl
  unfold jet
  rw [tan_prod (hf.differentiable (by norm_num)) (hh.differentiable (by norm_num)),
    tan_comp (shuffle_smooth.differentiable le_rfl) (ht.prodMk hu),tan_prod ht hu]
  rfl

theorem jet_const (c : Y) : jet (fun _ : X => c) = fun _ => ((c,0),(0,0)) := by
  have hc : tan (fun _ : X => c) = fun _ => (c,0) := by
    funext
    simp [tan]
  unfold jet
  rw [hc]
  funext
  simp [tan]
  rfl

variable {I : Type*} {l : Filter I} {F : I → X → Y} {G : I → Y → Z} {H : I → X → Z}

end Twisted.Return7.Jets

/-! At parameter zero the inverse is exactly the normalized real round
    primitive of Section 5, including signs and factors of two. -/
namespace Twisted.Return7
open End8 MeasureTheory Hopf

def roundTime (_ : Label) : ℝ := Real.pi
def noDefect (_ : Label) : ℝ := 0

theorem roundReturn : Return spin roundTime noDefect 5 := by
  refine ⟨spin_zero,spin_add,spin_continuous,fun _ _ => rfl,fun _ _ => rfl,
    fun q => ?_,le_rfl,fun q => ?_⟩
  · simp only [noDefect,abs_zero]; positivity
  · simp [noDefect,roundTime,L_pi]

theorem round_integrable {Y : Type} [NormedAddCommGroup Y]
    {G : Label → Y} (hG : Continuous G) (q : Label) :
    IntervalIntegrable (fun t => G (spin t q)) volume (0:ℝ) Real.pi :=
  (hG.comp (spin_continuous.comp (Continuous.prodMk_left q))).intervalIntegrable 0 Real.pi

theorem round_primitive {G : Label → ℂ} (hG : Continuous G) (ℓ : ℕ) :
    (fun q => (primitive spin roundTime (fun r => multiplier ℓ (noDefect r)) G q).re) =
      Kernel9.primitive (fun q => (G q).re) := by
  funext q
  have he : (∫ t in (0:ℝ)..Real.pi, (G (spin t q)).re) =
      (∫ t in (0:ℝ)..Real.pi, G (spin t q)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (round_integrable hG q)
  rw [Kernel9.primitive,he,primitive]
  norm_num [roundTime,noDefect,multiplier,Level8.phase,Complex.div_re,Complex.normSq_apply]
  poly_close

theorem round_U {G : Label → ℂ} (hG : Continuous G) (ℓ : ℕ) :
    (fun q => (U spin roundTime (fun r => multiplier ℓ (noDefect r)) G q).re) =
      Kernel9.U (fun q => (G q).re) := by
  have hc : Continuous (primitive spin roundTime (fun r => multiplier ℓ (noDefect r)) G) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun q t => G (spin t q))
      (hG.comp (spin_continuous.comp (f := fun r : Label × ℝ => (r.2,r.1))
        (continuous_snd.prodMk continuous_fst))) 0 Real.pi).div_const (multiplier ℓ 0 - 1)
  unfold U Kernel9.U
  rw [round_primitive hc, round_primitive hG]

theorem primitive_linear {f g : Label → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : Kernel9.primitive (fun q => a * f q + b * g q) =
      fun q => a * Kernel9.primitive f q + b * Kernel9.primitive g q := by
  funext q
  unfold Kernel9.primitive
  rw [intervalIntegral.integral_add ((round_integrable hf q).const_mul a)
    ((round_integrable hg q).const_mul b),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  poly_close

theorem U_linear {f g : Label → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : Kernel9.U (fun q => a * f q + b * g q) =
      fun q => a * Kernel9.U f q + b * Kernel9.U g q := by
  unfold Kernel9.U
  rw [primitive_linear hf hg,primitive_linear (Kernel9.primitive_continuous hf)
    (Kernel9.primitive_continuous hg)]

theorem round_minus (P : Label → Label) (hp : Continuous P)
    (he : ∀ u q, L u (P q) = P (L u q)) :
    (roundReturn.minusAt P hp he).u = Kernel9.U (fun q => minus (P q)) := by
  have h3 : Continuous (fun q => F 3 (P q)) := (F_continuous 3).comp hp
  have h1 : Continuous (fun q => F 1 (P q)) := (F_continuous 1).comp hp
  have hsum : (fun q => minus (P q)) =
      (fun q => 1 * (F 3 (P q)).re + 1 * (F 1 (P q)).re) := by funext; simp [minus]
  conv_rhs => rw [hsum]
  rw [U_linear (f := fun q => (F 3 (P q)).re) (g := fun q => (F 1 (P q)).re) (Complex.continuous_re.comp h3) (Complex.continuous_re.comp h1),
    ← round_U h3 3,← round_U h1 1]
  rfl

theorem round_plus (P : Label → Label) (hp : Continuous P)
    (he : ∀ u q, L u (P q) = P (L u q)) :
    (roundReturn.plusAt P hp he).u = Kernel9.U (fun q => plus (P q)) := by
  let Q := fun q => spin (Real.pi/2) (P q)
  have hq : Continuous Q :=
    spin_continuous.comp (f := fun r => (Real.pi/2,P r)) (continuous_const.prodMk hp)
  have eq : ∀ u q, L u (Q q) = Q (L u q) := fun u q => by unfold Q; rw [L_spin,he]
  have hsum : (fun q => plus (P q)) =
      (fun q => 1 / Real.sqrt 2 * minus (Q q) + -1 / Real.sqrt 2 * minus (P q)) := by
    funext; unfold plus Q; ring
  conv_rhs => rw [hsum]
  rw [U_linear (f := fun q => minus (Q q)) (g := fun q => minus (P q)) (minus_continuous.comp hq) (minus_continuous.comp hp),
      ← round_minus Q hq eq,← round_minus P hp he]
  rfl

end Twisted.Return7

/-! Explicit extensions of the tilted solutions and arbitrary finite
    regularity under a jointly regular change of angle and label. -/
namespace Twisted.Return7.Family
open End8 MeasureTheory Filter Topology

def quarter : Atlas.X → Atlas.X := rotateI (Real.pi/2)

theorem quarter_smooth (n : ℕ) : ContDiff ℝ n quarter :=
  (contDiff_infty.mp rotateI_smooth n).comp
    (f := fun x : Atlas.X => (Real.pi/2,x)) (contDiff_const.prodMk contDiff_id)

theorem quarter_continuous : Continuous (spinI (Real.pi/2)) :=
  spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q))
    (continuous_const.prodMk continuous_id)

variable (A : Family)

def leftExt (α : E → ℝ) (z : E) : ℝ :=
  Real.cos (α z) * A.mExt id z + -Real.sin (α z) * A.mExt quarter z

def rightExt (β : E → ℝ) (P : E → Atlas.X) (z : E) : ℝ :=
  let w := (z.1,P z)
  Real.cos (β w) * A.pExt id w + -Real.sin (β w) * A.pExt quarter w

variable {α β : E → ℝ} {P : E → Atlas.X} {k : ℕ}

theorem leftExt_smooth (hα : ContDiff ℝ k α) : ContDiff ℝ k (A.leftExt α) :=
  (hα.cos.mul (A.mExt_smooth (fun _ => contDiff_id) k)).add
    (hα.sin.neg.mul (A.mExt_smooth quarter_smooth k))

theorem rightExt_smooth (hβ : ContDiff ℝ k β) (hP : ContDiff ℝ k P) :
    ContDiff ℝ k (A.rightExt β P) := by
  have h : ContDiff ℝ k (fun w => Real.cos (β w) * A.pExt id w +
      -Real.sin (β w) * A.pExt quarter w) :=
    (hβ.cos.mul (A.pExt_smooth (fun _ => contDiff_id) k)).add
      (hβ.sin.neg.mul (A.pExt_smooth quarter_smooth k))
  exact h.comp (f := fun z : E => (z.1,P z)) (contDiff_fst.prodMk hP)

variable {A} {p d : ℝ} {φ : SpinFlow} {τ δ a b : Label → ℝ} {Q : Label → Label}

theorem Slice.leftExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (ha : ∀ t q, a (φ t q) = a q) (hv : ∀ r : Label, α (p,r.val) = a r) (q : Label) :
    A.leftExt α (p,q.val) = (h.leftSolution ha).u q := by
  rw [leftExt,hv,hs.mExt_eq h (R := id) (P := id) (fun _ => contDiff_id)
       (fun _ => rfl) continuous_id (fun _ _ => rfl),
      hs.mExt_eq h quarter_smooth (P := spinI (Real.pi/2))
       (fun _ => rfl) quarter_continuous (fun u r => L_spinI u _ r)]
  rfl

theorem Slice.rightExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hb : ∀ t q, b (φ t q) = b q) (hv : ∀ r : Label, β (p,r.val) = b r)
    (hQ : ∀ t q, Q (φ t q) = φ t (Q q)) (hw : ∀ r : Label, P (p,r.val) = (Q r).val)
    (q : Label) : A.rightExt β P (p,q.val) = (h.rightSolution hb Q hQ).u q := by
  simp only [rightExt,hw,hv]
  rw [hs.pExt_eq h (R := id) (P := id) (fun _ => contDiff_id)
       (fun _ => rfl) continuous_id (fun _ _ => rfl),
      hs.pExt_eq h quarter_smooth (P := spinI (Real.pi/2))
       (fun _ => rfl) quarter_continuous (fun u r => L_spinI u _ r)]
  rfl

end Twisted.Return7.Family

/-! Apply the smooth inverse to the time-changed spin flow of Section 7.
    All zero-parameter identifications hold for the specific Section 8 data. -/
namespace Twisted.Glide
open Return7 End8 Filter Topology

variable {a : ℝ}

def returnFamily (ha : 0 < a) : Family where
  flow z := ambient a z.1 z.2.1 z.2.2
  period z := tauExt a z.1 z.2
  defect z := deltaExt a z.1 z.2
  smoothFlow := flow_smooth ha
  smoothPeriod := tau_smooth a
  smoothDefect := delta_smooth ha

theorem return_slice (ha : 0 < a) (p : ℝ) :
    (returnFamily ha).Slice p (flow a p) (τ a p) (δ a p) :=
  ⟨fun t q => ambient_val a t p q,fun _ => rfl,fun _ => rfl⟩

theorem round_slice (ha : 0 < a) :
    (returnFamily ha).Slice 0 Hopf.spin roundTime noDefect := by
  constructor
  · intro t q
    exact (ambient_val a t 0 q).trans (congrArg Subtype.val (round_flow a t q))
  · intro q
    exact round_time a Real.pi q.val
  · intro q
    change deltaExt a 0 q.val = 0
    simp [deltaExt,bend,elapsed,drift]

theorem left_round (ha : 0 < a) {α : E → ℝ} (hα : ∀ q : Label, α (0,q.val) = 0)
    (q : Label) : (returnFamily ha).leftExt α (0,q.val) = Kernel9.U minus q := by
  have h := (round_slice ha).mExt_eq roundReturn (R := id) (P := id)
    (fun _ => contDiff_id) (fun _ => rfl) continuous_id (fun _ _ => rfl) q
  rw [round_minus] at h
  simpa only [Family.leftExt,hα,Real.cos_zero,Real.sin_zero,neg_zero,one_mul,zero_mul,add_zero]
    using h

variable {p d : ℝ} {α β : Label → ℝ} {P : Label → Label}

theorem left_smooth_label (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hα : ∀ t q, α (flow a p t q) = α q) (hs : Kernel9.SmoothLabel α) :
    Kernel9.SmoothLabel (h.leftSolution hα).u := by
  obtain ⟨r,hr,he⟩ := hs
  let G : E → ℝ := fun z => r z.2
  have hg (n : ℕ) : ContDiff ℝ n G := (hr n).comp contDiff_snd
  exact ⟨fun x => (returnFamily ha).leftExt G (p,x),
    fun n => ((returnFamily ha).leftExt_smooth (hg n)).comp
      (f := fun x : Atlas.X => (p,x)) (contDiff_const.prodMk contDiff_id),
    (return_slice ha p).leftExt_eq h hα (α := G) he⟩

theorem right_smooth_label (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hβ : ∀ t q, β (flow a p t q) = β q) (hs : Kernel9.SmoothLabel β)
    (hP : ∀ t q, P (flow a p t q) = flow a p t (P q))
    (hsP : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (P q).val) : Kernel9.SmoothLabel (h.rightSolution hβ P hP).u := by
  obtain ⟨r,hr,he⟩ := hs
  obtain ⟨s,ht,hv⟩ := hsP
  let G : E → ℝ := fun z => r z.2
  let H : E → Atlas.X := fun z => s z.2
  have hg (n : ℕ) : ContDiff ℝ n G := (hr n).comp contDiff_snd
  have hh (n : ℕ) : ContDiff ℝ n H := (ht n).comp contDiff_snd
  exact ⟨fun x => (returnFamily ha).rightExt G H (p,x),
    fun n => ((returnFamily ha).rightExt_smooth (hg n) (hh n)).comp
      (f := fun x : Atlas.X => (p,x)) (contDiff_const.prodMk contDiff_id),
    (return_slice ha p).rightExt_eq h hβ (β := G) (P := H) he hP hv⟩

end Twisted.Glide

/-! The low modes require no resonant-orbit analysis. Compactness gives
    one neighborhood of p=0 valid for every label, including the equator
    and meridians. The explicit cylinder entries then solve the kernel PDE. -/
namespace Twisted.Return7
open Kernel9 Filter Topology

variable {φ : SpinFlow} {f g : Label → ℝ}

theorem correction_support (A : Solution φ f) (B : Solution φ g) :
    InteriorSupport (correction A B) := by
  refine ⟨1/4,by norm_num,?_⟩
  intro t q ht
  rcases ht with ht|ht
  · obtain ⟨_,_,hl,hr⟩ := left_profiles ht
    simp [correction,hl,hr]
  · obtain ⟨_,_,hl,hr⟩ := right_profiles (t := t) (by linarith)
    simp [correction,hl,hr]

theorem correction_smooth {A : Solution φ f} {B : Solution φ g}
    (hm : SmoothLabel A.u) (hp : SmoothLabel B.u) : SmoothField (correction A B) := by
  obtain ⟨u,hu,eu⟩ := hm
  obtain ⟨v,hv,ev⟩ := hp
  refine ⟨fun z => -secondD bMinus z.1 * u z.2 - secondD bPlus z.1 * v z.2,?_,?_⟩
  · intro n
    have hl := contDiff_infty.mp (secondD_smooth bMinus_smooth) n
    have hr := contDiff_infty.mp (secondD_smooth bPlus_smooth) n
    exact (((hl.comp contDiff_fst).neg).mul ((hu n).comp contDiff_snd)).sub
      ((hr.comp contDiff_fst).mul ((hv n).comp contDiff_snd))
  · intro t q
    simp only [eu,ev,correction]

end Twisted.Return7

/-! Smooth tensor extension of the radial correction in arbitrary valid
    cylinder coordinates, with the exact kernel computation, and the
    concrete smooth zero-tilt solution for each integer N ≥ 3. -/
namespace Twisted.Return7
open Atlas Kernel9 Filter Topology

variable {b : Cylinder} {f g : Label → ℝ} {h k : Tensor}

/-- The purely tangential lift, possibly with additional mixed gauge terms. -/
structure Tangential (b : Cylinder) (k : Tensor) (f g : Label → ℝ) : Prop where
  xx : ∀ t q, regular t → b.pull k b.X b.X t q = kXX f g t q
  tx : ∀ t q, regular t → b.pull k b.T b.X t q = 0
  tt : ∀ t q, regular t → b.pull k b.T b.T t q = 0

/-- The radial dual pairs to one with T and vanishes on the angular direction. -/
structure Dual (b : Cylinder) (h : Tensor) : Prop where
  tt : ∀ t q, regular t → b.pull h b.T b.T t q = 1
  tx : ∀ t q, regular t → b.pull h b.T b.X t q = 0

def fill (r : OrbitCoordinates b) (h k : Tensor) (A : Solution b.φ f) (B : Solution b.φ g) :=
  k + r.square h OrbitPoint.T (correction A B)

theorem square_pull (r : OrbitCoordinates b) (h : Tensor) (V : FieldOnCylinder)
    (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
    b.pull (r.square h OrbitPoint.T V) Y Z t q =
      V t q * b.pull h b.T Y t q * b.pull h b.T Z t q := by
  unfold Cylinder.pull
  rw [r.square_eval,r.recover t q ht]

theorem fill_entries (r : OrbitCoordinates b) (A : Solution b.φ f) (B : Solution b.φ g)
    (hh : Dual b h) (hk : Tangential b k f g) : Entries b (fill r h k A B) A B := by
  have he (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
      b.pull (fill r h k A B) Y Z t q =
      b.pull k Y Z t q + correction A B t q * b.pull h b.T Y t q * b.pull h b.T Z t q := by
    rw [← square_pull r h (correction A B) Y Z t q ht]
    exact Kernel9.eval_add _ _ _ _ _ _
  constructor
  · intro t q ht
    rw [he _ _ t q ht, hk.xx t q ht, hh.tx t q ht,mul_zero,add_zero]
  · intro t q ht
    rw [he _ _ t q ht, hk.tx t q ht, hh.tx t q ht,mul_zero,add_zero]
  · intro t q ht
    rw [he _ _ t q ht,hk.tt t q ht,hh.tt t q ht,mul_one,mul_one,zero_add]

theorem fill_germ (r : OrbitCoordinates b) (hc : r.CoreCharts) (h k : Tensor)
    (A : Solution b.φ f) (B : Solution b.φ g) (c : Chart) (x : Atlas.X)
    (hx : r.read c x = none) :
    ∀ᶠ y in 𝓝 x, ∀ i j, fill r h k A B c y i j = k c y i j := by
  filter_upwards [r.square_zero hc h OrbitPoint.T (correction_support A B) c x hx] with y hy
  exact fun i j => (congrArg (k c y i j + ·) (hy i j)).trans (add_zero _)

end Twisted.Return7

/-! A single ambient formula gives the radial solution at all the
    deformations p=1/√(2N−1) and at p=0. It has no small denominator,
    vanishes on a fixed pair of collars, and its jets converge uniformly
    on compact subsets (for jointly regular angle and pullback data). -/
namespace Twisted.Glide
open Return7 End8 Kernel9 Filter Topology

variable {a p d : ℝ}
variable {α β : E → ℝ} {P : E → Atlas.X}

def radialFamily (ha : 0 < a) (α β : E → ℝ) (P : E → Atlas.X)
    (w : ℝ × ℝ × Atlas.X) : ℝ :=
  -secondD bMinus w.2.1 * (returnFamily ha).leftExt α (w.1,w.2.2) -
    secondD bPlus w.2.1 * (returnFamily ha).rightExt β P (w.1,w.2.2)

theorem radial_smooth (ha : 0 < a) {k : ℕ}
    (hα : ContDiff ℝ k α) (hβ : ContDiff ℝ k β) (hP : ContDiff ℝ k P) :
    ContDiff ℝ k (radialFamily ha α β P) := by
  have hl := contDiff_infty.mp (secondD_smooth bMinus_smooth) k
  have hr := contDiff_infty.mp (secondD_smooth bPlus_smooth) k
  have hz : ContDiff ℝ k (fun w : ℝ × ℝ × Atlas.X => (w.1,w.2.2)) :=
    contDiff_fst.prodMk contDiff_snd.snd
  exact (((hl.comp contDiff_snd.fst).neg).mul
    (((returnFamily ha).leftExt_smooth hα).comp hz)).sub
    ((hr.comp contDiff_snd.fst).mul (((returnFamily ha).rightExt_smooth hβ hP).comp hz))

variable {l r : Label → ℝ} {Q : Label → Label}

theorem radial_eval (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hl : ∀ t q, l (flow a p t q) = l q) (hα : ∀ q : Label, α (p,q.val) = l q)
    (hr : ∀ t q, r (flow a p t q) = r q) (hβ : ∀ q : Label, β (p,q.val) = r q)
    (hQ : ∀ t q, Q (flow a p t q) = flow a p t (Q q)) (hP : ∀ q : Label, P (p,q.val) = (Q q).val)
    (t : ℝ) (q : Label) :
    radialFamily ha α β P (p,t,q.val) =
      Return7.correction (h.leftSolution hl) (h.rightSolution hr Q hQ) t q := by
  rw [radialFamily,(return_slice ha p).leftExt_eq h hl hα,
      (return_slice ha p).rightExt_eq h hr hβ hQ hP,Return7.correction]

end Twisted.Glide

/-! Section 9 at exactly finite regularity. The angle and gluing data
    may vary with N without any smooth interpolation in N. Their C²
    convergence suffices for C² convergence of the radial correction. -/
namespace Twisted.Glide
open Return7 Return7.Jets End8 Kernel9 Filter Topology
variable {a : ℝ}

/-- p, radial and spin coordinates, transported spin, and the two angles. -/
abbrev Args := ℝ × E × Atlas.X × ℝ × ℝ

def evalRadial (ha : 0 < a) (w : Args) : ℝ :=
  let x := (w.1,w.2.1.2)
  let y := (w.1,w.2.2.1)
  let l := w.2.2.2.1
  let r := w.2.2.2.2
  (-secondD bMinus w.2.1.1 *
     (Real.cos l * (returnFamily ha).mExt id x +
       -Real.sin l * (returnFamily ha).mExt Family.quarter x)) -
   secondD bPlus w.2.1.1 *
     (Real.cos r * (returnFamily ha).pExt id y +
       -Real.sin r * (returnFamily ha).pExt Family.quarter y)

theorem evalRadial_smooth (ha : 0 < a) : ContDiff ℝ 2 (evalRadial ha) := by
  have hl : ContDiff ℝ 2 (fun w : Args => w.2.2.2.1) := by fun_prop
  have hr : ContDiff ℝ 2 (fun w : Args => w.2.2.2.2) := by fun_prop
  have hx : ContDiff ℝ 2 (fun w : Args => (w.1,w.2.1.2)) := by fun_prop
  have hy : ContDiff ℝ 2 (fun w : Args => (w.1,w.2.2.1)) := by fun_prop
  have ht : ContDiff ℝ 2 (fun w : Args => w.2.1.1) := by fun_prop
  have h1 : ContDiff ℝ 2 (secondD bMinus) :=
    by simpa using contDiff_infty.mp (secondD_smooth bMinus_smooth) 2
  have h2 : ContDiff ℝ 2 (secondD bPlus) :=
    by simpa using contDiff_infty.mp (secondD_smooth bPlus_smooth) 2
  let C := returnFamily ha
  have hi : ∀ k : ℕ, ContDiff ℝ k (id : Atlas.X → Atlas.X) := fun _ => contDiff_id
  have hm := (hl.cos.mul ((C.mExt_smooth hi 2).comp hx)).add
    (hl.sin.neg.mul ((C.mExt_smooth Family.quarter_smooth 2).comp hx))
  have hp := (hr.cos.mul ((C.pExt_smooth hi 2).comp hy)).add
    (hr.sin.neg.mul ((C.pExt_smooth Family.quarter_smooth 2).comp hy))
  exact (((h1.comp ht).neg).mul hm).sub ((h2.comp ht).mul hp)

def spatialRadial (ha : 0 < a) (p : ℝ) (α β : Atlas.X → ℝ)
    (P : Atlas.X → Atlas.X) (z : E) : ℝ :=
  radialFamily ha (fun w => α w.2) (fun w => β w.2) (fun w => P w.2) (p,z)

end Twisted.Glide

/-! The pulled-back geodesic contact form, expressed in ambient coordinates.
    We use the extension 1 − z² of W off the sphere, so the cap derivative
    cancels in the alternating derivative of the form. -/
namespace Twisted.Glide
open Return7

/-- Half of the derivative of the height function. -/
def radialZ (x u : Atlas.X) : ℝ :=
  x 1*u 3 + x 3*u 1 - x 0*u 2 - x 2*u 0

def radialY (x u : Atlas.X) : ℝ :=
  x 2*u 3 + x 3*u 2 + x 0*u 1 + x 1*u 0

def radialM (x u : Atlas.X) : ℝ :=
  x 0*u 0 - x 1*u 1 - x 2*u 2 + x 3*u 3

def alpha (a p : ℝ) (x u : Atlas.X) : ℝ :=
  Hopf.generator x ⬝ᵥ u + p^2 * quotient a (1-z x^2) * y x * radialZ x u

def dAlpha (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => alpha a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => alpha a p (x + s • v) u) 0

theorem one_sub_z (q : Label) : 1-z q.val^2 = W q.val := by linarith only [unit q]

theorem quotient_mul_W {a : ℝ} (ha : 0 < a) (x : Atlas.X) :
    quotient a (W x) * W x = cap a (W x) := by
  unfold quotient
  by_cases h : W x = 0
  · rw [h,cap_zero ha (by linarith),mul_zero]
  · exact div_mul_cancel₀ _ h

theorem radialZ_field (a p : ℝ) (x : Atlas.X) :
    radialZ x (field a p x) = (1 + p^2 * cap a (W x))⁻¹ * y x := by
  simp [radialZ,field,y]
  poly_close

theorem radialY_field (a p : ℝ) (x : Atlas.X) :
    radialY x (field a p x) = -(1 + p^2 * cap a (W x))⁻¹ * z x := by
  simp [radialY,field,z]
  poly_close

theorem alpha_left (a p : ℝ) (x : Atlas.X) : alpha a p x (leftGen x) = m x := by
  simp [alpha,radialZ,m,dotProduct,Fin.sum_univ_succ]
  poly_close

theorem alpha_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    alpha a p q.val (field a p q.val) = 1 := by
  rw [alpha,one_sub_z,radialZ_field,dotProduct_comm,dot_K]
  have h := quotient_mul_W ha q.val
  unfold W at h
  have hd := velocity_rate_pos a p q.val
  field_simp
  unfold W
  linear_combination p^2 * h

theorem smooth_alpha {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => alpha a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X =>
      quotient a (1-z r.2.1^2)) :=
    (quotient_smooth ha n).comp (f := fun r : ℝ × Atlas.X × Atlas.X =>
      1-z r.2.1^2) (by unfold z; fun_prop)
  simp [alpha,dotProduct,Fin.sum_univ_succ]
  unfold y radialZ
  fun_prop

theorem dir_z (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => z (x + s • u)) (2*radialZ x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply ((((h 1).fun_mul (h 3)).fun_sub ((h 0).fun_mul (h 2))).const_mul 2).congr_deriv
  unfold radialZ
  poly_close

theorem dir_y (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => y (x + s • u)) (2*radialY x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply ((((h 2).fun_mul (h 3)).fun_add ((h 0).fun_mul (h 1))).const_mul 2).congr_deriv
  unfold radialY
  poly_close

theorem dir_K (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => Hopf.generator (x + s • u) ⬝ᵥ v)
      (Hopf.generator u ⬝ᵥ v) 0 := by
  have he (s : ℝ) : Hopf.generator (x + s • u) = Hopf.generator x + s • Hopf.generator u := by
    funext i
    fin_cases i <;> simp <;> poly_close
  simp_rw [he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (Hopf.generator u ⬝ᵥ v)).const_add
      (Hopf.generator x ⬝ᵥ v)

theorem dir_radialZ (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => radialZ (x + s • u) v) (radialZ u v) 0 := by
  have he (s : ℝ) : radialZ (x + s • u) v = radialZ x v + s * radialZ u v := by
    simp [radialZ]
    poly_close
  simp_rw [he]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (radialZ u v)).const_add (radialZ x v)

theorem dir_alpha {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    deriv (fun s : ℝ => alpha a p (x + s • u) v) 0 =
      Hopf.generator u ⬝ᵥ v + p^2 * (deriv (quotient a) (1-z x^2) *
      (-2*z x*(2*radialZ x u))*y x*radialZ x v + quotient a (1-z x^2) *
      (2*radialY x u*radialZ x v+y x*radialZ u v)) := by
  have hz := ((dir_z x u).fun_pow 2).const_sub 1
  have hq := ((quotient_smooth ha 1).differentiable (by simp)
    (1-z (x+(0:ℝ) • u)^2)).hasDerivAt.comp 0 hz
  have hd := (dir_K x u v).fun_add
    (((hq.const_mul (p^2)).fun_mul (dir_y x u)).fun_mul (dir_radialZ x u v))
  apply HasDerivAt.deriv
  apply hd.congr_deriv
  simp
  poly_close

theorem dAlpha_formula {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    dAlpha a p x u v =
      2 * (Hopf.generator u ⬝ᵥ v + p^2 * quotient a (1-z x^2) *
        (radialY x u * radialZ x v - radialY x v * radialZ x u)) := by
  have hk : Hopf.generator v ⬝ᵥ u = -(Hopf.generator u ⬝ᵥ v) := by
    simp [dotProduct,Fin.sum_univ_succ]
    poly_close
  have hr : radialZ v u = radialZ u v := by unfold radialZ; poly_close
  rw [dAlpha,dir_alpha ha,dir_alpha ha,hk,hr]
  poly_close

theorem radial_energy (q : Label) (v : Atlas.X) :
    z q.val * radialZ q.val v + y q.val * radialY q.val v + m q.val * radialM q.val v =
      q.val ⬝ᵥ v := by
  calc
    _ = (∑ i, q.val i ^ 2) * (q.val ⬝ᵥ v) := by
      simp [z,y,m,radialZ,radialY,radialM,dotProduct,Fin.sum_univ_succ]
      poly_close
    _ = _ := by rw [q.property,one_mul]

theorem generator_field (a p : ℝ) (x v : Atlas.X) :
    Hopf.generator (field a p x) ⬝ᵥ v =
      -(1 + p^2 * cap a (W x))⁻¹ *
        (x ⬝ᵥ v + p^2 * m x * quotient a (W x) * radialM x v) := by
  simp [field,radialM,dotProduct,Fin.sum_univ_succ]
  poly_close

/-- The velocity annihilates the derivative of the 1-form on tangent vectors. -/
theorem dAlpha_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label)
    (v : Atlas.X) (hv : q.val ⬝ᵥ v = 0) :
    dAlpha a p q.val (field a p q.val) v = 0 := by
  rw [dAlpha_formula ha,one_sub_z,radialY_field,radialZ_field,generator_field,hv]
  have h := radial_energy q v
  rw [hv] at h
  linear_combination -2*(1+p^2*cap a (W q.val))⁻¹*p^2*quotient a (W q.val) * h

theorem flow_deriv_at {a : ℝ} (ha : 0 < a) (p t : ℝ) (q : Label) :
    HasDerivAt (fun s => (flow a p s q).val) (field a p (flow a p t q).val) t := by
  have hd : HasDerivAt (fun s => (flow a p s (flow a p t q)).val)
      (field a p (flow a p t q).val) (t-t) := by
    rw [sub_self]
    exact flow_deriv ha p _
  have he := hd.scomp t (h := fun s => s - t) ((hasDerivAt_id' t).sub_const t)
  rw [one_smul] at he
  apply he.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by
    simp only [Function.comp_apply, ← flow_add ha, sub_add_cancel]

/-! The transverse covector vanishes on the flow direction, including at the poles. -/
def beta (a p : ℝ) (x u : Atlas.X) : ℝ :=
  Gauge9.generatorJ x ⬝ᵥ u - p^2 * quotient a (1-z x^2) * m x * radialZ x u

theorem beta_field (a p : ℝ) (q : Label) :
    beta a p q.val (field a p q.val) = 0 := by
  rw [beta,one_sub_z,radialZ_field,dotProduct_comm,dot_J]
  ring

/-! Radial duality on the actual perturbed cylinder. Pulling the chart
    velocities back by the inverse parametrization gives (1,0) and (0,X).
    The radial correction can also be made without assuming any background
    metric, by using the intrinsic covector dt on the regular set. -/
open Return7 Kernel9 Atlas Hopf.AngularCharts Filter Topology

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

abbrev coords := OrbitCoordinates.of_injective (angular ha p hf hi).injective

theorem core_charts : (coords ha p hf hi).CoreCharts := (angular ha p hf hi).coreCharts

theorem regular_charts : (coords ha p hf hi).RegularCharts := regular_atlas ha p hf hi

theorem readT {t : ℝ} (ht : regular t) (q : Label) :
    pull A t q ((cylinder ha p hf hi).T t q) = (1,0) :=
  (along_path hf hi (τ:=id) (σ:=fun _ => q)
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)) ht rfl rfl).2

theorem readX {t : ℝ} (ht : regular t) (q : Label) :
    pull A t q ((cylinder ha p hf hi).X t q) = (0,field a p q.val) :=
  (along_path hf hi (τ:=fun _ => t) (σ:=fun s => flow a p s q)
    ((hasDerivAt_const (0:ℝ) t).prodMk (flow_deriv ha p q)) ht rfl (start _ _ _)).2

theorem read_pair {t : ℝ} (ht : regular t) (q : Label) (u v : ℝ) :
    pull A t q (u • (cylinder ha p hf hi).T t q + v • (cylinder ha p hf hi).X t q) =
    (u,v • field a p q.val) := by
  rw [map_add,map_smul,map_smul,readT ha p hf hi ht,readX ha p hf hi ht]
  ext <;> simp

theorem radial_read {t : ℝ} (ht : regular t) (q : Label) (u : Atlas.X) :
    form .radial ((cylinder ha p hf hi).chart t q) ((cylinder ha p hf hi).point t q) u =
      (pull A t q u).1 := by
  let b := cylinder ha p hf hi
  let c := b.chart t q
  let x := b.point t q
  have hw : Atlas.w x ≠ 0 := (angular ha p hf hi).nonzero (q := q) ht (.refl _ _)
  have hD := ((Hopf.coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt.fst
  have hI := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt.fst
  exact DFunLike.congr_fun (hD.unique hI) u

/-- The tensor dt² itself is needed only on the regular set. The cutoff
    multiplying it below is identically zero near both cores. -/
def radialSq : Tensor := pair .radial .radial (fun _ _ => 1)

theorem radialSq_dual : Return7.Dual (cylinder ha p hf hi) radialSq := by
  constructor <;> intro t q ht <;> unfold Cylinder.pull radialSq <;>
    simp only [eval_pair,radial_read ha p hf hi ht] <;>
    simp only [readT ha p hf hi ht,readX ha p hf hi ht,mul_one,mul_zero]
  exact value_selected (fun _ _ => 1) ht (A t q)

end Twisted.Glide

namespace Twisted.Glide
open Return7 Kernel9 Atlas Hopf.AngularCharts Filter Topology

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

/-- Only local regularity away from the cores is necessary for the
    auxiliary tensor. The gain is that no metric realization is required. -/
theorem radialSq_smooth {n : ℕ} {x : Atlas.X} {U : Atlas.X → Atlas.X}
    (hu : ContDiffAt ℝ n U x) (hw : Atlas.w x ≠ 0) (c : Chart) (j : I4) :
    ContDiffAt ℝ n (fun y => dualRow radialSq c y (U y) j) x := by
  unfold dualRow
  apply ContDiffAt.sum
  intro i _
  have hei : ContDiff ℝ n (fun z : Atlas.X => z i) := by fun_prop
  have hc : SmoothField (fun _ _ => 1) := ⟨fun _ => 1,fun _ => contDiff_const,fun _ _ => rfl⟩
  exact (contDiffAt_infty.mp (pair_smooth_regular .radial .radial hc c hw i j) n).mul
    (hei.contDiffAt.comp x hu)

theorem radialSq_variation {v : FieldOnCylinder} (hv : SmoothField v) (hs : InteriorSupport v) :
    Variation ((coords ha p hf hi).square radialSq OrbitPoint.T v) := by
  let r := coords ha p hf hi
  refine ⟨?_, r.square_symm _ _ _,r.square_compatible
    (pair_compatible _ _ _) _ (fun _ _ => rfl) _⟩
  intro c i j n
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : r.read c x = none
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [r.square_zero (core_charts ha p hf hi) radialSq OrbitPoint.T hs c x hx]
      with y hy
    exact hy i j
  have hw : Atlas.w x ≠ 0 := fun h => hx ((angular ha p hf hi).radialCharts.none.mpr h)
  obtain ⟨u,hr,hu⟩ := regular_charts ha p hf hi c x hx
  obtain ⟨f,hf',he⟩ := hv
  have h₁ := (hf' n).contDiffAt.comp x ((hu n).1.prodMk (hu n).2.1)
  have h₂ := radialSq_smooth (hu n).2.2.1 hw c
  apply ((h₁.mul (h₂ i)).mul (h₂ j)).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [OrbitCoordinates.square,hy,Function.comp_apply,he]

end Twisted.Glide

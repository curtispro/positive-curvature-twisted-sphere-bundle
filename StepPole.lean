import StepKernel

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! Real pole tensors from spin frequencies three and five (Section 8).

In an oriented normal frame (ν,Jν) and tangent frame (v,e), a jet has
two symmetric, trace-free rows. The normal and tangent frames turn at
speeds one and two. Four evaluations of the diagonal recover all entries.
The calculations are valid on any spin fiber with this action. -/
namespace Twisted.Pole

abbrev Pair := Fin 2 → ℝ
abbrev Tensor := Pair →ₗ[ℝ] Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ

def axis : Pair := ![1,0]
def perp : Pair := ![0,1]

/-- Columns are the new ordered frame in old coordinates. -/
def rotate (u : ℝ) (x : Pair) : Pair :=
  ![Real.cos u*x 0 + Real.sin u*x 1, -Real.sin u*x 0 + Real.cos u*x 1]

theorem rotate_add (u v : ℝ) (x : Pair) :
    rotate u (rotate v x) = rotate (u+v) x := by
  funext i
  fin_cases i <;> simp [rotate, Real.cos_add, Real.sin_add] <;> poly_close

theorem rotate_zero (x : Pair) : rotate 0 x = x := by
  funext i
  fin_cases i <;> simp [rotate]

structure Modes where
  c3 : ℝ
  s3 : ℝ
  c5 : ℝ
  s5 : ℝ

def Modes.series (m : Modes) (u : ℝ) :=
  m.c3 * Real.cos (3*u) + m.s3 * Real.sin (3*u) +
  m.c5 * Real.cos (5*u) + m.s5 * Real.sin (5*u)

@[ext] structure Jet where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

def Modes.jet (m : Modes) : Jet :=
  ⟨m.c3 + m.c5, -m.s3 - m.s5, m.s3 - m.s5, m.c3 - m.c5⟩

def Jet.eval (H : Jet) (n x y : Pair) : ℝ :=
  (n 0*H.A + n 1*H.C)*(x 0*y 0 - x 1*y 1) +
  (n 0*H.B + n 1*H.D)*(x 0*y 1 + x 1*y 0)

/-- A linear normal covector taking values in tangent bilinear forms. -/
def Jet.tensor (H : Jet) : Tensor :=
  let p : Fin 2 → Pair →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let row (a b : ℝ) := (p 0).smulRight a + (p 1).smulRight b
  (row H.A H.C).smulRight ((p 0).smulRight (p 0) - (p 1).smulRight (p 1)) +
  (row H.B H.D).smulRight ((p 0).smulRight (p 1) + (p 1).smulRight (p 0))

theorem Jet.tensor_eval (H : Jet) (n x y : Pair) : H.tensor n x y = H.eval n x y := rfl

def TraceFreeSymm (T : Tensor) : Prop :=
  (∀ n x y, T n x y = T n y x) ∧ (∀ n, T n axis axis + T n perp perp = 0)

theorem Jet.traceFreeSymm (H : Jet) : TraceFreeSymm H.tensor := by
  constructor
  · intro n x y
    simp only [tensor_eval, eval]
    poly_close
  · intro n
    simp [tensor_eval, eval, axis, perp]
    poly_close

theorem Jet.entries (H : Jet) :
    H.tensor axis axis axis = H.A ∧ H.tensor axis axis perp = H.B ∧
    H.tensor perp axis axis = H.C ∧ H.tensor perp axis perp = H.D := by
  simp [tensor_eval, eval, axis, perp]

/-- The diagonal observation of an arbitrary trilinear tensor. -/
def observe (T : Tensor) (u : ℝ) : ℝ :=
  T (rotate u axis) (rotate (2*u) axis) (rotate (2*u) axis)

theorem Jet.observe_eq (H : Jet) (u : ℝ) :
    observe H.tensor u =
      (H.A*Real.cos u - H.C*Real.sin u) * Real.cos (4*u) -
      (H.B*Real.cos u - H.D*Real.sin u) * Real.sin (4*u) := by
  have hc : Real.cos (4*u) = Real.cos (2*u)*Real.cos (2*u) -
      Real.sin (2*u)*Real.sin (2*u) := by
    rw [show 4*u = 2*u + 2*u by poly_close, Real.cos_add]
  have hs : Real.sin (4*u) = Real.sin (2*u)*Real.cos (2*u) +
      Real.cos (2*u)*Real.sin (2*u) := by
    rw [show 4*u = 2*u + 2*u by poly_close, Real.sin_add]
  simp [observe, tensor_eval, eval, rotate, axis, hc, hs]
  poly_close

theorem Modes.observe_jet (m : Modes) (u : ℝ) : observe m.jet.tensor u = m.series u := by
  rw [Jet.observe_eq]
  unfold series
  rw [show 3*u = 4*u - u by poly_close, show 5*u = 4*u + u by poly_close,
    Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  simp only [jet]
  poly_close

/-- The frame change acts on all three arguments, at speeds one, two, two. -/
def Jet.reframe (H : Jet) (u : ℝ) : Jet :=
  ⟨H.eval (rotate u axis) (rotate (2*u) axis) (rotate (2*u) axis),
   H.eval (rotate u axis) (rotate (2*u) axis) (rotate (2*u) perp),
   H.eval (rotate u perp) (rotate (2*u) axis) (rotate (2*u) axis),
   H.eval (rotate u perp) (rotate (2*u) axis) (rotate (2*u) perp)⟩

theorem Jet.reframe_eval (H : Jet) (u : ℝ) (n x y : Pair) :
    (H.reframe u).tensor n x y =
      H.tensor (rotate u n) (rotate (2*u) x) (rotate (2*u) y) := by
  simp [tensor_eval, eval, reframe, rotate, axis, perp]
  poly_close

theorem Jet.reframe_observe (H : Jet) (u t : ℝ) :
    observe (H.reframe u).tensor t = observe H.tensor (u+t) := by
  simp only [observe, reframe_eval, rotate_add, mul_add]

/-- Four samples suffice. The sums and differences at ±π/8 select the
two off-diagonal entries without any derivative extraction. -/
def recover (F : ℝ → ℝ) : Jet :=
  ⟨F 0,
   (F (-(Real.pi/8)) - F (Real.pi/8)) / (2 * Real.cos (Real.pi/8)),
   -F (Real.pi/2),
   (F (-(Real.pi/8)) + F (Real.pi/8)) / (2 * Real.sin (Real.pi/8))⟩

theorem recover_observe (H : Jet) : recover (observe H.tensor) = H := by
  have hs : 0 < Real.sin (Real.pi/8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi/8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  ext <;> simp only [recover, Jet.observe_eq, Real.cos_zero, Real.sin_zero, mul_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_two_pi, Real.sin_two_pi,
    Real.cos_neg, Real.sin_neg,
    show 4*(Real.pi/8) = Real.pi/2 by poly_close,
    show 4*(Real.pi/2) = 2*Real.pi by poly_close,
    show 4*(-(Real.pi/8)) = -(Real.pi/2) by poly_close] <;> field_simp <;> poly_close

theorem recover_eq {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) :
    recover F = m.jet := by
  rw [show F = observe m.jet.tensor from funext (fun u =>
    (h u).trans (m.observe_jet u).symm), recover_observe]

theorem recover_shift {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) (u : ℝ) :
    recover (fun t => F (u+t)) = (recover F).reframe u := by
  have he : (fun t => F (u+t)) = observe ((recover F).reframe u).tensor := by
    funext t
    rw [Jet.reframe_observe, recover_eq h, m.observe_jet, h]
  rw [he, recover_observe]

def Modes.slope (m : Modes) (u : ℝ) : ℝ :=
  3 * (m.s3 * Real.cos (3*u) - m.c3 * Real.sin (3*u)) +
  5 * (m.s5 * Real.cos (5*u) - m.c5 * Real.sin (5*u))

theorem Modes.series_derivative (m : Modes) (u : ℝ) :
    HasDerivAt m.series (m.slope u) u := by
  have d₃ := (hasDerivAt_id' u).const_mul 3
  have d₅ := (hasDerivAt_id' u).const_mul 5
  have h := ((((d₃.cos.const_mul m.c3).fun_add (d₃.sin.const_mul m.s3)).fun_add
    (d₅.cos.const_mul m.c5)).fun_add (d₅.sin.const_mul m.s5))
  exact h.congr_deriv (by unfold slope; poly_close)

/-- At the quarter turn, the value is −C. The infinitesimal rotation
contributes −C − 4B, recovering the mixed tangent entry. -/
theorem recover_mixed {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) :
    (recover F).B = (F (Real.pi/2) - deriv F 0) / 4 := by
  have hC : F (Real.pi/2) = -m.jet.C :=
    neg_eq_iff_eq_neg.mp (congrArg Jet.C (recover_eq h))
  rw [recover_eq h, hC, funext h, (m.series_derivative 0).deriv]
  simp [Modes.jet, Modes.slope]
  poly_close

/-- A Fourier law on a single real spin orbit. -/
def HasModes (F : ℝ → ℝ) : Prop :=
  ∃ m : Modes, ∀ u, F u = m.series u

theorem HasModes.add {F G : ℝ → ℝ} (hF : HasModes F) (hG : HasModes G) :
    HasModes (fun t => F t + G t) := by
  obtain ⟨m,hm⟩ := hF
  obtain ⟨n,hn⟩ := hG
  refine ⟨⟨m.c3+n.c3,m.s3+n.s3,m.c5+n.c5,m.s5+n.s5⟩,fun u => ?_⟩
  simp only [hm, hn, Modes.series]
  poly_close

theorem HasModes.smul {F : ℝ → ℝ} (hF : HasModes F) (a : ℝ) :
    HasModes (fun t => a * F t) := by
  obtain ⟨m,hm⟩ := hF
  refine ⟨⟨a*m.c3,a*m.s3,a*m.c5,a*m.s5⟩,fun u => ?_⟩
  simp only [hm, Modes.series]
  poly_close

section Spin
variable {Q : Type*} (spin : ℝ → Q → Q) (F : Q → ℝ)

def spinTensor (q : Q) : Tensor := (recover (fun t => F (spin t q))).tensor

def Qi (q : Q) := F (spin (Real.pi/2) q)

def generator (q : Q) := deriv (fun t => F (spin t q)) 0

theorem spinTensor_trace (q : Q) : TraceFreeSymm (spinTensor spin F q) :=
  Jet.traceFreeSymm _

theorem spinTensor_value (hzero : ∀ q, spin 0 q = q) (q : Q) :
    spinTensor spin F q axis axis axis = F q := by
  unfold spinTensor
  rw [(Jet.entries _).1]
  change F (spin 0 q) = F q
  rw [hzero]

theorem spinTensor_mixed (q : Q) (h : HasModes (fun t => F (spin t q))) :
    spinTensor spin F q axis axis perp = (Qi spin F q - generator spin F q) / 4 := by
  obtain ⟨m,hm⟩ := h
  unfold spinTensor
  rw [(Jet.entries _).2.1]
  exact recover_mixed (F := fun t => F (spin t q)) hm

/-- Moving the initial spin frame by u gives the pullback on all three
arguments. This proves independence of the chosen initial frame on an orbit. -/
theorem spinTensor_equivariant (hadd : ∀ t u q, spin t (spin u q) = spin (t+u) q)
    (q : Q) (h : HasModes (fun t => F (spin t q))) (u : ℝ) (n x y : Pair) :
    spinTensor spin F (spin u q) n x y =
      spinTensor spin F q (rotate u n) (rotate (2*u) x) (rotate (2*u) y) := by
  obtain ⟨m,hm⟩ := h
  have he : (fun t => F (spin t (spin u q))) = fun t => F (spin (u+t) q) := by
    funext t
    rw [hadd, add_comm t u]
  unfold spinTensor
  rw [he, recover_shift (F := fun t => F (spin t q)) hm, Jet.reframe_eval]

end Spin

section Smooth
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 600000

abbrev Covector := Pair →L[ℝ] ℝ
abbrev Bilinear := Pair →L[ℝ] Covector
abbrev CTensor := Pair →L[ℝ] Bilinear

-- Cache the canonical instances for the nested operator spaces.
scoped instance covectorNorm : NormedAddCommGroup Covector := inferInstance
scoped instance covectorSpace : NormedSpace ℝ Covector := inferInstance
scoped instance bilinearNorm : NormedAddCommGroup Bilinear := inferInstance
scoped instance bilinearSpace : NormedSpace ℝ Bilinear := inferInstance
scoped instance tensorNorm : NormedAddCommGroup CTensor := inferInstance
scoped instance tensorSpace : NormedSpace ℝ CTensor := inferInstance

private def liftBilinear : (Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ) →ₗ[ℝ] Bilinear where
  toFun B := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Pair) (F' := Covector)
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Pair) (F' := ℝ)).toLinearMap.comp B)
  map_add' := by intro B C; ext; rfl
  map_smul' := by intro r B; ext; rfl

/-- The same tensor with the norm topology of continuous multilinear maps. -/
def asContinuous (T : Tensor) : CTensor :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Pair) (F' := Bilinear) (liftBilinear.comp T)

theorem asContinuous_apply (T : Tensor) (n x y : Pair) :
    asContinuous T n x y = T n x y := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  {k : WithTop ℕ∞}

theorem recover_smooth {F : E → ℝ → ℝ} (hf : ∀ u, ContDiffOn ℝ k (fun p => F p u) s) :
    ContDiffOn ℝ k (fun p => asContinuous (recover (F p)).tensor) s := by
  apply contDiffOn_clm_apply.mpr
  intro n
  apply contDiffOn_clm_apply.mpr
  intro x
  apply contDiffOn_clm_apply.mpr
  intro y
  simp only [asContinuous_apply, Jet.tensor_eval, Jet.eval, recover]
  fun_prop

end Smooth

/-! Application to finite sums of characters and the second pole. -/

theorem HasModes.reverse {F : ℝ → ℝ} (h : HasModes F) :
    HasModes (fun t => F (-t)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨⟨m.c3,-m.s3,m.c5,-m.s5⟩,fun u => ?_⟩
  simp only [hm, Modes.series, mul_neg, Real.cos_neg, Real.sin_neg]
  poly_close

theorem HasModes.sub {F G : ℝ → ℝ} (hF : HasModes F) (hG : HasModes G) :
    HasModes (fun t => F t - G t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add (hG.smul (-1))

theorem HasModes.antiperiodic {F : ℝ → ℝ} (h : HasModes F) :
    Function.Antiperiodic F Real.pi := by
  obtain ⟨m,hm⟩ := h
  intro t
  rw [hm, hm]
  simp only [Modes.series,
    show 3*(t+Real.pi) = 3*t + Real.pi + Real.pi + Real.pi by poly_close,
    show 5*(t+Real.pi) = 5*t + Real.pi + Real.pi + Real.pi + Real.pi + Real.pi by poly_close,
    Real.cos_add_pi, Real.sin_add_pi]
  poly_close

theorem HasModes.complex_term {F : ℝ → ℂ} {r : ℝ} (a : ℂ)
    (hr : r = 3 ∨ r = -3 ∨ r = 5 ∨ r = -5)
    (hf : ∀ t : ℝ, F t = Complex.exp (↑(r*t) * Complex.I) * a) :
    HasModes (fun t => (F t).re) := by
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨⟨a.re,-a.im,0,0⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    poly_close
  · refine ⟨⟨a.re,a.im,0,0⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.sin_neg]
    poly_close
  · refine ⟨⟨0,0,a.re,-a.im⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    poly_close
  · refine ⟨⟨0,0,a.re,a.im⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.sin_neg]
    poly_close

theorem HasModes.sum_re {ι : Type*} (terms : List ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ terms, HasModes (fun t => (f i t).re)) :
    HasModes (fun t => (terms.map (fun i => f i t)).sum.re) := by
  induction terms with
  | nil =>
    refine ⟨⟨0,0,0,0⟩,fun t => ?_⟩
    simp [Modes.series]
  | cons i terms ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    exact (h i (by simp)).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem HasModes.quarter_difference {Q : Type*} {spin : ℝ → Q → Q}
    {quarter : Q → Q} {F : Q → ℝ}
    (hrev : ∀ t q, quarter (spin t q) = spin (-t) (quarter q))
    (h : ∀ q, HasModes (fun t => F (spin t q))) (q : Q) :
    HasModes (fun t => (F (quarter (spin t q)) - F (spin t q)) / Real.sqrt 2) := by
  simp only [hrev, div_eq_inv_mul]
  exact ((h (quarter q)).reverse.sub (h q)).smul _

/-- A certificate for a list of terms with varying signed spin frequencies.
A constant complex phase can be absorbed into the amplitude of each term. -/
theorem HasModes.characters {ι : Type*} (terms : List ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ terms, ∃ r : ℝ, (r = 3 ∨ r = -3 ∨ r = 5 ∨ r = -5) ∧
      ∃ a : ℂ, ∀ t : ℝ, f i t = Complex.exp (↑(r*t) * Complex.I) * a) :
    HasModes (fun t => (terms.map (fun i => f i t)).sum.re) := by
  apply HasModes.sum_re
  intro i hi
  obtain ⟨r,hr,a,ha⟩ := h i hi
  exact HasModes.complex_term (F := f i) a hr ha

section Ambient
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 600000

/-- Smoothness in ambient quaternion coordinates gives a smooth extension
of the recovered tensor to all four real coordinates. -/
theorem spinTensor_ambient {spin : ℝ → Label → Label} {F : Label → ℝ}
    {rot : ℝ → Atlas.X → Atlas.X}
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => rot z.1 z.2))
    (he : ∀ u q, (spin u q).val = rot u q.val)
    (hf : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = F q) :
    ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (spinTensor spin F q) := by
  obtain ⟨f,hf,hq⟩ := hf
  refine ⟨fun x => asContinuous (recover (fun t => f (rot t x))).tensor, ?_, ?_⟩
  · apply contDiffOn_univ.mp
    apply recover_smooth (F := fun x t => f (rot t x))
    intro t
    exact (hf.comp (hs.comp (contDiff_const.prodMk contDiff_id))).contDiffOn
  · intro q
    have ho : (fun t => f (rot t q.val)) = fun t => F (spin t q) := by
      funext t
      rw [← he, hq]
    change asContinuous (recover (fun t => f (rot t q.val))).tensor = _
    rw [ho]
    rfl

end Ambient
end Twisted.Pole

/-! Section 8. The two real pole tensors before the right pole is pulled
back to common labels. Both use the same spin-I coordinate convention. -/
namespace Twisted.End8
open Pole Interpolation

def tensorMinus : Label → Pole.Tensor := spinTensor spinI minus
def tensorPlus : Label → Pole.Tensor := spinTensor spinI plus

/-- Mixed tangent entries in the normal direction ν at the individual poles. -/
def Hm (q : Label) : ℝ := tensorMinus q axis axis perp
def Hp (q : Label) : ℝ := tensorPlus q axis axis perp

theorem tensorMinus_trace (q : Label) : TraceFreeSymm (tensorMinus q) :=
  spinTensor_trace spinI minus q

theorem tensorPlus_trace (q : Label) : TraceFreeSymm (tensorPlus q) :=
  spinTensor_trace spinI plus q

theorem tensorMinus_value (q : Label) : tensorMinus q axis axis axis = minus q :=
  spinTensor_value spinI minus spinI_zero q

theorem tensorPlus_value (q : Label) : tensorPlus q axis axis axis = plus q :=
  spinTensor_value spinI plus spinI_zero q

theorem tensorMinus_smooth :
    ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (tensorMinus q) :=
  spinTensor_ambient (spin := spinI) (rot := rotateI) rotateI_smooth
    (fun _ _ => rfl) minus_smooth

theorem tensorPlus_smooth :
    ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (tensorPlus q) :=
  spinTensor_ambient (spin := spinI) (rot := rotateI) rotateI_smooth
    (fun _ _ => rfl) plus_smooth

private theorem component_smooth {T : Label → Pole.Tensor}
    (h : ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (T q)) (n x y : Pair) :
    ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = T q n x y := by
  obtain ⟨H,hH,he⟩ := h
  refine ⟨fun z => H z n x y, ((hH.clm_apply contDiff_const).clm_apply
    contDiff_const).clm_apply contDiff_const, ?_⟩
  intro q
  exact congrArg (fun t : CTensor => t n x y) (he q)

theorem Hm_smooth :
    ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = Hm q :=
  component_smooth tensorMinus_smooth axis axis perp

theorem Hp_smooth :
    ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = Hp q :=
  component_smooth tensorPlus_smooth axis axis perp

private theorem allowed_frequency {t : Term} (ht : t ∈ terms) :
    (t.r : ℝ) = 3 ∨ (t.r : ℝ) = -3 ∨ (t.r : ℝ) = 5 ∨ (t.r : ℝ) = -5 := by
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem F_real_modes (ℓ : ℕ) (q : Label) :
    HasModes (fun u => (F ℓ (spinI u q)).re) := by
  refine HasModes.characters terms (fun t u => weighted ℓ t (spinI u q).val) ?_
  intro t ht
  exact ⟨t.r, allowed_frequency ht, weighted ℓ t q.val, fun u => weighted_spinI ℓ ht u q⟩

theorem minus_modes (q : Label) : HasModes (fun t => minus (spinI t q)) := by
  simp only [minus, Complex.add_re]
  exact (F_real_modes 3 q).add (F_real_modes 1 q)

theorem plus_modes (q : Label) : HasModes (fun t => plus (spinI t q)) :=
  HasModes.quarter_difference quarter_spinI minus_modes q

theorem Hm_eq (q : Label) :
    Hm q = (minus (spinI (Real.pi/2) q) - along spinI minus q) / 4 :=
  spinTensor_mixed spinI minus q (minus_modes q)

theorem Hp_eq (q : Label) :
    Hp q = (plus (spinI (Real.pi/2) q) - along spinI plus q) / 4 :=
  spinTensor_mixed spinI plus q (plus_modes q)

theorem tensorMinus_equivariant (u : ℝ) (q : Label) (n x y : Pair) :
    tensorMinus (spinI u q) n x y =
      tensorMinus q (rotate u n) (rotate (2*u) x) (rotate (2*u) y) :=
  spinTensor_equivariant spinI minus (fun s t p => (spinI_add s t p).symm)
    q (minus_modes q) u n x y

theorem tensorPlus_equivariant (u : ℝ) (q : Label) (n x y : Pair) :
    tensorPlus (spinI u q) n x y =
      tensorPlus q (rotate u n) (rotate (2*u) x) (rotate (2*u) y) :=
  spinTensor_equivariant spinI plus (fun s t p => (spinI_add s t p).symm)
    q (plus_modes q) u n x y

private theorem odd_of_modes {G : Label → ℝ}
    (h : ∀ q, HasModes (fun u => G (spinI u q)))
    (q r : Label) (hr : r.val = -q.val) : G r = -G q := by
  have he : r = Hopf.spin Real.pi q := Subtype.ext (hr.trans (Hopf.spin_half q).symm)
  have hh := (h q).antiperiodic 0
  simpa only [zero_add, spinI_zero, spinI_half, he] using hh

theorem minus_odd (q r : Label) (hr : r.val = -q.val) : minus r = -minus q :=
  odd_of_modes minus_modes q r hr

theorem plus_odd (q r : Label) (hr : r.val = -q.val) : plus r = -plus q :=
  odd_of_modes plus_modes q r hr

end Twisted.End8

/-!
# Circular polarization of the two normal tilt blocks

The circle jet is specified by KY₁ = Y₂ and KY₂ = −Y₁. No relation
between the numerical values of Y₁ and Y₂ is needed. The time derivatives
in the two fundamental-form terms are ordinary derivatives. The curvature
entries are evaluated from the cyclic formulas of Section 3.
-/

namespace Twisted.PolarCalculation

open Radial Radial.Scaled Filter Topology

def reflected (t : ℝ) : ℝ := Real.pi - t

theorem reflected_regular {t : ℝ} (ht : regular t) : regular (reflected t) :=
  ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

@[simp] theorem reflect_twice (t : ℝ) : reflected (reflected t) = t := sub_sub_cancel _ _

private theorem closed {t : ℝ} (ht : regular t) : t ∈ Set.uIcc (0:ℝ) Real.pi :=
  Set.Icc_subset_uIcc ⟨ht.1.le,ht.2.le⟩

private theorem refl_x {t : ℝ} (ht : regular t) :
    radialMap (reflected t) = 1 - radialMap t := radial_reflection (closed ht)

private theorem ref_deriv (t : ℝ) : HasDerivAt reflected (-1) t := by
  simpa [reflected] using (hasDerivAt_id' t).const_sub Real.pi

private theorem regular_near {t : ℝ} (ht : regular t) : ∀ᶠ y in 𝓝 t, regular y :=
  isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo 0 Real.pi from ht)

/-- The two positive lengths and the exact W prescribed in Section 6. -/
def f₁ (t : ℝ) := Real.sqrt (a (radialMap t))
def f₂ (t : ℝ) := f₁ (reflected t)
def targetW : ℝ → ℝ := profile ∘ radialMap

theorem f₁_sq {t : ℝ} (ht : regular t) : f₁ t ^ 2 = a (radialMap t) := by
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  exact Real.sq_sqrt (by unfold a U; positivity)

theorem f₁_pos {t : ℝ} (ht : regular t) : 0 < f₁ t := by
  have hx := (radial_interior ht).1
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  unfold f₁ a U
  positivity

theorem f₂_pos {t : ℝ} (ht : regular t) : 0 < f₂ t := f₁_pos (reflected_regular ht)

theorem f₂_sq {t : ℝ} (ht : regular t) : f₂ t ^ 2 = b (radialMap t) := by
  unfold f₂
  rw [f₁_sq (reflected_regular ht), refl_x ht]
  simp only [a,b,U,V,F,G,P,s,sub_sub_cancel]
  poly_close

theorem f₁_orbit {t : ℝ} (ht : regular t) :
    f₁ t ^ 2 = 1 - Real.cos (t/2)^4 / (1 + Real.sin t ^ 2/2) :=
  (f₁_sq ht).trans (orbit_a t (closed ht))

theorem f₂_orbit {t : ℝ} (ht : regular t) :
    f₂ t ^ 2 = 1 - Real.sin (t/2)^4 / (1 + Real.sin t ^ 2/2) := by
  rw [f₂_sq ht, orbit_b t (closed ht), orbit_a (Real.pi-t) (closed (reflected_regular ht)),
    sub_div, Real.cos_pi_div_two_sub, Real.sin_pi_sub]

theorem W_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt targetW (dot profile (radialMap t)) t :=
  dot_radial (closed ht) (by unfold profile; fun_prop)

theorem W_second {t : ℝ} (ht : regular t) :
    HasDerivAt (deriv targetW) (dot (dot profile) (radialMap t)) t := by
  have hd : DifferentiableAt ℝ (dot profile) (radialMap t) := by
    rw [show dot profile = fun y => r y / 10 from funext first_profile]
    unfold r
    fun_prop
  apply (dot_radial (closed ht) hd).congr_of_eventuallyEq
  filter_upwards [regular_near ht] with y hy using (W_derivative hy).deriv

private theorem a_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ a (radialMap t) := by
  have hP := (pos (radial_interior ht)).2.2.2.1
  unfold a
  apply DifferentiableAt.div
  · unfold U F; fun_prop
  · unfold P s; fun_prop
  · exact hP.ne'

private theorem b_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ b (radialMap t) := by
  have hP := (pos (radial_interior ht)).2.2.2.1
  unfold b
  apply DifferentiableAt.div
  · unfold V G; fun_prop
  · unfold P s; fun_prop
  · exact hP.ne'

private theorem p_diff {t : ℝ} (ht : regular t) :
    DifferentiableAt ℝ p₁ (radialMap t) := by
  have hx := (radial_interior ht).1
  obtain ⟨_,hF,_,hP,_⟩ := pos (radial_interior ht)
  unfold p₁
  apply DifferentiableAt.div
  · unfold p s; fun_prop
  · unfold F P s; fun_prop
  · positivity

theorem f₁_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt f₁ (p₁ (radialMap t) * f₁ t) t := by
  have ha : 0 < a (radialMap t) := (f₁_sq ht) ▸ sq_pos_of_pos (f₁_pos ht)
  have hd := (dot_radial (closed ht) (a_diff ht)).sqrt ha.ne'
  apply hd.congr_deriv
  change dot a (radialMap t) / (2 * f₁ t) = _
  rw [p₁_identity _ (radial_interior ht), ← f₁_sq ht]
  have hf := f₁_pos ht
  field_simp

theorem f₂_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt f₂ (p₂ (radialMap t) * f₂ t) t := by
  have hd := (f₁_derivative (reflected_regular ht)).comp t (ref_deriv t)
  have hb := dot_radial (closed ht) (b_diff ht)
  have he : HasDerivAt (fun y => f₂ y ^ 2) (dot b (radialMap t)) t := by
    apply hb.congr_of_eventuallyEq
    filter_upwards [regular_near ht] with y hy using f₂_sq hy
  have h := (hd.fun_pow 2).unique he
  norm_num [Function.comp_def] at h
  have hf := f₂_pos ht
  apply hd.congr_deriv
  rw [p₂_identity _ (radial_interior ht), ← f₂_sq ht, ← h]
  unfold f₂ at hf ⊢
  field_simp

/-! ## The two reference curvature blocks -/

def rate₁ (t : ℝ) := deriv f₁ t / f₁ t
def rate₂ (t : ℝ) := deriv f₂ t / f₂ t
def d₁ (t : ℝ) := f₁ t / f₂ t
def d₂ (t : ℝ) := f₂ t / f₁ t
def d₃ (t : ℝ) := 1 / (f₁ t * f₂ t)
def lam₁ (t : ℝ) := d₂ t + d₃ t - d₁ t
def lam₂ (t : ℝ) := d₃ t + d₁ t - d₂ t
def lam₃ (t : ℝ) := d₁ t + d₂ t - d₃ t
def rad₁ (t : ℝ) := -deriv (deriv f₁) t / f₁ t
def rad₂ (t : ℝ) := -deriv (deriv f₂) t / f₂ t
def ang₁ (t : ℝ) := 2 * d₁ t * lam₁ t - lam₂ t * lam₃ t
def ang₂ (t : ℝ) := 2 * d₂ t * lam₂ t - lam₃ t * lam₁ t
def curv₁ (t : ℝ) := 2 * d₁ t * rate₁ t - lam₃ t * rate₂ t
def curv₂ (t : ℝ) := 2 * d₂ t * rate₂ t - lam₃ t * rate₁ t
def curv₃ (t : ℝ) := -lam₂ t * rate₁ t - lam₁ t * rate₂ t
def off₁ (t : ℝ) := curv₃ t - curv₁ t
def off₂ (t : ℝ) := curv₃ t - curv₂ t

theorem rate₁_eq {t : ℝ} (ht : regular t) : rate₁ t = p₁ (radialMap t) := by
  rw [rate₁, (f₁_derivative ht).deriv, mul_div_cancel_right₀ _ (f₁_pos ht).ne']

theorem rate₂_eq {t : ℝ} (ht : regular t) : rate₂ t = p₂ (radialMap t) := by
  rw [rate₂, (f₂_derivative ht).deriv, mul_div_cancel_right₀ _ (f₂_pos ht).ne']

theorem rate_reflect {t : ℝ} (ht : regular t) : rate₁ (reflected t) = -rate₂ t := by
  have h := (f₁_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have hd : deriv f₂ t = deriv f₁ (reflected t) * (-1) := h.deriv
  rw [rate₁, rate₂, hd, f₂]
  poly_close

theorem f₁_second {t : ℝ} (ht : regular t) : HasDerivAt (deriv f₁)
    ((dot p₁ (radialMap t) + p₁ (radialMap t)^2) * f₁ t) t := by
  have hs := (dot_radial (closed ht) (p_diff ht)).fun_mul (f₁_derivative ht)
  have h := hs.congr_deriv (g' := (dot p₁ (radialMap t) + p₁ (radialMap t)^2) * f₁ t)
    (by simp only [Function.comp_apply]; poly_close)
  apply h.congr_of_eventuallyEq
  filter_upwards [regular_near ht] with y hy using (f₁_derivative hy).deriv

theorem rad₁_eq {t : ℝ} (ht : regular t) : rad₁ t = R₁ (radialMap t) := by
  have hf := f₁_pos ht
  rw [rad₁, (f₁_second ht).deriv, R₁_identity _ (radial_interior ht)]
  field_simp
  poly_close

theorem rad₂_eq {t : ℝ} (ht : regular t) : rad₂ t = rad₁ (reflected t) := by
  have hd : deriv f₂ =ᶠ[𝓝 t] (fun y => -(deriv f₁ (reflected y))) := by
    filter_upwards [regular_near ht] with y hy
    have h := (f₁_derivative (reflected_regular hy)).differentiableAt.hasDerivAt.comp y (ref_deriv y)
    exact h.deriv.trans (mul_neg_one _)
  have h := ((f₁_second (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)).neg
  unfold rad₂ rad₁
  erw [hd.deriv_eq, h.deriv, f₂]
  poly_close

theorem lam₃_reflect (t : ℝ) : lam₃ (reflected t) = lam₃ t := by
  simp only [lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  poly_close

theorem ang₂_eq (t : ℝ) : ang₂ t = ang₁ (reflected t) := by
  simp only [ang₂, ang₁, lam₁, lam₂, lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  poly_close

theorem off₂_eq {t : ℝ} (ht : regular t) : off₂ t = -off₁ (reflected t) := by
  have h₂ : rate₂ (reflected t) = -rate₁ t := by
    have h := rate_reflect (reflected_regular ht)
    rw [reflect_twice] at h
    rw [h, neg_neg]
  simp only [off₂, off₁, curv₁, curv₂, curv₃, rate_reflect ht, h₂,
    lam₁, lam₂, lam₃, d₁, d₂, d₃, f₂, reflect_twice]
  poly_close

theorem ang₁_eq {t : ℝ} (ht : regular t) : ang₁ t = A₁ (radialMap t) := by
  have hu := f₁_pos ht
  have hv := f₂_pos ht
  rw [A₁_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold ang₁ lam₁ lam₂ lam₃ d₁ d₂ d₃
  field_simp
  poly_close

theorem off₁_eq {t : ℝ} (ht : regular t) :
    off₁ t = C (radialMap t) / (f₁ t * f₂ t) := by
  have hu := f₁_pos ht
  have hv := f₂_pos ht
  rw [c_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold off₁ curv₃ curv₁
  rw [rate₁_eq ht, rate₂_eq ht]
  unfold lam₁ lam₂ lam₃ d₁ d₂ d₃
  field_simp
  poly_close

theorem rad₁_pos {t : ℝ} (ht : regular t) : 0 < rad₁ t := by
  have hx := radial_interior ht
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨_,hF,_,hP,_⟩ := pos hx
  rw [rad₁_eq ht]
  unfold R₁ R
  positivity

theorem det₁_pos {t : ℝ} (ht : regular t) :
    0 < rad₁ t * ang₁ t - off₁ t ^ 2 := by
  rw [rad₁_eq ht, ang₁_eq ht, off₁_eq ht, div_pow, mul_pow, f₁_sq ht, f₂_sq ht, mul_comm]
  exact determinant_pos _ (radial_interior ht)

theorem det₂_pos {t : ℝ} (ht : regular t) :
    0 < rad₂ t * ang₂ t - off₂ t ^ 2 := by
  rw [rad₂_eq ht, ang₂_eq, off₂_eq ht, neg_sq]
  exact det₁_pos (reflected_regular ht)

/-! ## The first variations of the second fundamental form

The arguments of w₁ and w₂ are the respective circle coordinates.
In Cform₁ and Gform₁ the argument is Y₂. In Cform₂ and Gform₂ it is Y₁.
The sign changes implement the K derivative of a circular mode.
-/

def w₁ (Y t : ℝ) := 2 * targetW t * Y
def w₂ (Y t : ℝ) := -2 * targetW (reflected t) * Y

def B₁ (Y t : ℝ) := deriv (w₁ Y) t / (2 * f₁ t)
def B₂ (Y t : ℝ) := deriv (w₂ Y) t / (2 * f₂ t)

def Cform₁ (Y t : ℝ) := (w₁ Y t - 2 * w₂ Y t) / f₁ t
def Cform₂ (Y t : ℝ) := (w₂ (-Y) t + 2 * w₁ Y t) / f₂ t
def E₁ (Y t : ℝ) := deriv (B₁ Y) t
def E₂ (Y t : ℝ) := deriv (B₂ Y) t
def Gform₁ (Y t : ℝ) := deriv (Cform₁ Y) t - (B₁ Y t - lam₃ t * B₂ Y t)
def Gform₂ (Y t : ℝ) := deriv (Cform₂ Y) t - (B₂ (-Y) t + lam₃ t * B₁ Y t)

/-- P and L of Section 6, in the original time coordinate. -/
def speed (t : ℝ) := deriv targetW t / f₁ t
def combo (t : ℝ) := targetW (reflected t) + 2 * targetW t
def coupling (t : ℝ) :=
  -speed (reflected t) + (4 * f₁ t / f₂ t - lam₃ t) * speed t -
    2 * rate₂ t * combo t / f₂ t

theorem speed_scaled {t : ℝ} (ht : regular t) : speed t = r (radialMap t) / 10 / f₁ t := by
  rw [speed, (W_derivative ht).deriv, first_profile]

theorem speed_derivative {t : ℝ} (ht : regular t) :
    HasDerivAt speed (E (radialMap t) / f₁ t) t := by
  have hf := f₁_pos ht
  refine ((W_second ht).div (f₁_derivative ht) hf.ne').congr_deriv ?_
  rw [(W_derivative ht).deriv, first_profile, second_profile, e_identity _ (radial_interior ht)]
  field_simp

theorem B₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) : B₁ Y t = speed t * Y := by
  have hd : HasDerivAt (w₁ Y) (2 * deriv targetW t * Y) t :=
    ((W_derivative ht).differentiableAt.hasDerivAt.const_mul 2).mul_const Y
  rw [B₁, hd.deriv, speed]
  poly_close

theorem B₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) : B₂ Y t = speed (reflected t) * Y := by
  have hd : HasDerivAt (w₂ Y) (-2 * (deriv targetW (reflected t) * -1) * Y) t :=
    (((W_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t
      (ref_deriv t)).const_mul (-2)).mul_const Y
  rw [B₂, hd.deriv, speed, f₂]
  poly_close

theorem E₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) : E₁ Y t = deriv speed t * Y := by
  have he : B₁ Y =ᶠ[𝓝 t] (fun y => speed y * Y) :=
    (regular_near ht).mono (fun _ hy => B₁_eq hy Y)
  exact ((speed_derivative ht).differentiableAt.hasDerivAt.mul_const Y).congr_of_eventuallyEq
    he |>.deriv

theorem E₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    E₂ Y t = -deriv speed (reflected t) * Y := by
  have he : B₂ Y =ᶠ[𝓝 t] (fun y => speed (reflected y) * Y) :=
    (regular_near ht).mono (fun _ hy => B₂_eq hy Y)
  have hd := (((speed_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t
    (ref_deriv t)).mul_const Y).congr_of_eventuallyEq he
  rw [E₂, hd.deriv, mul_neg_one]

theorem Cform₂_eq (Y : ℝ) : Cform₂ Y = fun t => 2 * combo t * Y / f₂ t := by
  funext t
  unfold Cform₂ w₂ w₁ combo
  poly_close

theorem Cform₁_eq (Y : ℝ) : Cform₁ Y = Cform₂ Y ∘ reflected := by
  funext t
  simp only [Function.comp_apply, Cform₁, Cform₂, w₁, w₂, f₂, reflect_twice]
  poly_close

theorem Cform₂_deriv {t : ℝ} (ht : regular t) (Y : ℝ) :
    HasDerivAt (Cform₂ Y)
      (2 * ((-deriv targetW (reflected t) + 2 * deriv targetW t) -
          rate₂ t * combo t) * Y / f₂ t) t := by
  have h₁ := (W_derivative ht).differentiableAt.hasDerivAt
  have h₂ := (W_derivative (reflected_regular ht)).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have hd : HasDerivAt combo (deriv targetW (reflected t) * -1 + 2 * deriv targetW t) t :=
    h₂.fun_add (h₁.const_mul 2)
  have hf := f₂_pos ht
  rw [Cform₂_eq]
  refine (((hd.const_mul 2).mul_const Y).div (f₂_derivative ht) hf.ne').congr_deriv ?_
  rw [rate₂_eq ht]
  field_simp

theorem Gform₂_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    Gform₂ Y t = coupling t * Y := by
  rw [Gform₂, (Cform₂_deriv ht Y).deriv, B₂_eq ht, B₁_eq ht, coupling]
  have hf := f₁_pos ht
  have hv := f₂_pos ht
  have he : f₁ (reflected t) = f₂ t := rfl
  unfold speed
  rw [he]
  field_simp
  poly_close

theorem Gform₁_eq {t : ℝ} (ht : regular t) (Y : ℝ) :
    Gform₁ Y t = -coupling (reflected t) * Y := by
  have hr := reflected_regular ht
  have hd := (Cform₂_deriv hr Y).differentiableAt.hasDerivAt.comp t (ref_deriv t)
  have he := Gform₂_eq hr Y
  rw [Gform₂, B₂_eq hr, B₁_eq hr, reflect_twice, lam₃_reflect] at he
  rw [Gform₁, Cform₁_eq, hd.deriv, B₁_eq ht, B₂_eq ht]
  linarith only [he]

theorem coupling_scaled {t : ℝ} (ht : regular t) : coupling t = L (radialMap t) / f₂ t := by
  have hf := f₁_pos ht
  have hv := f₂_pos ht
  have he : f₁ (reflected t) = f₂ t := rfl
  have hw : targetW (reflected t) = profile (1 - radialMap t) := by
    rw [targetW, Function.comp_apply, refl_x ht]
  rw [coupling, combo, hw, speed_scaled ht, speed_scaled (reflected_regular ht),
    he, refl_x ht, rate₂_eq ht, l_identity _ (radial_interior ht),
    lambda_identity _ (radial_interior ht), ← f₁_sq ht, ← f₂_sq ht]
  unfold lam₃ d₁ d₂ d₃ targetW
  simp only [Function.comp_apply]
  field_simp

/-! ## Inversion and the four-variable tilt minimum -/

/-- The value of the inverse symmetric 2×2 matrix on the given slopes. -/
def cost (R c A u v : ℝ) : ℝ :=
  (A * u^2 - 2*c*u*v + R*v^2) / (R*A - c^2)

/-- Section 5, in the signed normal pairs (−η₁,ξ₂) and (−η₂,−ξ₁). -/
def Qw (t Y₁ Y₂ : ℝ) : ℝ :=
  B₁ Y₁ t ^ 2 + B₂ Y₂ t ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (E₁ Y₁ t) (Gform₂ Y₁ t) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (E₂ Y₂ t) (-Gform₁ Y₂ t)

theorem cost_scale (R c A u v Y : ℝ) :
    cost R c A (u*Y) (v*Y) = cost R c A u v * Y^2 := by
  unfold cost
  poly_close

theorem cost_reflect (R c A u v : ℝ) :
    cost R (-c) A (-u) v = cost R c A u v := by
  unfold cost
  rw [neg_sq, neg_sq]
  poly_close

private theorem cost_rescale (R c A u v f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    cost R (c/(f*g)) A (u/f) (v/g) =
      (A*u^2/f^2 + R*v^2/g^2 - 2*c*u*v/(f^2*g^2)) / (A*R - c^2/(f^2*g^2)) := by
  unfold cost
  rw [div_pow c, mul_pow, mul_comm R A]
  congr 1
  field_simp
  poly_close

/-- The rational certificate density and the inverse tilt cost have
exactly the same normalization. -/
theorem first_block {t : ℝ} (ht : regular t) :
    speed t ^ 2 - cost (rad₁ t) (off₁ t) (ang₁ t) (deriv speed t) (coupling t) = radialH t := by
  have hx := radial_interior ht
  have hs := (pos hx).1
  rw [speed_scaled ht, rad₁_eq ht, ang₁_eq ht, off₁_eq ht, (speed_derivative ht).deriv,
    coupling_scaled ht, cost_rescale _ _ _ _ _ _ _ (f₁_pos ht) (f₂_pos ht), div_pow,
    f₁_sq ht, f₂_sq ht, radialH, orbit_identity _ hx, ← density_identity _ hx,
    ← blockDensity_identity _ hx]
  unfold blockDensity
  rw [determinant_identity _ hx]
  exact (show ∀ a : ℝ, a = a * 2 / s (radialMap t) * (s (radialMap t) / 2)
    from fun a => by field_simp) _

/-- Circular polarization before any angular integration. -/
theorem pointwise (t : ℝ) (ht : regular t) (Y₁ Y₂ : ℝ) :
    Qw t Y₁ Y₂ = radialH t * Y₁^2 + radialH (Real.pi - t) * Y₂^2 := by
  change Qw t Y₁ Y₂ = radialH t * Y₁^2 + radialH (reflected t) * Y₂^2
  rw [Qw, B₁_eq ht, B₂_eq ht, E₁_eq ht, E₂_eq ht, Gform₁_eq ht, Gform₂_eq ht,
    rad₂_eq ht, ang₂_eq, off₂_eq ht, neg_mul, neg_mul, neg_neg, cost_reflect,
    cost_scale, cost_scale, ← first_block ht, ← first_block (reflected_regular ht)]
  poly_close

/-! ## Angular and radial derivatives in the Section 5 formula

The first argument of u and v is the spin parameter and the second is
the radial time. All K derivatives in this version are differentiations
of the functions supplied, rather than substituted values of KY₁ and KY₂.
-/

def spinB (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (u σ) t / (2 * f t)

def spinC₁ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  (deriv (fun z => u z t) σ - 2 * v σ t) / f₁ t

def spinC₂ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  (deriv (fun z => v z t) σ + 2 * u σ t) / f₂ t

def spinG₁ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (spinC₁ u v σ) t -
    (deriv (fun z => spinB f₁ u z t) σ - lam₃ t * spinB f₂ v σ t)

def spinG₂ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  deriv (spinC₂ u v σ) t -
    (deriv (fun z => spinB f₂ v z t) σ + lam₃ t * spinB f₁ u σ t)

def spinQ (u v : ℝ → ℝ → ℝ) (σ t : ℝ) : ℝ :=
  spinB f₁ u σ t ^ 2 + spinB f₂ v σ t ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (deriv (spinB f₁ u σ) t) (spinG₂ u v σ t) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (deriv (spinB f₂ v σ) t) (-spinG₁ u v σ t)

variable {y₁ y₂ : ℝ → ℝ} {σ t : ℝ}

theorem spinC₁_eq (h₁ : HasDerivAt y₁ (y₂ σ) σ) :
    spinC₁ (w₁ ∘ y₁) (w₂ ∘ y₂) σ = Cform₁ (y₂ σ) := by
  funext t
  have h : HasDerivAt (fun z => (w₁ ∘ y₁) z t) (w₁ (y₂ σ) t) σ :=
    h₁.const_mul (2 * targetW t)
  unfold spinC₁
  rw [h.deriv]
  rfl

theorem spinC₂_eq (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinC₂ (w₁ ∘ y₁) (w₂ ∘ y₂) σ = Cform₂ (y₁ σ) := by
  funext t
  have h : HasDerivAt (fun z => (w₂ ∘ y₂) z t) (w₂ (-y₁ σ) t) σ :=
    h₂.const_mul (-2 * targetW (reflected t))
  unfold spinC₂
  rw [h.deriv]
  rfl

theorem spinG₁_eq (ht : regular t) (h₁ : HasDerivAt y₁ (y₂ σ) σ) :
    spinG₁ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Gform₁ (y₂ σ) t := by
  have h : HasDerivAt (fun z => spinB f₁ (w₁ ∘ y₁) z t) (B₁ (y₂ σ) t) σ := by
    change HasDerivAt (fun z => B₁ (y₁ z) t) _ _
    simp only [B₁_eq ht]
    exact h₁.const_mul _
  unfold spinG₁
  rw [spinC₁_eq h₁, h.deriv]
  rfl

theorem spinG₂_eq (ht : regular t) (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinG₂ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Gform₂ (y₁ σ) t := by
  have h : HasDerivAt (fun z => spinB f₂ (w₂ ∘ y₂) z t) (B₂ (-y₁ σ) t) σ := by
    change HasDerivAt (fun z => B₂ (y₂ z) t) _ _
    simp only [B₂_eq ht]
    exact h₂.const_mul _
  unfold spinG₂
  rw [spinC₂_eq h₂, h.deriv]
  rfl

theorem spinQ_eq (ht : regular t) (h₁ : HasDerivAt y₁ (y₂ σ) σ)
    (h₂ : HasDerivAt y₂ (-y₁ σ) σ) :
    spinQ (w₁ ∘ y₁) (w₂ ∘ y₂) σ t = Qw t (y₁ σ) (y₂ σ) := by
  unfold spinQ
  rw [spinG₁_eq ht h₁, spinG₂_eq ht h₂]
  rfl

/-! ## Jets at the two endpoints

The quotient defining speed has a removable singularity at zero.
The endpoint data below refer to its continuous extension slope.
The jets of W use ordinary derivatives on an open neighborhood.
-/

end Twisted.PolarCalculation

import Twisted

/-! Real pole tensors from spin frequencies three and five (Section 8).

In an oriented normal frame (ν,Jν) and tangent frame (v,e), a jet has
two symmetric, trace-free rows. The normal and tangent frames turn at
speeds one and two. Four evaluations of the diagonal recover all entries.
The calculations are valid on any spin fiber with this action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  fin_cases i <;> simp [rotate, Real.cos_add, Real.sin_add] <;> ring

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

def Jet.modes (H : Jet) : Modes :=
  ⟨(H.A+H.D)/2, (H.C-H.B)/2, (H.A-H.D)/2, (-H.B-H.C)/2⟩

theorem Jet.modes_jet (H : Jet) : H.modes.jet = H := by
  ext <;> simp only [modes, Modes.jet] <;> ring

theorem Modes.jet_modes (m : Modes) : m.jet.modes = m := by
  cases m
  simp only [jet, Jet.modes, Modes.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

def Jet.eval (H : Jet) (n x y : Pair) : ℝ :=
  (n 0*H.A + n 1*H.C)*(x 0*y 0 - x 1*y 1) +
  (n 0*H.B + n 1*H.D)*(x 0*y 1 + x 1*y 0)

/-- A linear normal covector taking values in tangent bilinear forms. -/
def Jet.tensor (H : Jet) : Tensor where
  toFun n :=
    { toFun := fun x =>
        { toFun := H.eval n x
          map_add' := by intro y z; simp [eval]; ring
          map_smul' := by intro r y; simp [eval]; ring }
      map_add' := by intro x y; apply LinearMap.ext; intro z; simp [eval]; ring
      map_smul' := by intro r x; apply LinearMap.ext; intro y; simp [eval]; ring }
  map_add' := by
    intro n m
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp [eval]
    ring
  map_smul' := by
    intro r n
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp [eval]
    ring

theorem Jet.tensor_eval (H : Jet) (n x y : Pair) : H.tensor n x y = H.eval n x y := rfl

def TraceFreeSymm (T : Tensor) : Prop :=
  (∀ n x y, T n x y = T n y x) ∧ (∀ n, T n axis axis + T n perp perp = 0)

theorem Jet.traceFreeSymm (H : Jet) : TraceFreeSymm H.tensor := by
  constructor
  · intro n x y
    simp only [tensor_eval, eval]
    ring
  · intro n
    simp [tensor_eval, eval, axis, perp]
    ring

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
    rw [show 4*u = 2*u + 2*u by ring, Real.cos_add]
  have hs : Real.sin (4*u) = Real.sin (2*u)*Real.cos (2*u) +
      Real.cos (2*u)*Real.sin (2*u) := by
    rw [show 4*u = 2*u + 2*u by ring, Real.sin_add]
  simp [observe, tensor_eval, eval, rotate, axis, hc, hs]
  ring

theorem Modes.observe_jet (m : Modes) (u : ℝ) : observe m.jet.tensor u = m.series u := by
  rw [Jet.observe_eq]
  unfold series
  rw [show 3*u = 4*u - u by ring, show 5*u = 4*u + u by ring,
    Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  simp only [jet]
  ring

/-- The four entries also classify all symmetric trace-free tensors. -/
def entriesOf (T : Tensor) : Jet :=
  ⟨T axis axis axis, T axis axis perp, T perp axis axis, T perp axis perp⟩

private theorem decompose (v : Pair) : v 0 • axis + v 1 • perp = v := by
  funext i
  fin_cases i <;> simp [axis, perp]

theorem entriesOf_tensor {T : Tensor} (h : TraceFreeSymm T) : (entriesOf T).tensor = T := by
  have ht (n : Pair) : T n perp perp = -T n axis axis := by linarith only [h.2 n]
  apply LinearMap.ext
  intro n
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [Jet.tensor_eval]
  conv => rhs; rw [← decompose n, ← decompose x, ← decompose y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ht, h.1 axis perp axis, h.1 perp perp axis, Jet.eval, entriesOf]
  ring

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
  ring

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
    show 4*(Real.pi/8) = Real.pi/2 by ring,
    show 4*(Real.pi/2) = 2*Real.pi by ring,
    show 4*(-(Real.pi/8)) = -(Real.pi/2) by ring] <;> field_simp <;> ring

theorem recover_eq {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) :
    recover F = m.jet := by
  rw [show F = observe m.jet.tensor from funext (fun u =>
    (h u).trans (m.observe_jet u).symm), recover_observe]

theorem recover_tensor {T : Tensor} (h : TraceFreeSymm T) :
    (recover (observe T)).tensor = T := by
  have he := recover_observe (entriesOf T)
  rw [entriesOf_tensor h] at he
  exact (congrArg Jet.tensor he).trans (entriesOf_tensor h)

theorem recover_unique {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) :
    ∃! T : Tensor, TraceFreeSymm T ∧ ∀ u, observe T u = F u := by
  refine ⟨(recover F).tensor, ⟨(recover F).traceFreeSymm, ?_⟩, ?_⟩
  · intro u
    rw [recover_eq h, m.observe_jet, h u]
  · rintro T ⟨ht,he⟩
    rw [← funext he, recover_tensor ht]

theorem modes_unique {m n : Modes} (h : ∀ u, m.series u = n.series u) : m = n := by
  have he := (recover_eq (m := m) (fun _ => rfl)).symm.trans (recover_eq h)
  exact m.jet_modes.symm.trans ((congrArg Jet.modes he).trans n.jet_modes)

/-- Change of origin of the spin parameter, explicitly on the two harmonics. -/
def Modes.shift (m : Modes) (u : ℝ) : Modes :=
  ⟨m.c3 * Real.cos (3*u) + m.s3 * Real.sin (3*u),
   m.s3 * Real.cos (3*u) - m.c3 * Real.sin (3*u),
   m.c5 * Real.cos (5*u) + m.s5 * Real.sin (5*u),
   m.s5 * Real.cos (5*u) - m.c5 * Real.sin (5*u)⟩

theorem Modes.shift_series (m : Modes) (u t : ℝ) :
    (m.shift u).series t = m.series (u+t) := by
  simp only [series, shift, mul_add, Real.cos_add, Real.sin_add]
  ring

theorem recover_shift {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) (u : ℝ) :
    recover (fun t => F (u+t)) = (recover F).reframe u := by
  have he : (fun t => F (u+t)) = observe ((recover F).reframe u).tensor := by
    funext t
    rw [Jet.reframe_observe, recover_eq h, m.observe_jet, h]
  rw [he, recover_observe]

theorem Modes.shift_jet (m : Modes) (u : ℝ) :
    (m.shift u).jet = m.jet.reframe u := by
  have h : ∀ t, m.series (u+t) = (m.shift u).series t := fun t => (m.shift_series u t).symm
  rw [← recover_eq (F := fun t => m.series (u+t)) h,
    recover_shift (F := m.series) (m := m) (fun _ => rfl),
    recover_eq (F := m.series) (m := m) (fun _ => rfl)]

def Modes.slope (m : Modes) (u : ℝ) : ℝ :=
  3 * (m.s3 * Real.cos (3*u) - m.c3 * Real.sin (3*u)) +
  5 * (m.s5 * Real.cos (5*u) - m.c5 * Real.sin (5*u))

theorem Modes.series_derivative (m : Modes) (u : ℝ) :
    HasDerivAt m.series (m.slope u) u := by
  have d₃ := (hasDerivAt_id' u).const_mul 3
  have d₅ := (hasDerivAt_id' u).const_mul 5
  have h := ((((d₃.cos.const_mul m.c3).fun_add (d₃.sin.const_mul m.s3)).fun_add
    (d₅.cos.const_mul m.c5)).fun_add (d₅.sin.const_mul m.s5))
  exact h.congr_deriv (by unfold slope; ring)

/-- At the quarter turn, the value is −C. The infinitesimal rotation
contributes −C − 4B, recovering the mixed tangent entry. -/
theorem recover_mixed {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) :
    (recover F).B = (F (Real.pi/2) - deriv F 0) / 4 := by
  have hC : F (Real.pi/2) = -m.jet.C :=
    neg_eq_iff_eq_neg.mp (congrArg Jet.C (recover_eq h))
  rw [recover_eq h, hC, funext h, (m.series_derivative 0).deriv]
  simp [Modes.jet, Modes.slope]
  ring

theorem recover_mixed_at {F : ℝ → ℝ} {m : Modes} (h : ∀ u, F u = m.series u) (u : ℝ) :
    (recover F).tensor (rotate u axis) (rotate (2*u) axis) (rotate (2*u) perp) =
      (F (u + Real.pi/2) - deriv F u) / 4 := by
  have he : ∀ t, F (u+t) = (m.shift u).series t := fun t =>
    (h (u+t)).trans (m.shift_series u t).symm
  have hd : HasDerivAt F (m.slope u) u := by rw [funext h]; exact m.series_derivative u
  have hd' : HasDerivAt (fun t => F (u+t)) (m.slope u) 0 := by
    have hv : HasDerivAt F (m.slope u) (u + 0) := by rw [add_zero]; exact hd
    exact (hv.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add u)).congr_deriv (by ring)
  rw [← Jet.reframe_eval, (Jet.entries _).2.1, ← recover_shift h, recover_mixed
    (F := fun t => F (u+t)) he, hd'.deriv, hd.deriv]

/-- A Fourier law on a single real spin orbit. -/
def HasModes (F : ℝ → ℝ) : Prop :=
  ∃ m : Modes, ∀ u, F u = m.series u

theorem hasModes_iff_tensor {F : ℝ → ℝ} :
    HasModes F ↔ ∃! T : Tensor, TraceFreeSymm T ∧ ∀ u, observe T u = F u := by
  constructor
  · rintro ⟨m,h⟩
    exact recover_unique h
  · rintro ⟨T,⟨ht,he⟩,_⟩
    refine ⟨(entriesOf T).modes, fun u => ?_⟩
    rw [← Modes.observe_jet, Jet.modes_jet, entriesOf_tensor ht, he u]

theorem HasModes.add {F G : ℝ → ℝ} (hF : HasModes F) (hG : HasModes G) :
    HasModes (fun t => F t + G t) := by
  obtain ⟨m,hm⟩ := hF
  obtain ⟨n,hn⟩ := hG
  refine ⟨⟨m.c3+n.c3,m.s3+n.s3,m.c5+n.c5,m.s5+n.s5⟩,fun u => ?_⟩
  simp only [hm, hn, Modes.series]
  ring

theorem HasModes.smul {F : ℝ → ℝ} (hF : HasModes F) (a : ℝ) :
    HasModes (fun t => a * F t) := by
  obtain ⟨m,hm⟩ := hF
  refine ⟨⟨a*m.c3,a*m.s3,a*m.c5,a*m.s5⟩,fun u => ?_⟩
  simp only [hm, Modes.series]
  ring

theorem HasModes.shift {F : ℝ → ℝ} (hF : HasModes F) (u : ℝ) :
    HasModes (fun t => F (u+t)) := by
  obtain ⟨m,hm⟩ := hF
  exact ⟨m.shift u, fun t => (hm (u+t)).trans (m.shift_series u t).symm⟩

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

/-- Uniqueness among all equivariant trace-free tensor fields on the spin
space, even if no particular choice of Fourier coefficients has been made. -/
theorem spinTensor_unique {T : Q → Tensor} (ht : ∀ q, TraceFreeSymm (T q))
    (hv : ∀ q, T q axis axis axis = F q)
    (he : ∀ t q n x y, T (spin t q) n x y =
      T q (rotate t n) (rotate (2*t) x) (rotate (2*t) y)) :
    T = spinTensor spin F := by
  funext q
  have ho : observe (T q) = fun t => F (spin t q) := by
    funext t
    rw [← hv, he]
    rfl
  unfold spinTensor
  rw [← ho, recover_tensor (ht q)]

end Spin

section Smooth
open scoped ContDiff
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

theorem spinTensor_contDiffOn {Q : Type*} {spin : ℝ → Q → Q} {F : Q → ℝ} {sectionMap : E → Q}
    (hf : ∀ u, ContDiffOn ℝ k (fun p => F (spin u (sectionMap p))) s) :
    ContDiffOn ℝ k (fun p => asContinuous (spinTensor spin F (sectionMap p))) s :=
  recover_smooth (F := fun p u => F (spin u (sectionMap p))) hf

theorem spinTensor_eval_contDiffOn {Q : Type*} {spin : ℝ → Q → Q} {F : Q → ℝ}
    {sectionMap : E → Q} {n x y : E → Pair}
    (hf : ∀ u, ContDiffOn ℝ k (fun p => F (spin u (sectionMap p))) s)
    (hn : ContDiffOn ℝ k n s) (hx : ContDiffOn ℝ k x s) (hy : ContDiffOn ℝ k y s) :
    ContDiffOn ℝ k (fun p => spinTensor spin F (sectionMap p) (n p) (x p) (y p)) s :=
  (((spinTensor_contDiffOn hf).clm_apply hn).clm_apply hx).clm_apply hy

end Smooth


/-! Application to finite sums of characters and the second pole. -/

theorem HasModes.reverse {F : ℝ → ℝ} (h : HasModes F) :
    HasModes (fun t => F (-t)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨⟨m.c3,-m.s3,m.c5,-m.s5⟩,fun u => ?_⟩
  simp only [hm, Modes.series, mul_neg, Real.cos_neg, Real.sin_neg]
  ring

theorem HasModes.sub {F G : ℝ → ℝ} (hF : HasModes F) (hG : HasModes G) :
    HasModes (fun t => F t - G t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add (hG.smul (-1))

theorem HasModes.antiperiodic {F : ℝ → ℝ} (h : HasModes F) :
    Function.Antiperiodic F Real.pi := by
  obtain ⟨m,hm⟩ := h
  intro t
  rw [hm, hm]
  simp only [Modes.series,
    show 3*(t+Real.pi) = 3*t + Real.pi + Real.pi + Real.pi by ring,
    show 5*(t+Real.pi) = 5*t + Real.pi + Real.pi + Real.pi + Real.pi + Real.pi by ring,
    Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem HasModes.complex_term {F : ℝ → ℂ} {r : ℝ} (a : ℂ)
    (hr : r = 3 ∨ r = -3 ∨ r = 5 ∨ r = -5)
    (hf : ∀ t : ℝ, F t = Complex.exp (↑(r*t) * Complex.I) * a) :
    HasModes (fun t => (F t).re) := by
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨⟨a.re,-a.im,0,0⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · refine ⟨⟨a.re,a.im,0,0⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.sin_neg]
    ring
  · refine ⟨⟨0,0,a.re,-a.im⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · refine ⟨⟨0,0,a.re,a.im⟩,fun t => ?_⟩
    simp only [hf, Modes.series, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.sin_neg]
    ring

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
open scoped ContDiff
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

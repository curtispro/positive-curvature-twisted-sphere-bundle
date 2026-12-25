import StepWeights
import StepPole

/-! Section 8. The two real pole tensors before the right pole is pulled
back to common labels. Both use the same spin-I coordinate convention. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.End8
open Pole Interpolation
open scoped ContDiff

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

theorem Hm_continuous : Continuous Hm := by
  obtain ⟨f,hf,he⟩ := Hm_smooth
  exact (hf.continuous.comp continuous_subtype_val).congr he

theorem Hp_continuous : Continuous Hp := by
  obtain ⟨f,hf,he⟩ := Hp_smooth
  exact (hf.continuous.comp continuous_subtype_val).congr he

private theorem mixed_samples (G : Label → ℝ) (q : Label) :
    spinTensor spinI G q axis axis perp =
    (G (spinI (-(Real.pi/8)) q) - G (spinI (Real.pi/8) q)) /
      (2 * Real.cos (Real.pi/8)) :=
  (Jet.entries _).2.1

/-- Right multiplication by k reverses the spin-I parameter. The reversal
changes the sign of the mixed projection in the first summand of plus. -/
theorem Hp_phase (q : Label) :
    Hp q = (-Hm (Hopf.spin (Real.pi/2) q) - Hm q) / Real.sqrt 2 := by
  simp only [Hp, Hm, tensorPlus, tensorMinus, mixed_samples, plus_eq, quarter_spinI, neg_neg]
  ring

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

theorem tensorMinus_unique {T : Label → Pole.Tensor} (ht : ∀ q, TraceFreeSymm (T q))
    (hv : ∀ q, T q axis axis axis = minus q)
    (he : ∀ t q n x y, T (spinI t q) n x y =
      T q (rotate t n) (rotate (2*t) x) (rotate (2*t) y)) :
    T = tensorMinus :=
  spinTensor_unique spinI minus ht hv he

theorem tensorPlus_unique {T : Label → Pole.Tensor} (ht : ∀ q, TraceFreeSymm (T q))
    (hv : ∀ q, T q axis axis axis = plus q)
    (he : ∀ t q n x y, T (spinI t q) n x y =
      T q (rotate t n) (rotate (2*t) x) (rotate (2*t) y)) :
    T = tensorPlus :=
  spinTensor_unique spinI plus ht hv he


private theorem mixed_modes {G : Label → ℝ}
    (h : ∀ q, HasModes (fun u => G (spinI u q))) (q : Label) :
    HasModes (fun u => spinTensor spinI G (spinI u q) axis axis perp) := by
  have hs := (((h q).shift (-(Real.pi/8))).sub ((h q).shift (Real.pi/8))).smul
    ((2 * Real.cos (Real.pi/8))⁻¹)
  convert hs using 1
  funext u
  rw [mixed_samples, ← spinI_add, ← spinI_add, div_eq_inv_mul]

theorem Hm_modes (q : Label) : HasModes (fun u => Hm (spinI u q)) :=
  mixed_modes minus_modes q

theorem Hp_modes (q : Label) : HasModes (fun u => Hp (spinI u q)) :=
  mixed_modes plus_modes q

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

theorem Hm_odd (q r : Label) (hr : r.val = -q.val) : Hm r = -Hm q :=
  odd_of_modes Hm_modes q r hr

theorem Hp_odd (q r : Label) (hr : r.val = -q.val) : Hp r = -Hp q :=
  odd_of_modes Hp_modes q r hr

theorem smooth_on_spin {G : Label → ℝ}
    (h : ∃ f : Atlas.X → ℝ, ContDiff ℝ ∞ f ∧ ∀ q : Label, f q.val = G q) (q : Label) :
    ContDiff ℝ ∞ (fun t => G (Hopf.spin t q)) := by
  obtain ⟨f,hf,he⟩ := h
  have hrot : ContDiff ℝ ∞ (fun t => Hopf.rotate t q.val) :=
    contDiff_infty.mpr fun n => (Hopf.rotate_smooth n).comp (f := fun t : ℝ => (t,q.val))
      (contDiff_id.prodMk contDiff_const)
  have heq : (fun t => G (Hopf.spin t q)) = f ∘ (fun t => Hopf.rotate t q.val) :=
    funext (fun t => (he (Hopf.spin t q)).symm)
  rw [heq]
  exact hf.comp hrot

end Twisted.End8

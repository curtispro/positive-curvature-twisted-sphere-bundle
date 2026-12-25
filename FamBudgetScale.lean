import FamBudget

/-! Section 12. First shrink the nonzero angular coupling and rotation.
Then choose the amplification and the gluing time, in that order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule
open BandRealization Filter Topology

/-- Both angle parameters may be chosen in an arbitrarily small positive window.
There is no assumed lower bound on the gain. -/
def smallChoice (w : ℝ) (hw : 0 < w) : Choice :=
  let s := min (1/8) (w/8)
  have hp : 0 < s := by unfold s; positivity
  have hs : s ^ 2 < 1/16 := by
    have hu : s ≤ 1/8 := min_le_left _ _
    nlinarith
  ⟨Band.ofSmallSin s hp.ne' hs, min (1/2) (w/2), by positivity, min_le_left _ _⟩

theorem smallChoice_bounds {w : ℝ} (hw : 0 < w) :
    0 < (smallChoice w hw).f.s ∧ (smallChoice w hw).f.s < w ∧
    0 < (smallChoice w hw).f.c ∧ 0 < (smallChoice w hw).f.k ∧
    (smallChoice w hw).f.k < w ∧ (smallChoice w hw).ε < w := by
  let f := (smallChoice w hw).f
  have hs : 0 < f.s := by change 0 < min (1/8) (w/8); positivity
  have ht : f.s ≤ w/8 := min_le_right _ _
  have hl : f.s ≤ 1/8 := min_le_left _ _
  have hc : 0 < f.c := by
    change 0 < Real.sqrt (1-f.s^2)
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hu : f.c ≤ 1 := by nlinarith [f.circle, sq_nonneg f.s]
  have he : (smallChoice w hw).ε ≤ w/2 := min_le_right _ _
  refine ⟨hs,show f.s < w by linarith, hc, ?_, ?_, by linarith⟩
  · change 0 < f.k
    rw [← f.align]
    positivity
  · change f.k < w
    rw [← f.align]
    nlinarith [mul_le_mul_of_nonneg_right hu hs.le]

namespace Choice
variable (a : Choice) (C : ℝ)

def scale : ℝ := (|C| *Real.pi + 3) / a.gain

theorem scale_pos : 0 < a.scale C := by
  have := a.gain_pos
  unfold scale
  positivity

theorem dominates : C * Real.pi + 2 < a.scale C * a.gain := by
  rw [scale,div_mul_cancel₀ _ a.gain_pos.ne']
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) Real.pi_pos.le]

def error : ℝ := (1/4) / a.scale C

theorem error_pos : 0 < a.error C :=
  div_pos (by norm_num) (a.scale_pos C)

def budget (d : Data) (h : d.scale = a.scale C) : Budget d where
  gap := 1/4
  low := 1/2
  bound := |C| *Real.pi
  gain := a.gain
  err := a.error C
  gap_pos := by norm_num
  gain_pos := a.gain_pos
  err_nonneg := (a.error_pos C).le
  scale_pos := h.symm ▸ a.scale_pos C
  initial := by norm_num
  dominates := by rw [h,scale,div_mul_cancel₀ _ a.gain_pos.ne']; linarith
  smallError := by rw [h,error,mul_div_cancel₀ _ (a.scale_pos C).ne']

theorem controlled (d : Data) (h : d.scale = a.scale C) :
    C * Real.pi ≤ (a.budget C d h).bound :=
  mul_le_mul_of_nonneg_right (le_abs_self _) Real.pi_pos.le

/-- The lower limit R may be set after fixing the angles and the isotopy. -/
def amplitude (M P R : ℝ) : ℝ :=
  max 1 R + (|M|+|P|+1) / a.error C

theorem amplitude_large (M P R : ℝ) : max 1 R < a.amplitude C M P R := by
  have := a.error_pos C
  unfold amplitude
  exact lt_add_of_pos_right _ (by positivity)

theorem amplitude_pos (M P R : ℝ) : 0 < a.amplitude C M P R :=
  lt_trans (by positivity) (a.amplitude_large C M P R)

theorem amplitude_ge (M P R : ℝ) : R < a.amplitude C M P R :=
  lt_of_le_of_lt (le_max_right _ _) (a.amplitude_large C M P R)

theorem amplitude_small (M P R : ℝ) :
    M / (2*a.amplitude C M P R) < a.error C ∧ P / a.amplitude C M P R < a.error C := by
  have he := a.error_pos C
  have hl := a.amplitude_pos C M P R
  have hw : |M| + |P| + 1 ≤ a.error C * a.amplitude C M P R := by
    rw [amplitude,mul_add,mul_div_cancel₀ _ he.ne']
    exact le_add_of_nonneg_left (by positivity)
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 2*a.amplitude C M P R)).mpr
    linarith [le_abs_self M,abs_nonneg P,mul_pos he hl]
  · apply (div_lt_iff₀ hl).mpr
    linarith [le_abs_self P,abs_nonneg M]

end Choice

abbrev Window : Set (ℝ × Label) := Set.Icc 0 1 ×ˢ Set.univ

/-- Pointwise geometric data needed to control the two derivative norms. -/
structure JetContinuity {b : Cylinder} {u : Label → Angular} (g : Isotopy b u) : Prop where
  first : ContinuousOn (fun z : ℝ × Label =>
    deriv (fun t => longitude (u (g.G t z.2))) z.1) Window
  second : ContinuousOn (fun z : ℝ × Label =>
    deriv (fun t => rightJet (u (g.G t z.2))) z.1) Window

/-- All inequalities involving L are consequences of compactness on a
fixed interval of isotopy time. -/
structure Speeds {b : Cylinder} {u : Label → Angular} (g : Isotopy b u)
    (a : Choice) (C R : ℝ) where
  L : ℝ
  M : ℝ
  P : ℝ
  positive : 0 < L
  large : R < L
  speedS : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun v => longitude (u (g.G v q))) t| ≤ M
  speedP : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun v => rightJet (u (g.G v q))) t| ≤ P
  smallS : M / (2*L) < a.error C
  smallP : P / L < a.error C

theorem JetContinuity.select {b : Cylinder} {u : Label → Angular} {g : Isotopy b u}
    (h : JetContinuity g) (a : Choice) (C R : ℝ) : Nonempty (Speeds g a C R) := by
  letI : CompactSpace Label := compact_labels
  have hc : IsCompact Window := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn h.first
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn h.second
  let L := a.amplitude C M P R
  have hL := a.amplitude_pos C M P R
  have hu : 1 / L ≤ 1 := (div_le_one hL).mpr
    ((le_max_left _ _).trans (a.amplitude_large C M P R).le)
  have w (q : Label) (t : ℝ) (ht : t ∈ Set.Ioo 0 (1/L)) : (t,q) ∈ Window :=
    ⟨⟨ht.1.le,ht.2.le.trans hu⟩,Set.mem_univ _⟩
  refine ⟨⟨L, M, P, hL, a.amplitude_ge C M P R, ?_, ?_,
     (a.amplitude_small C M P R).1, (a.amplitude_small C M P R).2⟩⟩
  · intro q t ht
    simpa only [Real.norm_eq_abs] using hM (t,q) (w q t ht)
  · intro q t ht
    simpa only [Real.norm_eq_abs] using hP (t,q) (w q t ht)

theorem Speeds.modes {d : Data} {a : Choice} {ζ : Label → ℝ} {C R : ℝ}
    {g : Isotopy d.b (a.angles d.δ d.b ζ)}
    (s : Speeds g a C R) (e : Tangential d) (h : d.scale = a.scale C)
    (leftEnd : ∀ q, e.B 0 q = s.L * d.b.clairaut q ^ 2)
    (rightEnd : ∀ q, e.B Real.pi q = s.L * d.b.clairaut (g.G (1/s.L) q) ^ 2)
    (continuousJet : ∀ i, Continuous (e.jet i))
    (poles : ∀ i q, PoleData i (g.source s.L i q) (fun t => e.jet i (d.b.φ t q))) :
    Isotopy.BandData g e (a.budget C d h) s.L s.M s.P :=
  ⟨s.positive, leftEnd, rightEnd, continuousJet, poles, s.speedS, s.speedP,
    s.smallS.le, s.smallP.le, fun q => (a.uniform_gain d.δ d.b ζ q).le, a.middle d ζ⟩

end Twisted.Schedule

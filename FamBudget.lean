import Section4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-! Smooth band cutoff, oriented angular modes and quantitative parameters for section 12. -/

namespace Twisted.Schedule
open BandRealization Filter Topology
open scoped ContDiff

structure Choice where
  f : Band.Frame
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1/2

def reverse (f : Band.Frame) : Band.Frame :=
  ⟨f.c, -f.s, -f.k, by simpa using f.circle, by rw [mul_neg,f.align],
    by simpa using f.small, neg_ne_zero.mpr f.nz⟩

theorem reverse_margin (f : Band.Frame) (ε : ℝ) :
    Band.margin (reverse f) ε = Band.margin f ε := by simp [Band.margin, Band.gap, reverse]

def cutoff (δ m : ℝ) : ℝ :=
  Real.smoothTransition ((2*m-δ)/δ) * Real.smoothTransition ((2*(1-m)-δ)/δ)

theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) := by
  exact (Real.smoothTransition.contDiff.comp
    (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).sub contDiff_const |>.div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)).sub contDiff_const |>.div_const δ))

theorem cutoff_nonneg (δ m : ℝ) : 0 ≤ cutoff δ m :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem cutoff_le (δ m : ℝ) : cutoff δ m ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem cutoff_left {δ m : ℝ} (hd : 0 < δ) (h : m ≤ δ/2) : cutoff δ m = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 2*m-δ ≤ 0) hd.le),zero_mul]
theorem cutoff_right {δ m : ℝ} (hd : 0 < δ) (h : 1-δ/2 ≤ m) : cutoff δ m = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 2*(1-m)-δ ≤ 0) hd.le),mul_zero]
theorem cutoff_middle {δ m : ℝ} (hd : 0 < δ) (hl : δ ≤ m) (hr : m ≤ 1-δ) :
    cutoff δ m = 1 := by
  rw [cutoff,Real.smoothTransition.one_of_one_le
    ((one_le_div hd).mpr (by linarith : δ ≤ 2*m-δ)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (by linarith : δ ≤ 2*(1-m)-δ)),one_mul]

namespace Choice
variable (a : Choice)

def orient (m : ℝ) : Band.Frame := if m < 0 then reverse a.f else a.f

def angular (δ m ζ : ℝ) : Angular :=
  ⟨a.orient m,cutoff δ |m| * Real.cos ζ,cutoff δ |m| * Real.sin ζ,a.ε,0,0,
    by rw [Band.amplitude]
       nlinarith [cutoff_nonneg δ |m|, cutoff_le δ |m|],a.pos,a.small⟩

def angles (δ : ℝ) (b : Cylinder) (ζ : Label → ℝ) (q : Label) : Angular :=
  a.angular δ (b.clairaut q) (ζ q)

theorem angular_size (δ m ζ : ℝ) :
    (a.angular δ m ζ).size = (cutoff δ |m|)^2 := Band.amplitude _ _

theorem middle (d : Data) (ζ : Label → ℝ) (q : Label) (h : d.middle q) :
    (a.angles d.δ d.b ζ q).size = 1 := by
  rw [angles, angular_size, cutoff_middle d.δpos h.1 h.2, one_pow]

def gain : ℝ := Band.margin a.f a.ε / 2

theorem gain_pos : 0 < a.gain := half_pos (Band.margin_pos a.f a.pos)

theorem uniform_gain (δ : ℝ) (b : Cylinder) (ζ : Label → ℝ) (q : Label) :
    a.gain = Band.margin (a.angles δ b ζ q).frame (a.angles δ b ζ q).ε / 2 := by
  simp only [gain,angles,angular,orient]
  split <;> simp [reverse_margin]

end Choice
end Twisted.Schedule

/-! Section 12. First shrink the nonzero angular coupling and rotation.
Then choose the amplification and the gluing time, in that order. -/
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

/-! Smooth ambient representatives near the spin sphere give all of the
joint continuity, compact bounds and differentiability needed for the band. -/
namespace Twisted.Schedule
open BandRealization Filter Topology LabelExtension

structure SmoothField where
  F : ℝ × Atlas.X → ℝ
  smooth : ∀ (n : ℕ) (t : ℝ) (q : Label), ContDiffAt ℝ n F (t,q.val)

namespace SmoothField
variable (u : SmoothField)

def value (t : ℝ) (q : Label) : ℝ := u.F (t,q.val)

def D : SmoothField where
  F := fun p => deriv (fun t => u.F (t,p.2)) p.1
  smooth := by
    intro n t q
    have hs := u.smooth (n+1) t q
    have hd : ContDiffAt ℝ n (fun p => fderiv ℝ u.F p (1,0)) (t,q.val) :=
      (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
    apply hd.congr_of_eventuallyEq
    filter_upwards [hs.eventually (by simp)] with p hp
    have hf := (hp.differentiableAt (by simp)).hasFDerivAt
    exact (hf.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem continuous : Continuous (fun p : ℝ × Label => u.value p.1 p.2) := by
  have hg : Continuous (fun p : ℝ × Label => (p.1,p.2.val)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun p =>
    (u.smooth 0 p.1 p.2).continuousAt.comp (f := fun x : ℝ × Label => (x.1,x.2.val)) (x := p) hg.continuousAt

theorem vertical (q : Label) : Differentiable ℝ (fun t => u.value t q) := by
  intro t
  exact ((u.smooth 1 t q).differentiableAt le_rfl).comp t
    ((differentiableAt_id).prodMk (differentiableAt_const _))

theorem slice (t : ℝ) : Continuous (u.value t) :=
  u.continuous.comp (Continuous.prodMk_right t)

theorem bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |u.value t q| ≤ K := by
  letI : CompactSpace Label := compact_labels
  have hc : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ (Set.univ : Set Label)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn u.continuous.continuousOn
  refine ⟨|K|,abs_nonneg _, fun t ht q => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (hK (t,q) ⟨ht,Set.mem_univ _⟩).trans (le_abs_self _)

theorem smoothOn (n : ℕ) : ContDiffOn ℝ n u.F regularLabels := by
  intro p hp
  exact (u.smooth n p.1 ⟨p.2,hp.2⟩).contDiffWithinAt

end SmoothField

/-- Data from pulling the band tensor back to the cylinder. -/
structure RawBand (d : Data) where
  B : SmoothField
  xx : ∀ t q, regular t → d.b.pull d.kBand d.b.X d.b.X t q = B.value t q
  tt : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.T t q = 0
  tx : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.X t q = 0

namespace RawBand
variable {d : Data} (r : RawBand d)

def tensor : Tangential d where
  B := r.B.value
  xx := r.xx
  tt := r.tt
  tx := r.tx
  diff := r.B.vertical
  diff' := r.B.D.vertical
  continuous₂ := fun q => (r.B.D.D.vertical q).continuous

theorem jets (i : Side) : Continuous (r.tensor.jet i) := by
  cases i
  · exact r.B.D.slice 0
  · exact (r.B.D.slice Real.pi).neg

theorem regular_band {t : ℝ} (ht : regular t) (q : Label) :
    d.band t q = -(r.B.D.D.value t q) / 2 := r.tensor.lin_eq q ht

include r

theorem smooth (n : ℕ) : ContDiffOn ℝ n (onLabel d.band) regularLabels := by
  have hs : ContDiffOn ℝ n (fun p => -(r.B.D.D.F p) / 2) regularLabels :=
    (r.B.D.D.smoothOn n).neg.div_const _
  apply hs.congr
  rintro ⟨t,x⟩ hp
  let q : Label := ⟨x,hp.2⟩
  exact (onLabel_eq _ t q).trans (r.regular_band hp.1 q)

theorem bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, regular t → ∀ q, |d.band t q| ≤ K := by
  obtain ⟨K,hK,h⟩ := r.B.D.D.bounded
  refine ⟨K/2,by positivity,?_⟩
  intro t ht q
  rw [r.regular_band ht,abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h t ⟨ht.1.le,ht.2.le⟩ q) (by norm_num)

end RawBand
end Twisted.Schedule

namespace Twisted.Schedule
open BandRealization Filter Topology

def active (δ m : ℝ) : Prop := δ/2 ≤ |m| ∧ |m| ≤ 1-δ/2

theorem inactive {δ m : ℝ} (hd : 0 < δ) (hm : ¬active δ m) :
    cutoff δ |m| = 0 := by
  by_cases h : |m| < δ/2
  · exact cutoff_left hd h.le
  · exact cutoff_right hd (le_of_not_ge (fun hu => hm ⟨le_of_not_gt h,hu⟩))

inductive Signal where
  | left | right | transfer

namespace Signal

def formula (j : Signal) (f : Band.Frame) (ε x y : ℝ) : ℝ :=
  match j with
  | .left => Band.leftValue f x y ε
  | .right => Band.rightValue f x y ε
  | .transfer => Band.transfer f x y ε

def observe (j : Signal) (v : Angular) : ℝ := j.formula v.frame v.ε v.x v.y

def field (j : Signal) (a : Choice) (δ m X Y : ℝ) : ℝ :=
  j.formula (a.orient m) a.ε (cutoff δ |m| * X) (cutoff δ |m| * Y)

theorem zero (j : Signal) (f : Band.Frame) (ε : ℝ) : j.formula f ε 0 0 = 0 := by
  cases j <;> simp [formula,Band.leftValue,Band.rightValue,Band.transfer,
    Band.turn,Band.p,Band.q,Band.dp,Band.dq]

theorem vanish (j : Signal) (a : Choice) {δ m : ℝ} (hd : 0 < δ)
    (hm : ¬active δ m) (X Y : ℝ) : j.field a δ m X Y = 0 := by
  rw [field,inactive hd hm,zero_mul,zero_mul,zero]

theorem smooth {n : ℕ} {p : ℝ × ℝ × ℝ} {X Y : ℝ × ℝ × ℝ → ℝ}
    (j : Signal) (f : Band.Frame) (ε : ℝ)
    (hx : ContDiffAt ℝ n X p) (hy : ContDiffAt ℝ n Y p) :
    ContDiffAt ℝ n (fun z => j.formula f ε (X z) (Y z)) p := by
  cases j <;> simp only [formula,Band.leftValue,Band.rightValue,Band.transfer,
    Band.turn,Band.p,Band.q,Band.dp,Band.dq] <;> fun_prop

theorem smooth_coordinates (a : Choice) (j : Signal) {δ : ℝ} (hd : 0 < δ)
    (ω : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ × ℝ => j.observe (a.angular δ z.1 (ω*z.2.1))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  change ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ =>
    j.field a δ u.1 (Real.cos (ω*u.2.1)) (Real.sin (ω*u.2.1))) z
  by_cases hn : z.1 ≠ 0
  · have hm : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => u.1) z := contDiffAt_fst
    have ht : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => ω*u.2.1) z := by fun_prop
    have hc : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => cutoff δ |u.1|) z :=
      ((contDiff_infty.mp (cutoff_smooth δ) n).contDiffAt).comp z (hm.abs hn)
    apply (j.smooth (a.orient z.1) a.ε (hc.mul ht.cos) (hc.mul ht.sin)).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hn with h | h
    · filter_upwards [hm.continuousAt.eventually (gt_mem_nhds h)] with u hu
      have h' : u.1 < 0 := hu
      simp [field,Choice.orient,h,h']
    · filter_upwards [hm.continuousAt.eventually (lt_mem_nhds h)] with u hu
      have h' : 0 < u.1 := hu
      simp [field,Choice.orient,not_lt.mpr h.le,not_lt.mpr h'.le]
  · have hc : ContinuousAt (fun u : ℝ × ℝ × ℝ => |u.1|) z := continuous_fst.continuousAt.abs
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hl : |z.1| < δ/2 := by rw [not_ne_iff.mp hn,abs_zero]; exact half_pos hd
    filter_upwards [hc.eventually (gt_mem_nhds hl)] with u hu
    exact j.vanish a hd (fun h => not_lt.mpr h.1 hu) _ _

end Signal
end Twisted.Schedule

/-!
# An autonomous flow on a complete normed space

A uniform bound on a Lipschitz vector field permits arbitrarily long
Picard intervals. Uniqueness identifies the local solutions on overlaps.
-/
namespace Twisted.Resonant
open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flow (v : E → E) where
  G : ℝ → E → E
  start : ∀ x, G 0 x = x
  joint : Continuous fun p : E × ℝ => G p.2 p.1
  ode : ∀ x t, HasDerivAt (fun s => G s x) (v (G t x)) t
  unique : ∀ (x : E) (g : ℝ → E), g 0 = x → (∀ t, HasDerivAt g (v (g t)) t) →
    ∀ t, g t = G t x

namespace Flow

variable {v : E → E} {K B : ℝ≥0}

section
variable [CompleteSpace E]

private theorem local_flow (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ B)
    (x : E) (T : ℝ) (ht : 0 < T) :
    ∃ F : E × ℝ → E,
      (∀ y ∈ closedBall x 1, F (y,0) = y ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun u => F (y,u)) (v (F (y,t))) t) ∧
      ContinuousOn F (closedBall x 1 ×ˢ Icc (-T) T) := by
  let a : ℝ≥0 := ⟨B*T+1,by positivity⟩
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ => v) t₀ x a 1 B K := by
    refine ⟨fun _ _ => hv.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ y _ => hb y,?_⟩
    simp [a,t₀]
  obtain ⟨F,hF,hc⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨F,fun y hy => ⟨(hF y hy).1,fun t h => ?_⟩,hc⟩
  exact ((hF y hy).2 t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

theorem exists_flow (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ B) :
    Nonempty (Flow v) := by
  choose F hF hc using local_flow hv hb
  let G := fun (t : ℝ) (x : E) => F x (|t|+1) (by positivity) (x,t)
  have he (x : E) (T : ℝ) (ht : 0 < T) (y : E) (hy : y ∈ closedBall x 1)
      (t : ℝ) (hs : t ∈ Ioo (-T) T) : G t y = F x T ht (y,t) := by
    let s := min T (|t|+1)
    have sh : 0 < s := by unfold s; positivity
    have lt₁ : s ≤ T := min_le_left _ _
    have lt₂ : s ≤ |t|+1 := min_le_right _ _
    have ht' : t ∈ Ioo (-s) s := abs_lt.mp (lt_min (abs_lt.mpr hs) (by linarith))
    have hf := hF y (|t|+1) (by positivity) y (mem_closedBall_self zero_le_one)
    have hg := hF x T ht y hy
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ => v) (s := fun _ => univ) (K := K) (a := -s) (b := s)
      (t₀ := 0) (f := fun u => F y (|t|+1) (by positivity) (y,u))
      (g := fun u => F x T ht (y,u))
      (fun _ _ => hv.lipschitzOnWith) ⟨by linarith,sh⟩ _ _ (hf.1.trans hg.1.symm) ht'
    · exact fun u hu => ⟨hf.2 u (Ioo_subset_Ioo (neg_le_neg lt₂) lt₂ hu),trivial⟩
    · exact fun u hu => ⟨hg.2 u (Ioo_subset_Ioo (neg_le_neg lt₁) lt₁ hu),trivial⟩
  have hzero (x : E) : G 0 x = x :=
    (hF x (|0|+1) (by positivity) x (mem_closedBall_self zero_le_one)).1
  have hder (x : E) (t : ℝ) :
      HasDerivAt (fun u => G u x) (v (G t x)) t := by
    have hpos : 0 < |t|+1 := by positivity
    have hs := abs_lt.mp (show |t| < |t|+1 by linarith)
    apply ((hF x (|t|+1) hpos x (mem_closedBall_self zero_le_one)).2 t hs).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact he x _ hpos x (mem_closedBall_self zero_le_one) u hu
  refine ⟨G,hzero,continuous_iff_continuousAt.mpr ?_,hder,?_⟩
  · rintro ⟨x,t⟩
    have hpos : 0 < |t|+1 := by positivity
    have hs := abs_lt.mp (show |t| < |t|+1 by linarith)
    have hh : closedBall x 1 ×ˢ Ioo (-(|t|+1)) (|t|+1) ∈ 𝓝 (x,t) :=
      prod_mem_nhds (closedBall_mem_nhds x zero_lt_one) (Ioo_mem_nhds hs.1 hs.2)
    apply ((hc x (|t|+1) hpos).continuousAt (mem_of_superset hh
      (prod_mono Subset.rfl Ioo_subset_Icc_self))).congr_of_eventuallyEq
    filter_upwards [hh] with q hq
    exact he x _ hpos q.1 hq.1 q.2 hq.2
  · intro x g hg hd t
    exact congrFun (ODE_solution_unique_univ
      (v := fun _ => v) (s := fun _ => univ) (f := g) (g := fun u => G u x)
      (fun _ => hv.lipschitzOnWith) (fun s => ⟨hd s,trivial⟩)
      (fun s => ⟨hder x s,trivial⟩) (hg.trans (hzero x).symm)) t

end

variable (F : Flow v)

theorem add (s t : ℝ) (x : E) : F.G (s+t) x = F.G s (F.G t x) := by
  apply F.unique _ (fun u => F.G (u+t) x) (by simp) _ s
  intro u
  simpa using (F.ode x (u+t)).scomp u ((hasDerivAt_id' u).add_const t)

theorem stationary {x : E} (hx : v x = 0) (t : ℝ) : F.G t x = x := by
  symm
  exact F.unique x (fun _ => x) rfl (fun t => hx.symm ▸ hasDerivAt_const t x) t

theorem translate (d : E) (hd : ∀ x, v (x+d) = v x) (t : ℝ) (x : E) :
    F.G t (x+d) = F.G t x + d := by
  symm
  refine F.unique _ (fun t => F.G t x + d) (by simp only [F.start]) ?_ t
  intro s
  rw [hd]
  exact (F.ode x s).add_const d
end Flow
end Twisted.Resonant

/-! Descent of the developed ODE through a covering of the annular bands. -/
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

abbrev Coord := ℝ × ℝ × ℝ

def PeriodicShift (ω : ℝ) (d : Coord) : Prop :=
  d.1 = 0 ∧ Real.cos (ω*d.2.1) = 1 ∧ Real.sin (ω*d.2.1) = 0

structure Annulus (b : Cylinder) (δ ω : ℝ) where
  pos : 0 < δ
  levelContinuous : Continuous b.clairaut
  W : Set ℝ
  wide : ∀ m, active δ m → m ∈ W
  avoids : ∀ m, m ∈ W → m ≠ 0
  project : Coord → Label
  chart : ∀ z : Coord, z.1 ∈ W → ContinuousAt project z
  level : ∀ z : Coord, z.1 ∈ W → b.clairaut (project z) = z.1
  spin : ∀ (z : Coord), z.1 ∈ W → ∀ s : ℝ, project (z+(0,0,s)) = b.φ s (project z)
  localLift : ∀ q, b.clairaut q ∈ W → ∃ U : Label → Coord, ContinuousAt U q ∧
    ∀ᶠ p in 𝓝 q, (U p).1 ∈ W ∧ project (U p) = p
  deck : ∀ z z' : Coord, z.1 ∈ W → z'.1 ∈ W → project z = project z' →
    ∃ d, PeriodicShift ω d ∧ z' = z + d ∧
      ∀ y : Coord, y.1 ∈ W → y.1 * z.1 > 0 → project (y+d) = project y

structure Generator (p : Choice) (δ ω : ℝ) (v : Coord → Coord) (F : Flow v) : Prop where
  continuous : Continuous v
  support : ∀ z : Coord, ¬active δ z.1 → v z = 0
  sign : ∀ z : Coord, z.1 ≠ 0 → ∀ t, (F.G t z).1 * z.1 > 0
  periodic : ∀ d : Coord, PeriodicShift ω d → ∀ z, v (z+d) = v z
  derivative : ∀ z t, HasDerivAt (fun u => (F.G u z).1 ^ 2)
    (Real.pi * longitude (p.angular δ (F.G t z).1 (ω*(F.G t z).2.1))) t

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  {p : Choice} {v : Coord → Coord} {F : Flow v}

open Classical in
def pick (q : Label) : Coord :=
  if h : b.clairaut q ∈ c.W then (c.localLift q h).choose q else 0

theorem pick_spec {q : Label} (h : b.clairaut q ∈ c.W) :
    (c.pick q).1 ∈ c.W ∧ c.project (c.pick q) = q := by
  rw [pick,dif_pos h]
  exact (c.localLift q h).choose_spec.2.self_of_nhds

def phase (q : Label) : ℝ := ω*(c.pick q).2.1

theorem on_chart (p : Choice) {z : Coord} (hz : z.1 ∈ c.W) (j : Signal) :
    j.observe (p.angles δ b c.phase (c.project z)) =
      j.observe (p.angular δ z.1 (ω*z.2.1)) := by
  have hc := c.level z hz
  have hw : b.clairaut (c.project z) ∈ c.W := by rw [hc]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hw
  obtain ⟨d,⟨_,hk,hs⟩,he,_⟩ := c.deck z _ hz hu hp.symm
  change j.field p δ (b.clairaut (c.project z))
    (Real.cos (ω*(c.pick (c.project z)).2.1)) (Real.sin (ω*(c.pick (c.project z)).2.1)) =
    j.field p δ z.1 (Real.cos (ω*z.2.1)) (Real.sin (ω*z.2.1))
  rw [hc,he]
  change j.field p δ z.1 (Real.cos (ω*(z.2.1+d.2.1)))
    (Real.sin (ω*(z.2.1+d.2.1))) = _
  simp [mul_add,Real.cos_add,Real.sin_add,hk,hs]

theorem zero_off (p : Choice) (j : Signal) {q : Label} (h : ¬active δ (b.clairaut q)) :
    j.observe (p.angles δ b c.phase q) = 0 :=
  j.vanish p c.pos h (Real.cos (c.phase q)) (Real.sin (c.phase q))

theorem invariant (p : Choice) (j : Signal) (s : ℝ) (q : Label) :
    j.observe (p.angles δ b c.phase (b.φ s q)) = j.observe (p.angles δ b c.phase q) := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    have h' : (c.pick q + (0,0,s) : Coord).1 ∈ c.W := by simpa using hz
    conv_lhs => rw [← he,← c.spin _ hz,c.on_chart p h']
    conv_rhs => rw [← he,c.on_chart p hz]
    simp
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    rw [c.zero_off p j hn,c.zero_off p j (by rw [b.conserved]; exact hn)]

open Classical in
def descend (F : Flow v) (t : ℝ) (q : Label) : Label :=
  if b.clairaut q ∈ c.W then c.project (F.G t (c.pick q)) else q

variable (g : Generator p δ ω v F)
include c g

theorem stays {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) : (F.G t z).1 ∈ c.W := by
  by_contra ho
  have hv := g.support (F.G t z) (fun h => ho (c.wide _ h))
  have he := F.stationary hv (-t)
  rw [← F.add,neg_add_cancel,F.start] at he
  exact ho (he ▸ hz)

theorem lift {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) :
    c.descend F t (c.project z) = c.project (F.G t z) := by
  have hc : b.clairaut (c.project z) ∈ c.W := by rw [c.level z hz]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hc
  obtain ⟨d,hd,he,hdeck⟩ := c.deck z _ hz hu hp.symm
  rw [descend,if_pos hc,he,F.translate d (g.periodic d hd),hdeck _ (c.stays g hz t) (g.sign z (c.avoids _ hz) t)]

theorem stationary {q : Label} (hq : ¬active δ (b.clairaut q)) (t : ℝ) :
    c.descend F t q = q := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec h
    have hu : ¬active δ (c.pick q).1 := by rw [← c.level _ hz,he]; exact hq
    rw [descend,if_pos h,F.stationary (g.support _ hu),he]
  · rw [descend,if_neg h]

theorem commutes (t s : ℝ) (q : Label) :
    c.descend F t (b.φ s q) = b.φ s (c.descend F t q) := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec h
    have h' : (c.pick q + (0,0,s) : Coord).1 ∈ c.W := by simpa using hz
    have hd : PeriodicShift ω (0,0,s) := ⟨rfl,by simp,by simp⟩
    conv_lhs => rw [← he,← c.spin _ hz,c.lift g h',F.translate _ (g.periodic _ hd),
      c.spin _ (c.stays g hz t)]
    conv_rhs => rw [← he,c.lift g hz]
  · have hn : ¬active δ (b.clairaut q) := fun a => h (c.wide _ a)
    rw [c.stationary g hn,c.stationary g (by rw [b.conserved]; exact hn)]

end Annulus
end Twisted.Schedule

/-! From the lifted ODE to the isotopy, including simultaneous bounds on
the two time derivatives. -/
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  {p : Choice} {v : Coord → Coord} {F : Flow v}

theorem glue {D : Type*} [TopologicalSpace D]
    (H : ℝ × Label → D) (K : ℝ × Coord → D) (B : ℝ × Label → D)
    (hB : Continuous B)
    (hK : ∀ t (z : Coord), z.1 ∈ c.W → ContinuousAt K (t,z))
    (hIn : ∀ t (z : Coord), z.1 ∈ c.W → H (t,c.project z) = K (t,z))
    (hOut : ∀ t q, ¬active δ (b.clairaut q) → H (t,q) = B (t,q)) :
    Continuous H := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,q⟩
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨U,hU,he⟩ := c.localLift q hq
    have hu : ContinuousAt (fun x : ℝ × Label => (x.1,U x.2)) (t,q) :=
      continuousAt_fst.prodMk (hU.comp (f := Prod.snd) continuousAt_snd)
    apply ((hK t (U q) he.self_of_nhds.1).comp
      (f := fun x : ℝ × Label => (x.1,U x.2)) (x := (t,q)) hu).congr
    filter_upwards [(continuousAt_snd (p := (t,q))).eventually he] with y hy
    exact ((hIn y.1 (U y.2) hy.1).symm.trans (congrArg (fun z => H (y.1,z)) hy.2))

  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    have hs : IsClosed {x : Label | active δ (b.clairaut x)} :=
      isClosed_Icc.preimage c.levelContinuous.abs
    have h : ∀ᶠ x in 𝓝 q, ¬active δ (b.clairaut x) :=
      hs.isOpen_compl.mem_nhds hn
    apply hB.continuousAt.congr
    filter_upwards [(continuousAt_snd (p := (t,q))).eventually h] with y hy
    exact (hOut y.1 y.2 hy).symm

def signal (p : Choice) (δ ω : ℝ) (j : Signal) (z : Coord) : ℝ :=
  j.observe (p.angular δ z.1 (ω*z.2.1))

variable (g : Generator p δ ω v F)
include c g

theorem joint : Continuous (fun x : ℝ × Label => c.descend F x.1 x.2) := by
  refine c.glue _ (fun y => c.project (F.G y.1 y.2)) Prod.snd continuous_snd ?_
    (fun t _ h => c.lift g h t) (fun t _ hn => c.stationary g hn t)
  intro t z hz
  have hc : Continuous (fun y : ℝ × Coord => F.G y.1 y.2) :=
    F.joint.comp continuous_swap
  exact (c.chart _ (c.stays g hz t)).comp
    (f := fun y : ℝ × Coord => F.G y.1 y.2) (x := (t,z)) hc.continuousAt

theorem start (q : Label) : c.descend F 0 q = q := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [descend,if_pos hq,F.start,he]
  · exact c.stationary g (fun h => hq (c.wide _ h)) 0

theorem represented (j : Signal) {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) :
    j.observe (p.angles δ b c.phase (c.descend F t (c.project z))) =
      signal p δ ω j (F.G t z) := by
  rw [c.lift g hz,c.on_chart p (c.stays g hz t)]
  rfl

omit g in
theorem continuous_signal (j : Signal) :
    Continuous (fun q => j.observe (p.angles δ b c.phase q)) := by
  have hc : Continuous (fun x : ℝ × Label => j.observe (p.angles δ b c.phase x.2)) :=
    c.glue _ (fun x => signal p δ ω j x.2) (fun _ => 0) continuous_const
      (fun _ _ _ => ((j.smooth_coordinates p c.pos ω 0).continuous.comp continuous_snd).continuousAt)
      (fun _ _ h => c.on_chart p h j) (fun _ _ hn => c.zero_off p j hn)
  exact hc.comp (Continuous.prodMk_right 0)

omit c g in
theorem rate {δ : ℝ} (hd : 0 < δ) (ω : ℝ) (p : Choice) (j : Signal)
    (F : Flow v) (z : Coord) (t : ℝ) :
    HasDerivAt (fun u => signal p δ ω j (F.G u z))
      (fderiv ℝ (signal p δ ω j) (F.G t z) (v (F.G t z))) t := by
  have he : ContDiff ℝ 1 (signal p δ ω j) := j.smooth_coordinates p hd ω 1
  exact ((he.differentiable le_rfl) (F.G t z)).hasFDerivAt.comp_hasDerivAt t (F.ode z t)

theorem diff (j : Signal) (q : Label) :
    Differentiable ℝ (fun t => j.observe (p.angles δ b c.phase (c.descend F t q))) := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [← he]
    simp_rw [c.represented g j hz]
    exact fun t => (rate c.pos ω p j F _ t).differentiableAt
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    simp_rw [c.stationary g hn]
    exact differentiable_const _

theorem time_continuous (j : Signal) :
    Continuous (fun x : ℝ × Label =>
      deriv (fun t => j.observe (p.angles δ b c.phase (c.descend F t x.2))) x.1) := by
  let f := signal p δ ω j
  let ψ := fun y : ℝ × Coord => F.G y.1 y.2
  have hp : Continuous ψ := F.joint.comp continuous_swap
  have hf : ContDiff ℝ 1 f := j.smooth_coordinates p c.pos ω 1
  have hk := ((hf.continuous_fderiv le_rfl).comp hp).clm_apply (g.continuous.comp hp)
  refine c.glue _ (fun y => fderiv ℝ f (ψ y) (v (ψ y))) (fun _ => 0)
    continuous_const (fun _ _ _ => hk.continuousAt) ?_ ?_
  · intro t z hz
    simp only [c.represented g j hz]
    exact (rate c.pos ω p j F z t).deriv
  · intro t q hq
    simp [c.stationary g hq]

theorem level_rate (q : Label) (t : ℝ) :
    HasDerivAt (fun u => b.clairaut (c.descend F u q)^2)
      (Real.pi * longitude (p.angles δ b c.phase (c.descend F t q))) t := by
  change HasDerivAt _ (Real.pi * Signal.transfer.observe
    (p.angles δ b c.phase (c.descend F t q))) t
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [← he,c.represented g .transfer hz]
    simp_rw [c.lift g hz,fun u => c.level _ (c.stays g hz u)]
    exact g.derivative _ t
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    simp_rw [c.stationary g hn,c.zero_off p .transfer hn,mul_zero]
    exact hasDerivAt_const _ _

def isotopy (g : Generator p δ ω v F) : Isotopy b (p.angles δ b c.phase) where
  G := c.descend F
  start := c.start g
  commutes := c.commutes g
  continuousG := fun t => (c.joint g).comp (Continuous.prodMk_right t)
  continuousLevel := c.levelContinuous
  continuousLeft := c.continuous_signal (p := p) .left
  continuousRight := c.continuous_signal (p := p) .right
  invLeft := c.invariant p .left
  invRight := c.invariant p .right
  level := c.level_rate g
  diffTransfer := c.diff g .transfer
  diffRight := c.diff g .right

theorem jets : JetContinuity (c.isotopy g) :=
  ⟨(c.time_continuous g .transfer).continuousOn, (c.time_continuous g .right).continuousOn⟩

theorem select (C R : ℝ) : Nonempty (Speeds (c.isotopy g) p C R) :=
  (c.jets g).select p C R

end Annulus
end Twisted.Schedule

/-! Section 12 assembly. One may replace the values of Q off the open
cylinder. The change commutes with RoundLimit and makes the closed-interval
bound a consequence of the open bound and compactness of the band jets. -/
namespace Twisted.Schedule
open Atlas Hopf Motion Weighted LabelExtension BandRealization Filter Topology

/-- Set the scale and choose representatives of the two irrelevant endpoint
values of Q. All metric and tensor fields are unchanged. -/
def stage (d : Data) (a : Choice) (C : ℝ) : Data := by
  classical
  exact {d with
    scale := a.scale C
    Q := fun t q => if regular t then d.Q t q else -(a.scale C * d.band t q)}

namespace stage
variable {d : Data} {a : Choice} {C : ℝ}

theorem on_regular {t : ℝ} (h : regular t) :
    (stage d a C).Q t = d.Q t := by
  funext q
  simp [stage,h]

theorem off_regular {t : ℝ} (h : ¬regular t) (q : Label) :
    (stage d a C).Q₁ t q = 0 := by simp [Data.Q₁,stage,h,Data.band]

theorem radial (h : OpenRadial d.Q C) : OpenRadial (stage d a C).Q C where
  bound := by intro t ht q; rw [on_regular ht]; exact h.bound t ht q
  radial := by
    intro q
    exact (h.radial q).congr (fun t ht => congrFun (on_regular ht) q)
  transverse := by intro t ht; rw [on_regular ht]; exact h.transverse t ht

theorem round {I : Type*} {L : Filter I} {D : I → Data} {u : I → Choice} {d₀ : Data}
    (h : RoundLimit L D d₀ C) :
    RoundLimit L (fun i => stage (D i) (u i) C) d₀ C where
  radial := h.radial.mono (fun _ hi => radial hi)
  source := by
    intro t ht q
    refine (h.source t ht q).congr ?_
    intro z
    exact congrFun (on_regular ht).symm z.2
  flow := h.flow
  clairaut := h.clairaut

theorem calc_regular {κ M : ℝ} (h : RegularCalculation d κ M) :
    RegularCalculation (stage d a C) κ M := by
  intro c x hx hw he
  obtain ⟨t,q,G,A,B,ht,hpoint,hg,hQ,hlin,hrest⟩ := h c x hx hw he
  refine ⟨t,q,G,A,B,ht,hpoint,hg,?_,hlin,hrest⟩
  rw [on_regular ht]
  exact hQ

def model (m : Background.Model d) : Background.Model (stage d a C) :=
  ⟨m.inv,m.initial,m.N,m.large,m.latitudeCut,m.ψ,m.ε,m.width,m.εpos,m.width_pos,m.mix,
    m.component,m.metricFormula,m.flatPair⟩

def band (r : RawBand d) : RawBand (stage d a C) :=
  ⟨r.B,r.xx,r.tt,r.tx⟩

theorem bounded (h : OpenRadial d.Q C) (r : RawBand d) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |(stage d a C).Q₁ t q| ≤ K := by
  obtain ⟨K,hK,hbd⟩ := r.bounded
  refine ⟨|C| + |a.scale C| * K,?_⟩
  intro t _ q
  by_cases ht : regular t
  · unfold Data.Q₁
    rw [on_regular ht]
    refine (abs_add_le _ _).trans (add_le_add ((h.bound t ht q).trans (le_abs_self _)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbd t ht q) (abs_nonneg _)
  · rw [off_regular ht,abs_zero]
    positivity

theorem regularity (h : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q) regularLabels)
    (r : RawBand d) (n : ℕ) :
    ContDiffOn ℝ n (onLabel (stage d a C).Q₁) regularLabels := by
  have hu := (h n).add ((contDiffOn_const (c := a.scale C)).mul (r.smooth n))
  apply hu.congr
  rintro ⟨t,x⟩ hp
  let q : Label := ⟨x,hp.2⟩
  change onLabel _ (t,q.val) = onLabel d.Q (t,q.val) + a.scale C * onLabel d.band (t,q.val)
  rw [onLabel_eq,onLabel_eq,onLabel_eq,Data.Q₁,on_regular hp.1]
  rfl

end stage

/-- Geometric inputs independent of the selection of the quantitative
bounds. The only smoothness hypothesis on Q concerns Q itself. -/
structure Geometry (d : Data) where
  model : Background.Model d
  first : Variation d.h₁
  band : Variation d.kBand
  A : ℝ → Label ≃ Label
  charts : AngularCharts d.b A
  forward : AngularCharts.SmoothForward A
  backward : AngularCharts.SmoothInverse A
  velocities : AngularCharts.ChosenVelocities d.b A
  κ : ℝ
  M : ℝ
  pos : 0 < κ
  nonneg : 0 ≤ M
  coframes : Adapted d.g d.h₁ κ M
  regular : RegularCalculation d κ M
  smoothQ : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q) regularLabels

/-- Pole values and first jets at the scheduled amplitude. -/
structure EndJets (d : Data) (a : Choice) (C : ℝ) where
  ζ : Label → ℝ
  g : Isotopy d.b (a.angles d.δ d.b ζ)
  R : ℝ
  s : Speeds g a C R
  r : RawBand d
  left : ∀ q, r.B.value 0 q = s.L * d.b.clairaut q ^ 2
  right : ∀ q, r.B.value Real.pi q = s.L * d.b.clairaut (g.G (1/s.L) q) ^ 2
  poles : ∀ i q, PoleData i (g.source s.L i q)
    (fun t => r.tensor.jet i (d.b.φ t q))

theorem build {d : Data} {a : Choice} {C δ : ℝ}
    (h : Geometry d) (p : EndJets d a C)
    (hq : OpenRadial d.Q C) (hδ : d.δ ≤ δ) :
    Nonempty (Weighted.Construction (stage d a C) C δ) := by
  obtain ⟨K,hK⟩ := stage.bounded (a := a) hq p.r
  exact ⟨{
    model := stage.model h.model
    first := h.first
    band := h.band
    A := h.A
    charts := h.charts
    forward := h.forward
    backward := h.backward
    velocities := h.velocities
    κ := h.κ
    M := h.M
    pos := h.pos
    nonneg := h.nonneg
    coframes := h.coframes
    regular := stage.calc_regular h.regular
    budget := a.budget C _ rfl
    angles := a.angles d.δ d.b p.ζ
    isotopy := p.g
    tangential := (stage.band p.r).tensor
    amplitude := p.s.L
    speed₀ := p.s.M
    speedπ := p.s.P
    modes := p.s.modes (d := stage d a C) (ζ := p.ζ) (stage.band p.r).tensor rfl
      p.left p.right p.r.jets p.poles
    bound := K
    uniform := hK
    regularity := stage.regularity h.smoothQ p.r
    low := le_rfl
    controlled := a.controlled C _ rfl
    radius := hδ }⟩

theorem family {D : ℕ → Data} {u : ℕ → Choice} {d₀ : Data} {C δ : ℝ}
    (h : RoundLimit atTop D d₀ C)
    (p : ∃ᶠ n in atTop, Nonempty (Geometry (D n)) ∧
      Nonempty (EndJets (D n) (u n) C) ∧ (D n).δ ≤ δ) :
    FamilyAt d₀ δ := by
  refine ⟨fun n => stage (D n) (u n) C,C,stage.round h,?_⟩
  apply (p.and_eventually h.radial).mono
  rintro n ⟨⟨⟨hn⟩,⟨pn⟩,hδ⟩,hq⟩
  exact build hn pn hq hδ

end Twisted.Schedule

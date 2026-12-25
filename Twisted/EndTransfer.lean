import Twisted.Construction

/-!
# Persistence of the end estimates

The radial variables can be discontinuous at the two poles.  On the open
interval a common bound and separate continuity suffice for continuity of
both moments by dominated convergence.  Joint continuity of the flow then
gives continuity of the full one-period average.  A single compactness
argument makes the estimate uniform in the datum, the label and the two
signs.  The round datum is used only on the three special levels.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory Filter Topology

/-- Variables in X can include both the deformation parameter and the label. -/
structure OpenRadial {X : Type*} [TopologicalSpace X] (F : ℝ → X → ℝ) (C : ℝ) : Prop where
  bound : ∀ t, regular t → ∀ x, |F t x| ≤ C
  radial : ∀ x, ContinuousOn (fun t => F t x) (Set.Ioo 0 Real.pi)
  transverse : ∀ t, regular t → Continuous (F t)

namespace OpenRadial
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : ℝ → X → ℝ} {C : ℝ}

theorem pullback (h : OpenRadial F C) {f : Y → X} (hf : Continuous f) :
    OpenRadial (fun t y => F t (f y)) C :=
  ⟨fun t ht y => h.bound t ht (f y), fun y => h.radial (f y),
   fun t ht => (h.transverse t ht).comp hf⟩

theorem weighted (h : OpenRadial F C) (i : Side) (x : X)
    (t : ℝ) (ht : t ∈ Set.Ioo 0 Real.pi) :
    ‖weight i t * F t x‖ ≤ C := by
  have h0 := div_nonneg ht.1.le Real.pi_pos.le
  have h1 := (div_le_one Real.pi_pos).mpr ht.2.le
  have hw : |weight i t| ≤ 1 := by
    cases i <;> simp only [weight, abs_le] <;> constructor <;> linarith
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (h.bound t ht x)

theorem weightedMeasurable (h : OpenRadial F C) (i : Side) (x : X) :
    AEStronglyMeasurable (fun t => weight i t * F t x)
      (volume.restrict (Set.Ioo 0 Real.pi)) :=
  ((radial_weight_continuous i).continuousOn.mul (h.radial x)).aestronglyMeasurable
    measurableSet_Ioo

theorem integrable (h : OpenRadial F C) (i : Side) (x : X) :
    IntervalIntegrable (fun t => weight i t * F t x) volume 0 Real.pi := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
  have hc : IntegrableOn (fun _ : ℝ => C) (Set.Ioo 0 Real.pi) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  apply Integrable.mono' hc (h.weightedMeasurable i x)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact h.weighted i x t ht

theorem continuous [FirstCountableTopology X] (h : OpenRadial F C) (i : Side) :
    Continuous (fun x => ∫ t in (0:ℝ)..Real.pi, weight i t * F t x) := by
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply continuous_of_dominated (F := fun x t => weight i t * F t x)
    (bound := fun _ => C) (h.weightedMeasurable i)
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h.weighted i x t ht
  · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact continuous_const.mul (h.transverse t ht)

theorem estimate (h : OpenRadial F C) (i : Side) (x : X) :
    |∫ t in (0:ℝ)..Real.pi, weight i t * F t x| ≤ C * Real.pi := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← Real.norm_eq_abs]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (h.weighted i x)
  rwa [Real.volume_real_Ioo, sub_zero, max_eq_left Real.pi_pos.le] at hb

theorem lower {G : FieldOnCylinder} (h : OpenRadial G C) {B : ℝ} (hb : C * Real.pi ≤ B)
    (i : Side) (q : Label) : -B ≤ moment i G q :=
  (abs_le.mp ((h.estimate i q).trans hb)).1

end OpenRadial

theorem abs_roundClairaut_le (q : Label) : |roundClairaut q| ≤ 1 := by
  have h := q.property
  simp [Fin.sum_univ_succ] at h
  unfold roundClairaut
  rw [abs_le]
  constructor <;> linarith only [h, sq_nonneg (q.val 0), sq_nonneg (q.val 1),
    sq_nonneg (q.val 2), sq_nonneg (q.val 3)]

variable {P : Type*} [TopologicalSpace P]

/-- An abstract uniformity argument for two continuous observables A.
Both signs and both end regions use exactly the same constants. -/
theorem joint_end_transfer (p₀ : P) (m : P × Label → ℝ) (A : Side → P × Label → ℝ)
    (hm : Continuous m) (hA : ∀ i, Continuous (A i))
    (hm₀ : ∀ q, m (p₀,q) = roundClairaut q)
    (hA₀ : ∀ q, special q → 1/2 < A .minus (p₀,q) ∧ 1/2 < A .plus (p₀,q)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ᶠ p in 𝓝 p₀, ∀ q,
      (|m (p,q)| ≤ δ ∨ 1 - δ ≤ |m (p,q)|) → ∀ i, 1/2 < A i (p,q) := by
  letI : CompactSpace Label := compact_labels
  let proj : (P × ℝ) × Label → P × Label := fun z => (z.1.1,z.2)
  let radius : (P × ℝ) × Label → ℝ := fun z => z.1.2
  let good := {z : (P × ℝ) × Label |
    (1/2 < A .minus (proj z) ∧ 1/2 < A .plus (proj z)) ∨
    (radius z < |m (proj z)| ∧ |m (proj z)| < 1 - radius z)}
  have hc : Continuous proj := continuous_fst.fst.prodMk continuous_snd
  have hd : Continuous radius := continuous_fst.snd
  have hg : IsOpen good := by
    exact ((isOpen_lt continuous_const ((hA .minus).comp hc)).inter
      (isOpen_lt continuous_const ((hA .plus).comp hc))).union
      ((isOpen_lt hd (hm.comp hc).abs).inter
        (isOpen_lt (hm.comp hc).abs (continuous_const.sub hd)))
  have hs : ({(p₀, (0:ℝ))} : Set (P × ℝ)) ×ˢ (Set.univ : Set Label) ⊆ good := by
    rintro ⟨y,q⟩ ⟨hy,_⟩
    change y = (p₀,(0:ℝ)) at hy
    subst y
    by_cases hq : special q
    · exact Or.inl (hA₀ q hq)
    right
    change 0 < |m (p₀,q)| ∧ |m (p₀,q)| < 1 - 0
    rw [hm₀, sub_zero]
    refine ⟨abs_pos.mpr (fun he => hq (Or.inl he)), ?_⟩
    exact lt_of_le_of_ne (abs_roundClairaut_le q)
      (fun he => hq (Or.inr ((abs_eq zero_le_one).mp he)))
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hg hs
  obtain ⟨u,hpu,v,hv0,hprod⟩ :=
    mem_nhds_prod_iff.mp (hU.mem_nhds (hu (Set.mem_singleton (p₀,(0:ℝ)))))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hv0
  let δ := min (ε/2) (1/8)
  have hd0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hd1 : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hdv : δ ∈ v := by
    apply hball
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd0]
  refine ⟨δ,hd0,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  filter_upwards [hpu] with p hp
  intro q hq i
  have hh : ((p,δ),q) ∈ good :=
    hsub ⟨hprod ⟨hp,hdv⟩,hv (Set.mem_univ q)⟩
  rcases hh with h | h
  · cases i
    · exact h.1
    · exact h.2
  · rcases hq with hl | hr
    · exact False.elim ((not_lt.mpr hl) h.1)
    · exact False.elim ((not_lt.mpr hr) h.2)

/-- The interval is fixed even when the perturbed flow is not periodic. -/
def periodMean (d : Data) (i : Side) (q : Label) : ℝ :=
  (∫ t in (0:ℝ)..(2 * Real.pi), moment i d.Q (d.b.φ t q)) / (2 * Real.pi)

/-- Choose the radius separately from the background. This permits the
latitude cutoff and high frequency tensors to be selected afterwards. -/
def EndMargin (d : Data) (δ : ℝ) : Prop :=
  ∀ q, (|d.b.clairaut q| ≤ δ ∨ 1 - δ ≤ |d.b.clairaut q|) →
    ∀ i, 1/2 < periodMean d i q

theorem EndMargin.mono {d : Data} {δ δ' : ℝ} (h : EndMargin d δ)
    (hle : δ' ≤ δ) : EndMargin d δ' := by
  intro q hq
  apply h q
  exact hq.imp (fun hl => hl.trans hle) (fun hr => (sub_le_sub_left hle 1).trans hr)

theorem EndMargin.window {d : Data} {δ c : ℝ} (h : EndMargin d δ)
    (hd : d.δ ≤ δ) (hc : c ≤ 1/2) (i : Side) : endWindow d (moment i d.Q) c :=
  fun q hq => hc.trans ((h.mono hd) q hq i).le

/-- No continuity in the background parameter is required at the poles. -/
structure NearRound (d : P → Data) (p₀ : P) (C : ℝ) (r : Reference) : Prop where
  radial : OpenRadial (fun t (x : P × Label) => (d x.1).Q t x.2) C
  flow : Continuous (fun z : (P × Label) × ℝ => (d z.1.1).b.φ z.2 z.1.2)
  clairaut : Continuous (fun z : P × Label => (d z.1).b.clairaut z.2)
  round : ∀ q, (d p₀).b.clairaut q = roundClairaut q
  reference : ∀ q, special q → ∀ i, periodMean (d p₀) i q = r.value i q

namespace NearRound
variable {d : P → Data} {p₀ : P} {C : ℝ} {r : Reference}

theorem atParameter (h : NearRound d p₀ C r) (p : P) : OpenRadial (d p).Q C :=
  h.radial.pullback (Continuous.prodMk_right p)

variable [FirstCountableTopology P]

theorem continuousMoment (h : NearRound d p₀ C r) (i : Side) :
    Continuous (fun z : P × Label => moment i (d z.1).Q z.2) :=
  h.radial.continuous i

theorem continuousAverage (h : NearRound d p₀ C r) (i : Side) :
    Continuous (fun z : P × Label => periodMean (d z.1) i z.2) := by
  let f : P × Label → ℝ → ℝ := fun z t =>
    moment i (d z.1).Q ((d z.1).b.φ t z.2)
  have hc : Continuous (Function.uncurry f) :=
    (h.continuousMoment i).comp (continuous_fst.fst.prodMk h.flow)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hc 0 (2 * Real.pi)).div_const _

theorem transfer (h : NearRound d p₀ C r) (hr : Matched r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ᶠ p in 𝓝 p₀, EndMargin (d p) δ := by
  apply joint_end_transfer p₀ (fun z : P × Label => (d z.1).b.clairaut z.2)
    (fun i (z : P × Label) => periodMean (d z.1) i z.2)
    h.clairaut h.continuousAverage h.round
  intro q hq
  rw [h.reference q hq .minus, h.reference q hq .plus]
  exact hr q hq

end NearRound

/-- The round radius can be chosen before specifying *any* deformation
family. The only computation of the round mean is on the special levels. -/
theorem reference_radius {d₀ : Data} {C : ℝ} {r : Reference}
    (hQ : OpenRadial d₀.Q C) (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hRef : ∀ q, special q → ∀ i, periodMean d₀ i q = r.value i q) (hr : Matched r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ EndMargin d₀ (2 * δ) := by
  have cm : Continuous d₀.b.clairaut := by
    rw [funext hm]
    unfold roundClairaut
    have cp (i : Fin 4) : Continuous (fun q : Label => q.val i ^ 2) :=
      ((continuous_apply i).comp continuous_subtype_val).pow 2
    exact (((cp 0).sub (cp 1)).sub (cp 2)).add (cp 3)
  have h : NearRound (fun _ : Unit => d₀) () C r :=
    ⟨hQ.pullback continuous_snd, d₀.b.continuousFlow.comp
      (continuous_snd.prodMk continuous_fst.snd), cm.comp continuous_snd, hm, hRef⟩
  obtain ⟨δ,hδ,hs,hgood⟩ := h.transfer hr
  refine ⟨δ/2, half_pos hδ, (half_lt_self hδ).trans hs, ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hgood.self_of_nhds

/-- With the round radius fixed first, perturbations may depend on it.
The proof uses neither period bounds nor recurrence at perturbed levels. -/
theorem NearRound.fixedTransfer [FirstCountableTopology P]
    {d : P → Data} {p₀ : P} {C δ : ℝ} {r : Reference}
    (h : NearRound d p₀ C r) (hδ : 0 < δ) (h₀ : EndMargin (d p₀) (2 * δ)) :
    ∀ᶠ p in 𝓝 p₀, EndMargin (d p) δ := by
  letI : CompactSpace Label := compact_labels
  let A : Side → P × Label → ℝ := fun i z => periodMean (d z.1) i z.2
  let m : P × Label → ℝ := fun z => (d z.1).b.clairaut z.2
  let good := {z : P × Label | (1/2 < A .minus z ∧ 1/2 < A .plus z) ∨
    (δ < |m z| ∧ |m z| < 1 - δ)}
  have hg : IsOpen good :=
    ((isOpen_lt continuous_const (h.continuousAverage .minus)).inter
      (isOpen_lt continuous_const (h.continuousAverage .plus))).union
    ((isOpen_lt continuous_const h.clairaut.abs).inter
      (isOpen_lt h.clairaut.abs continuous_const))
  have hs : ({p₀} : Set P) ×ˢ (Set.univ : Set Label) ⊆ good := by
    rintro ⟨p,q⟩ ⟨hp,_⟩
    change p = p₀ at hp
    subst p
    by_cases hq : δ < |m (p₀,q)| ∧ |m (p₀,q)| < 1 - δ
    · exact Or.inr hq
    have hend : |m (p₀,q)| ≤ δ ∨ 1 - δ ≤ |m (p₀,q)| :=
      (not_and_or.mp hq).imp le_of_not_gt le_of_not_gt
    have hk := h₀.mono (show δ ≤ 2 * δ by linarith) q hend
    exact Or.inl ⟨hk .minus, hk .plus⟩
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hg hs
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton p₀))] with p hp
  intro q hq i
  have hh : (p,q) ∈ good := hsub ⟨hp,hv (Set.mem_univ q)⟩
  rcases hh with h | h
  · cases i
    · exact h.1
    · exact h.2
  · rcases hq with hl | hr
    · exact False.elim ((not_lt.mpr hl) h.1)
    · exact False.elim ((not_lt.mpr hr) h.2)

open LabelExtension

/-- The final source is smooth on the regular label cylinder and has the
pointwise bound used in the trimming estimate. -/
theorem RegularSource.openQ₂ {d : Data} {b : Budget d} (h : RegularSource d)
    (ht : TrimControl d b) : ∃ M : ℝ, OpenRadial d.Q₂ M := by
  obtain ⟨_,M,_,_,_,_,_,hb⟩ := ht.strips
  have hc := (h 0).continuousOn
  refine ⟨M, fun t ht => hb t ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
  · intro q
    have hk : Set.MapsTo (fun t => (t,q.val)) (Set.Ioo 0 Real.pi) regularLabels :=
      fun _ hreg => ⟨hreg,q.property⟩
    simpa only [Function.comp_def, onLabel_eq] using
      hc.comp (Continuous.prodMk_left q.val).continuousOn hk
  · intro t ht
    have hk : Continuous (fun q : Label => (t,q.val)) :=
      continuous_const.prodMk continuous_subtype_val
    simpa only [Function.comp_def, onLabel_eq] using
      hc.comp_continuous hk (fun q => ⟨ht,q.property⟩)

/-- No independent estimate or continuity assumption on the band tensor
is needed for its moments. The bound need not be uniform in the frequency. -/
theorem RegularSource.openBand {d : Data} {b : Budget d} {C : ℝ}
    (h : RegularSource d) (ht : TrimControl d b) (hQ : OpenRadial d.Q C) :
    ∃ B : ℝ, OpenRadial d.band B := by
  obtain ⟨M,hM⟩ := h.openQ₂ ht
  have hc := ht.conformal.continuous₂
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have he : d.band = fun t q =>
      ((d.Q₂ t q - d.Q t q) + deriv (deriv d.F) t) / d.scale := by
    funext t q
    rw [eq_div_iff b.scale_pos.ne']
    unfold Data.Q₂ Data.Q₁
    ring
  rw [he]
  refine ⟨(M + C + D) / d.scale, ?_, ?_, ?_⟩
  · intro t ht q
    rw [abs_div, abs_of_pos b.scale_pos]
    have hd := hD t ⟨ht.1.le, ht.2.le⟩
    rw [Real.norm_eq_abs] at hd
    apply div_le_div_of_nonneg_right _ b.scale_pos.le
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (hM.bound t ht q) (hQ.bound t ht q))) hd)
  · intro q
    exact (((hM.radial q).sub (hQ.radial q)).add hc.continuousOn).div_const _
  · intro t ht
    exact (((hM.transverse t ht).sub (hQ.transverse t ht)).add continuous_const).div_const _

/-- Data still needed after transferring the reference inequalities. -/
structure BandAndTrim (d : Data) (b : Budget d) (a : Label → Angular) : Prop where
  source : RegularSource d
  cutoff : CutoffData d
  glue : ∀ q, (a q).Controlled b.gain b.err
  amplitude : ∀ q, d.middle q → (a q).size = 1
  angularContinuous : ∀ i, Continuous (fun q => (a q).value i)
  angularInvariant : ∀ i t q, (a (d.b.φ t q)).value i = (a q).value i
  prefixes : ∀ i, smallPrefixes d.b (bandError d a i)
  trim : TrimControl d b

theorem EndMargin.inputs {d : Data} {r : Reference} {b : Budget d} {a : Label → Angular}
    {C δ : ℝ} (h : EndMargin d δ) (hδ : d.δ ≤ δ) (hQ : OpenRadial d.Q C)
    (hl : b.low ≤ 1/2) (hb : C * Real.pi ≤ b.bound) (ht : BandAndTrim d b a) :
    InputBounds d r b a := by
  obtain ⟨_,hB⟩ := ht.source.openBand ht.trim hQ
  exact ⟨hQ.continuous, hB.continuous, ht.source, ht.cutoff, hQ.integrable, hB.integrable,
    fun _ => h.window hδ hl, hQ.lower hb, ht.glue, ht.amplitude, ht.angularContinuous,
    ht.angularInvariant, ht.prefixes, ht.trim⟩

/-- The later choices of scale, cutoff, angles, band and radius may vary.
Only the cylinder and Q are retained from the preliminary family. -/
def SupportsInputs (d : Data) (r : Reference) (C δ : ℝ) : Prop :=
  ∀ (e : Data) (b : Budget e) (a : Label → Angular), e.b = d.b → e.Q = d.Q →
    e.δ ≤ δ → b.low ≤ 1/2 → C * Real.pi ≤ b.bound →
    BandAndTrim e b a → InputBounds e r b a

theorem EndMargin.supports {d : Data} {r : Reference} {C δ : ℝ} (h : EndMargin d δ)
    (hQ : OpenRadial d.Q C) : SupportsInputs d r C δ := by
  intro e b a hb he hδ hl hc ht
  have hm : EndMargin e δ := by
    unfold EndMargin periodMean
    rw [he,hb]
    exact h
  exact hm.inputs hδ (he.symm ▸ hQ) hl hc ht

namespace NearRound
variable [FirstCountableTopology P] {d : P → Data} {p₀ : P} {C δ : ℝ} {r : Reference}

theorem inputs (h : NearRound d p₀ C r) (hr : ReferenceFacts r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ᶠ p in 𝓝 p₀, SupportsInputs (d p) r C δ := by
  obtain ⟨δ,hδ,hs,he⟩ := h.transfer (reference_margin hr)
  refine ⟨δ,hδ,hs,?_⟩
  filter_upwards [he] with p hp
  exact hp.supports (h.atParameter p)

theorem fixedInputs (h : NearRound d p₀ C r) (hδ : 0 < δ)
    (h₀ : EndMargin (d p₀) (2 * δ)) :
    ∀ᶠ p in 𝓝 p₀, SupportsInputs (d p) r C δ := by
  filter_upwards [h.fixedTransfer hδ h₀] with p hp
  exact hp.supports (h.atParameter p)

end NearRound

/-! ## Simultaneous limits without continuous families

The filter can encode joint limits of the frequency, collar width and
gluing data. Neither a topology on I nor a choice of a round index is
needed. Flow convergence is required only at each fixed time in (0,2π).
-/

variable {I : Type*} {L : Filter I}

theorem eventually_all_labels {R : I → Label → Prop}
    (h : ∀ q, ∀ᶠ z in L ×ˢ 𝓝 q, R z.1 z.2) : ∀ᶠ p in L, ∀ q, R p q := by
  letI : CompactSpace Label := compact_labels
  suffices ∀ᶠ p in L, ∀ q ∈ (Set.univ : Set Label), R p q by simpa
  apply isCompact_univ.induction_on (p := fun s => ∀ᶠ p in L, ∀ q ∈ s, R p q)
  · exact Eventually.of_forall (fun _ q hq => False.elim hq)
  · intro s t hst ht
    filter_upwards [ht] with p hp
    exact fun q hq => hp q (hst hq)
  · intro s t hs ht
    filter_upwards [hs, ht] with p hps hpt
    exact fun q hq => hq.elim (hps q) (hpt q)
  · intro q _
    obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_prod_iff.mp (h q)
    refine ⟨v,mem_nhdsWithin_of_mem_nhds hv,?_⟩
    filter_upwards [hu] with p hp
    exact fun y hy => hsub (show (p,y) ∈ u ×ˢ v from ⟨hp,hy⟩)

structure RoundLimit (L : Filter I) (d : I → Data) (d₀ : Data) (C : ℝ) : Prop where
  radial : ∀ᶠ p in L, OpenRadial (d p).Q C
  source : ∀ t, regular t → ∀ q : Label,
    Tendsto (fun z : I × Label => (d z.1).Q t z.2) (L ×ˢ 𝓝 q) (𝓝 (d₀.Q t q))
  flow : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), ∀ q : Label,
    Tendsto (fun z : I × Label => (d z.1).b.φ t z.2) (L ×ˢ 𝓝 q) (𝓝 (d₀.b.φ t q))
  clairaut : ∀ q : Label, Tendsto (fun z : I × Label => (d z.1).b.clairaut z.2)
    (L ×ˢ 𝓝 q) (𝓝 (d₀.b.clairaut q))

namespace RoundLimit
variable [L.IsCountablyGenerated] {d : I → Data} {d₀ : Data} {C : ℝ}

theorem moments (h : RoundLimit L d d₀ C) (i : Side) (q : Label) :
    Tendsto (fun z : I × Label => moment i (d z.1).Q z.2)
      (L ×ˢ 𝓝 q) (𝓝 (moment i d₀.Q q)) := by
  simp only [moment, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hg : ∀ᶠ z in L ×ˢ 𝓝 q, OpenRadial (d z.1).Q C := tendsto_fst.eventually h.radial
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun z : I × Label => fun t => weight i t * (d z.1).Q t z.2) (fun _ => C)
  · filter_upwards [hg] with z hz
    exact hz.weightedMeasurable i z.2
  · filter_upwards [hg] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hz.weighted i z.2 t ht
  · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact tendsto_const_nhds.mul (h.source t ht q)

theorem averages (h : RoundLimit L d d₀ C) (i : Side) (q : Label) :
    Tendsto (fun z : I × Label => periodMean (d z.1) i z.2)
      (L ×ˢ 𝓝 q) (𝓝 (periodMean d₀ i q)) := by
  have ht : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  simp only [periodMean, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have hg : ∀ᶠ z in L ×ˢ 𝓝 q, OpenRadial (d z.1).Q C := tendsto_fst.eventually h.radial
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun z : I × Label => fun t => moment i (d z.1).Q ((d z.1).b.φ t z.2))
    (fun _ => C * Real.pi)
  · filter_upwards [hg] with z hz
    have hc : Continuous (moment i (d z.1).Q) := hz.continuous i
    exact ((d z.1).b.continuous_orbit_value hc z.2).aestronglyMeasurable
  · filter_upwards [hg] with z hz
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs]
    exact hz.estimate i _
  · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    exact (h.moments i (d₀.b.φ t q)).comp (tendsto_fst.prodMk (h.flow t ht' q))

theorem uniformAverage (h : RoundLimit L d d₀ C) {C₀ : ℝ} (h₀ : OpenRadial d₀.Q C₀)
    (i : Side) : TendstoUniformly (fun p => periodMean (d p) i) (periodMean d₀ i) L := by
  have hc : Continuous (periodMean d₀ i) := by
    let f : Label → ℝ → ℝ := fun q t => moment i d₀.Q (d₀.b.φ t q)
    have hv : Continuous (moment i d₀.Q) := h₀.continuous i
    have hu : Continuous (Function.uncurry f) :=
      hv.comp (d₀.b.continuousFlow.comp (continuous_snd.prodMk continuous_fst))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := f) hu 0 (2 * Real.pi)).div_const _
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  apply eventually_all_labels
  intro q
  exact ((hc.continuousAt.tendsto.comp tendsto_snd).dist (h.averages i q)).eventually_lt
    tendsto_const_nhds (by simpa using hε)

/-- A fixed strict round margin persists at the same radius. -/
theorem transfer (h : RoundLimit L d d₀ C) {δ : ℝ} (h₀ : EndMargin d₀ δ) :
    ∀ᶠ p in L, EndMargin (d p) δ := by
  unfold EndMargin
  apply eventually_all_labels
  intro q
  by_cases hq : |d₀.b.clairaut q| ≤ δ ∨ 1 - δ ≤ |d₀.b.clairaut q|
  · have ha (i : Side) := tendsto_const_nhds.eventually_lt (h.averages i q) (h₀ q hq i)
    filter_upwards [ha .minus,ha .plus] with z hl hr
    intro _ i
    cases i
    · exact hl
    · exact hr
  · have hm := (h.clairaut q).abs
    obtain ⟨hl,hr⟩ := not_or.mp hq
    filter_upwards [tendsto_const_nhds.eventually_lt hm (lt_of_not_ge hl),
      hm.eventually_lt tendsto_const_nhds (lt_of_not_ge hr)] with z ha hb
    intro hz
    exact False.elim (hz.elim (not_le.mpr ha) (not_le.mpr hb))

theorem inputs (h : RoundLimit L d d₀ C) {δ : ℝ} {r : Reference} (h₀ : EndMargin d₀ δ) :
    ∀ᶠ p in L, SupportsInputs (d p) r C δ := by
  filter_upwards [h.transfer h₀, h.radial] with p hp hQ
  exact hp.supports hQ

end RoundLimit

/-- The order of choices in Section 12.  The radius precedes the family,
the simultaneous limit, and hence the choice of the band tensor. -/
theorem reference_to_inputs {d₀ : Data} {C₀ : ℝ} {r : Reference}
    (hQ : OpenRadial d₀.Q C₀) (hm : ∀ q, d₀.b.clairaut q = roundClairaut q)
    (hRef : ∀ q, special q → ∀ i, periodMean d₀ i q = r.value i q)
    (hr : ReferenceFacts r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ (I : Type*) (L : Filter I) [L.IsCountablyGenerated]
      (d : I → Data) (C : ℝ), RoundLimit L d d₀ C →
        ∀ᶠ p in L, SupportsInputs (d p) r C δ := by
  obtain ⟨δ,hδ,hs,h₀⟩ := reference_radius hQ hm hRef (reference_margin hr)
  refine ⟨δ,hδ,hs,?_⟩
  intro I L _ d C h
  exact h.inputs (h₀.mono (by linarith))

end Twisted
end

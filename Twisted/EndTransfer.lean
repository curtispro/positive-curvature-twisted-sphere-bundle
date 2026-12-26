import Twisted.TimeFTC

noncomputable section
set_option autoImplicit false

/-!
# Persistence of the end estimates

The radial variables can be discontinuous at the two poles.  On the open
interval a common bound and separate continuity suffice for continuity of
both moments by dominated convergence.  Joint continuity of the flow then
gives continuity of the full one-period average.  A single compactness
argument makes the estimate uniform in the datum, the label and the two
signs.  The round datum is used only on the three special levels.
-/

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
    poly_close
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

end RoundLimit

end Twisted

/-! From a tangential tensor on the open cylinder to the two radial moments.
The endpoint data are those of an extension of the pullback. No endpoint chart
is used for differentiating the original tensor. -/

namespace Twisted.BandRealization
open MeasureTheory Filter
open scoped Topology

structure Tangential (d : Data) where
  B : FieldOnCylinder
  xx : ∀ t q, regular t → d.b.pull d.kBand d.b.X d.b.X t q = B t q
  tt : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.T t q = 0
  tx : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.X t q = 0
  diff : ∀ q, Differentiable ℝ (fun t => B t q)
  diff' : ∀ q, Differentiable ℝ (deriv (fun t => B t q))
  continuous₂ : ∀ q, Continuous (deriv (deriv (fun t => B t q)))

theorem radial_moments {F : ℝ → ℝ} (h : Differentiable ℝ F)
    (h' : Differentiable ℝ (deriv F)) (hc : Continuous (deriv (deriv F))) (i : Side) :
    (∫ t in (0 : ℝ)..Real.pi, weight i t * (-(deriv (deriv F) t) / 2)) =
      endMoment Real.pi (F 0) (F Real.pi) (deriv F 0) (-deriv F Real.pi) i := by
  let G := fun t => (weightSlope i * F t - weight i t * deriv F t) / 2
  have hG (t : ℝ) : HasDerivAt G (weight i t * (-(deriv (deriv F) t) / 2)) t := by
    have he := (((h t).hasDerivAt.const_mul (weightSlope i)).fun_sub
      ((weight_deriv i t).fun_mul (h' t).hasDerivAt)).div_const 2
    exact he.congr_deriv (by poly_close)
  have hf := (radial_weight_continuous i).mul (hc.neg.div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)]
  cases i <;> simp [G, weightSlope, weight, endMoment, Real.pi_ne_zero] <;> poly_close

namespace Tangential
variable {d : Data} (e : Tangential d)

def radial (q : Label) : ℝ → ℝ := fun t => e.B t q

theorem lin_eq (q : Label) {t : ℝ} (ht : regular t) :
    d.band t q = -(deriv (deriv (e.radial q)) t) / 2 := by
  have hi : ∀ᶠ r in 𝓝 t, regular r := Ioo_mem_nhds ht.1 ht.2
  have hxx : (fun r => d.b.pull d.kBand d.b.X d.b.X r q) =ᶠ[𝓝 t] e.radial q :=
    hi.mono (fun r hr => e.xx r q hr)
  have htx : (fun r => along d.b.φ (d.b.pull d.kBand d.b.T d.b.X r) q) =ᶠ[𝓝 t]
      fun _ => (0 : ℝ) := by
    filter_upwards [hi] with r hr
    simp [along, fun p => e.tx r p hr]
  have htt : d.b.pull d.kBand d.b.T d.b.T t = fun _ => 0 :=
    funext (fun p => e.tt t p ht)
  unfold Data.band Cylinder.lin
  change deriv _ t - deriv (deriv (fun r => d.b.pull d.kBand d.b.X d.b.X r q)) t / 2 -
    along d.b.φ (along d.b.φ (d.b.pull d.kBand d.b.T d.b.T t)) q / 2 = _
  rw [htx.deriv_eq, hxx.deriv.deriv_eq, htt]
  simp [along, neg_div]

theorem weighted_eq (i : Side) (q : Label) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (0 : ℝ) Real.pi →
      weight i t * d.band t q =
      weight i t * (-(deriv (deriv (e.radial q)) t) / 2) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht h
  rw [Set.uIoc_of_le Real.pi_pos.le] at h
  rw [e.lin_eq q ⟨h.1, lt_of_le_of_ne h.2 ht⟩]

theorem moment_eq (i : Side) (q : Label) :
    moment i d.band q = endMoment Real.pi (e.B 0 q) (e.B Real.pi q)
      (deriv (e.radial q) 0) (-deriv (e.radial q) Real.pi) i := by
  unfold moment
  rw [intervalIntegral.integral_congr_ae (e.weighted_eq i q)]
  exact radial_moments (e.diff q) (e.diff' q) (e.continuous₂ q) i

def jet : Side → Label → ℝ
  | .minus, q => deriv (e.radial q) 0
  | .plus, q => -deriv (e.radial q) Real.pi

def jump (q : Label) : ℝ := (e.B Real.pi q - e.B 0 q) / Real.pi

end Tangential

def prediction (a : Angular) : Side → ℝ
  | .minus => Band.leftValue a.frame a.x a.y a.ε
  | .plus => a.rightG

theorem error_eq {d : Data} (e : Tangential d) {a : Label → Angular}
    (h : ∀ q, e.jump q = (a q).Δ) (i : Side) (q : Label) :
    bandError d a i q = d.scale / 2 * (e.jet i q - prediction (a q) i) := by
  unfold bandError
  rw [e.moment_eq]
  cases i <;> simp only [endMoment, Angular.value, Tangential.jet, prediction,
    ← h q, Tangential.jump] <;> poly_close

/-- Subtract the predicted jet before applying this test. On resonant levels a
single complete block suffices. Off resonance the two conjugate modes both
satisfy the same real recurrence, with c the cosine of the return angle. -/
def ReturnLaw (f : ℝ → ℝ) : Prop :=
  (∃ N : ℕ, 0 < N ∧ (∫ t in (0 : ℝ)..2 * blockTime N, f t) = 0) ∨
  (∃ τ c : ℝ, c ≠ 1 ∧ ∀ t, f (t + τ) + f (t - τ) = 2 * c * f t)

theorem ReturnLaw.const_mul {f : ℝ → ℝ} (h : ReturnLaw f) (k : ℝ) :
    ReturnLaw (fun t => k * f t) := by
  rcases h with ⟨N,hN,hz⟩ | ⟨τ,c,hc,hr⟩
  · left
    exact ⟨N, hN, by rw [intervalIntegral.integral_const_mul, hz, mul_zero]⟩
  · right
    refine ⟨τ, c, hc, fun t => ?_⟩
    dsimp
    rw [← mul_add, hr]
    ring

theorem shift_bound {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ t, ‖g t‖ ≤ M) (τ T : ℝ) :
    |∫ t in (0 : ℝ)..T, g (t + τ) - g t| ≤ 2 * M * |τ| := by
  have hi (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have hs : Continuous (fun t => g (t + τ)) := hg.comp (continuous_id.add continuous_const)
  have hd : (∫ t in (0 : ℝ)..T, g (t + τ) - g t) =
      (∫ t in T..T + τ, g t) - (∫ t in (0 : ℝ)..τ, g t) := by
    rw [intervalIntegral.integral_sub (hs.intervalIntegrable _ _) (hi 0 T),
      intervalIntegral.integral_comp_add_right g τ, zero_add]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+τ)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ (T+τ))]
  have hb (x : ℝ) : |∫ t in x..x+τ, g t| ≤ M * |τ| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := g)
        (a := x) (b := x+τ) (fun t _ => hM t))
  have hz := hb 0
  rw [zero_add] at hz
  rw [hd]
  exact (abs_sub _ _).trans (by linarith only [hb T, hz])

/-- No uniform lower bound on the nonresonance divisor is needed. -/
theorem smallPrefixes_of_returns {b : Cylinder} {v : Label → ℝ} (hv : Continuous v)
    (hr : ∀ q, ReturnLaw (fun t => v (b.φ t q))) : smallPrefixes b v := by
  intro q ε hε
  rcases hr q with ⟨N,hN,hz⟩ | ⟨τ,c,hc,hr⟩
  · refine ⟨N,hN,?_⟩
    unfold orbitPrefix
    rw [hz, abs_zero]
    exact mul_pos hε (by exact_mod_cast hN)
  let G := fun p => (v p - v (b.φ (-τ) p)) / (2 * (c - 1))
  have hG : Continuous G :=
    (hv.sub (hv.comp (b.continuousFlow.comp (Continuous.prodMk_right (-τ))))).div_const _
  letI : CompactSpace Label := compact_labels
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  let g := fun t => G (b.φ t q)
  have he : (fun t => v (b.φ t q)) = fun t => g (t + τ) - g t := by
    funext t
    simp only [g, G, ← b.flow, neg_add_eq_sub, add_sub_cancel_right]
    have hh := hr t
    dsimp at hh
    field_simp [sub_ne_zero.mpr hc]
    linarith only [hh]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M * |τ| / ε)
  refine ⟨n+1, Nat.succ_pos n, ?_⟩
  unfold orbitPrefix
  rw [he]
  refine lt_of_le_of_lt (shift_bound (b.continuous_orbit_value hG q)
    (fun t => hM (b.φ t q) (Set.mem_univ _)) τ _) ?_
  push_cast
  linarith only [(div_lt_iff₀ hε).mp hn, hε]

/-- A sufficient criterion for the prefix field of InputBounds from the tensor
pullback and independent tests on its two inward derivatives. -/
theorem prefixes {d : Data} (e : Tangential d) {a : Label → Angular}
    (h : ∀ q, e.jump q = (a q).Δ)
    (hj : ∀ i, Continuous (e.jet i))
    (hp : ∀ i, Continuous (fun q => prediction (a q) i))
    (hr : ∀ i q, ReturnLaw (fun t =>
      e.jet i (d.b.φ t q) - prediction (a (d.b.φ t q)) i)) :
    ∀ i, smallPrefixes d.b (bandError d a i) := by
  intro i
  rw [funext (error_eq e h i)]
  exact smallPrefixes_of_returns (continuous_const.mul ((hj i).sub (hp i)))
    (fun q => (hr i q).const_mul _)

/-- A real rotation law for a pair of components. Conjugate complex modes can
be combined by subtracting their imaginary parts. -/
theorem ReturnLaw.of_rotation {f g : ℝ → ℝ} {τ c s : ℝ}
    (hc : c ≠ 1) (hu : c ^ 2 + s ^ 2 = 1)
    (hf : ∀ t, f (t + τ) = c * f t - s * g t)
    (hg : ∀ t, g (t + τ) = s * f t + c * g t) :
    ReturnLaw f := by
  right
  refine ⟨τ,c,hc,fun t => ?_⟩
  have h₁ := hf (t-τ)
  have h₂ := hg (t-τ)
  rw [sub_add_cancel] at h₁ h₂
  rw [hf t]
  linear_combination -c * h₁ - s * h₂ - f (t-τ) * hu

section
open Band

/-- A polynomial primitive in the longitude phase. It requires no division
by the amplitude, so the formula remains valid where both modes vanish. -/
def phasePrimitive (f : Frame) (x y ε : ℝ) : ℝ :=
  dp f x y - ε / 32 * (Band.weight f * p f x y * dp f x y +
    dq f y (-x) * dq f x y)

theorem phasePrimitive_zero (f : Frame) (ε : ℝ) :
    phasePrimitive f 0 0 ε = 0 := by simp [phasePrimitive, dp, p, dq]

theorem phasePrimitive_deriv (f : Frame) (ε : ℝ) {x y : ℝ → ℝ} {z ω : ℝ}
    (hx : HasDerivAt x (-ω * y z) z) (hy : HasDerivAt y (ω * x z) z) :
    HasDerivAt (fun t => phasePrimitive f (x t) (y t) ε)
      (ω * transfer f (x z) (y z) ε) z := by
  have hp : HasDerivAt (fun t => p f (x t) (y t)) (-ω * dp f (x z) (y z)) z := by
    exact ((hx.const_mul (a f)).fun_add (hy.const_mul (b f))).congr_deriv
      (by unfold dp; poly_close)
  have hd : HasDerivAt (fun t => dp f (x t) (y t)) (ω * p f (x z) (y z)) z := by
    exact ((hx.const_mul (-b f)).fun_add (hy.const_mul (a f))).congr_deriv
      (by unfold p; poly_close)
  have hr : HasDerivAt (fun t => dq f (x t) (y t)) (-ω * dq f (y z) (-x z)) z := by
    exact ((hx.const_mul (r f)).fun_add (hy.const_mul (Band.t f))).congr_deriv
      (by unfold dq; poly_close)
  have hs : HasDerivAt (fun t => dq f (y t) (-x t)) (ω * dq f (x z) (y z)) z := by
    exact ((hy.const_mul (r f)).fun_add (hx.neg.const_mul (Band.t f))).congr_deriv
      (by unfold dq; poly_close)
  have hdU := hd.fun_sub ((((hp.const_mul (Band.weight f)).fun_mul hd).fun_add
    (hs.fun_mul hr)).const_mul (ε / 32))
  apply hdU.congr_deriv
  unfold transfer
  linear_combination (ε * ω / 32) * right_energy f (x z) (y z) -
    (ε * ω * Band.weight f / 32) * left_energy f (x z) (y z)

/-- The contact Hamiltonian in the manuscript, expressed in the two real
amplitudes at a nonzero level m and a signed frequency ω. -/
def hamiltonian (f : Frame) (x y ε m ω : ℝ) : ℝ :=
  (-Real.pi / (4 * m * ω)) * phasePrimitive f x y ε

theorem hamiltonian_deriv (f : Frame) (ε : ℝ) {x y : ℝ → ℝ} {z ω m : ℝ}
    (hω : ω ≠ 0) (hm : m ≠ 0)
    (hx : HasDerivAt x (-ω * y z) z) (hy : HasDerivAt y (ω * x z) z) :
    HasDerivAt (fun t => hamiltonian f (x t) (y t) ε m ω)
      (-Real.pi * transfer f (x z) (y z) ε / (4 * m)) z := by
  apply ((phasePrimitive_deriv f ε hx hy).const_mul (-Real.pi / (4 * m * ω))).congr_deriv
  field_simp

end

/-- Speed bounds along the gluing isotopy give the loss at the right end. -/
theorem displacement {f v : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, |v t| ≤ M) :
    |f T - f 0| ≤ M * T := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f v hT hc.continuousOn (fun t _ => hf t)
  have hb := hv s hs
  rw [he, sub_zero, abs_div, abs_of_pos hT] at hb
  exact (div_le_iff₀ hT).mp hb

/-- Average the transfer along a gluing isotopy. The factor 1/2 comes from
integrating the linear displacement estimate up to time T. -/
theorem mean_displacement {f v : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, |v t| ≤ M) :
    |(∫ t in (0 : ℝ)..T, f t) / T - f 0| ≤ M * T / 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hint : |∫ t in (0 : ℝ)..T, f t - f 0| ≤ ∫ t in (0 : ℝ)..T, M * t := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hT.le _
      ((continuous_const.mul continuous_id').intervalIntegrable 0 T)
    exact Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]
      exact displacement ht.1 hf (fun s hs => hv s ⟨hs.1, hs.2.trans_le ht.2⟩))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : 2 ≠ 0),
      sub_zero] at hint
  rw [div_sub' hT.ne', abs_div, abs_of_pos hT, div_le_iff₀ hT]
  linarith only [hint]

/-- The two tangential values are L times m² at opposite ends of the isotopy.
Here K is m² along the flow, and S is the polynomial transfer along that flow. -/
theorem jump_estimate {K S v : ℝ → ℝ} {L M : ℝ} (hL : 0 < L)
    (hK : ∀ t, HasDerivAt K (Real.pi * S t) t)
    (hS : ∀ t, HasDerivAt S (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |v t| ≤ M) :
    |(L * K (1/L) - L * K 0) / Real.pi - S 0| ≤ M / (2 * L) := by
  have hc : Continuous S := continuous_iff_continuousAt.mpr (fun t => (hS t).continuousAt)
  have hF : (∫ t in (0 : ℝ)..1/L, Real.pi * S t) = K (1/L) - K 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hK t)
      ((continuous_const.mul hc).intervalIntegrable 0 (1/L))
  rw [intervalIntegral.integral_const_mul] at hF
  have he : (L * K (1/L) - L * K 0) / Real.pi =
      (∫ t in (0 : ℝ)..1/L, S t) / (1/L) := by
    rw [← mul_sub, ← hF]
    field_simp [Real.pi_ne_zero]
  rw [he, show M / (2 * L) = M * (1/L) / 2 by poly_close]
  exact mean_displacement (by positivity) hS hv

def leftJet (a : Angular) : ℝ := Band.leftValue a.frame a.x a.y a.ε
def rightJet (a : Angular) : ℝ := Band.rightValue a.frame a.x a.y a.ε
def longitude (a : Angular) : ℝ := Band.transfer a.frame a.x a.y a.ε

/-- The geometric hypotheses on the isotopy. Its existence, including the
contact calculation giving the derivative of m², is a separate obligation. -/
structure Isotopy (b : Cylinder) (a : Label → Angular) where
  G : ℝ → Label → Label
  start : ∀ q, G 0 q = q
  commutes : ∀ t s q, G t (b.φ s q) = b.φ s (G t q)
  continuousG : ∀ t, Continuous (G t)
  continuousLevel : Continuous b.clairaut
  continuousLeft : Continuous (fun q => leftJet (a q))
  continuousRight : Continuous (fun q => rightJet (a q))
  invLeft : ∀ s q, leftJet (a (b.φ s q)) = leftJet (a q)
  invRight : ∀ s q, rightJet (a (b.φ s q)) = rightJet (a q)
  level : ∀ q t, HasDerivAt (fun u => b.clairaut (G u q) ^ 2)
    (Real.pi * longitude (a (G t q))) t
  diffTransfer : ∀ q, Differentiable ℝ (fun t => longitude (a (G t q)))
  diffRight : ∀ q, Differentiable ℝ (fun t => rightJet (a (G t q)))

namespace Isotopy
variable {d : Data} {b : Cylinder} {a : Label → Angular} (g : Isotopy b a)

/-- Replace both scalar placeholders in Angular by values from the actual
finite gluing. The frame, modes and ε are unchanged. -/
def realized (L : ℝ) (q : Label) : Angular :=
  { a q with
    Δ := (L * b.clairaut (g.G (1/L) q) ^ 2 - L * b.clairaut q ^ 2) / Real.pi
    rightG := rightJet (a (g.G (1/L) q)) }

theorem continuous_jump (L : ℝ) :
    Continuous (fun q => (g.realized L q).Δ) :=
  ((continuous_const.mul ((g.continuousLevel.comp (g.continuousG (1/L))).pow 2)).sub
    (continuous_const.mul (g.continuousLevel.pow 2))).div_const Real.pi

theorem continuous_prediction (L : ℝ) (i : Side) :
    Continuous (fun q => prediction (g.realized L q) i) := by
  cases i with
  | minus => exact g.continuousLeft
  | plus => exact g.continuousRight.comp (g.continuousG _)

theorem continuous_value (L : ℝ) (i : Side) :
    Continuous (fun q => (g.realized L q).value i) := by
  cases i with
  | minus => exact (g.continuousLeft.sub (g.continuous_jump L)).div_const 2
  | plus => exact ((g.continuous_prediction L .plus).add (g.continuous_jump L)).div_const 2

theorem invariant_prediction (L : ℝ) (i : Side) (t : ℝ) (q : Label) :
    prediction (g.realized L (b.φ t q)) i = prediction (g.realized L q) i := by
  cases i with
  | minus => exact g.invLeft t q
  | plus =>
    change rightJet (a (g.G (1/L) (b.φ t q))) = rightJet (a (g.G (1/L) q))
    rw [g.commutes, g.invRight]

theorem invariant_value (L : ℝ) (i : Side) (t : ℝ) (q : Label) :
    (g.realized L (b.φ t q)).value i = (g.realized L q).value i := by
  have hj : (g.realized L (b.φ t q)).Δ = (g.realized L q).Δ := by
    simp only [realized, g.commutes, b.conserved]
  have hp := g.invariant_prediction L i t q
  cases i <;> simp only [prediction] at hp <;> simp only [Angular.value, hp, hj]

theorem controls {L M P gain err : ℝ} (hL : 0 < L) (q : Label)
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M)
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P)
    (hm : M / (2*L) ≤ err) (hr : P / L ≤ err)
    (hg : gain ≤ Band.margin (a q).frame (a q).ε / 2) :
    (g.realized L q).Controlled gain err := by
  right
  refine ⟨hg, ?_, ?_⟩
  · have hj := jump_estimate hL (g.level q) (fun t => (g.diffTransfer q t).hasDerivAt) hs
    simp only [g.start] at hj
    exact hj.trans hm
  · have hj := displacement (show 0 < 1/L by positivity)
      (fun t => (g.diffRight q t).hasDerivAt) hp
    simp only [g.start, ← div_eq_mul_one_div] at hj
    exact hj.trans hr

end Isotopy

/-- The prescribed single-period mean of one component of the normal jet. -/
structure PeriodMean (N : ℕ) (X : ℝ → ℝ) (x : ℝ) : Prop where
  continuous : Continuous X
  integral : (∫ t in (0 : ℝ)..2 * blockTime N, X t) = 2 * blockTime N * x

theorem PeriodMean.linear {N : ℕ} {X Y : ℝ → ℝ} {x y : ℝ}
    (hX : PeriodMean N X x) (hY : PeriodMean N Y y) (c s : ℝ) :
    PeriodMean N (fun t => c * X t + s * Y t) (c * x + s * y) := by
  have hc : Continuous (fun t => c * X t) := continuous_const.mul hX.continuous
  have hs : Continuous (fun t => s * Y t) := continuous_const.mul hY.continuous
  refine ⟨hc.add hs, ?_⟩
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hX.integral, hY.integral]
  ring

theorem PeriodMean.centered {N : ℕ} {X : ℝ → ℝ} {x : ℝ}
    (h : PeriodMean N X x) (hN : 0 < N) :
    ReturnLaw (fun t => X t - x) := by
  left
  refine ⟨N, hN, ?_⟩
  rw [intervalIntegral.integral_sub (h.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), h.integral, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, sub_self]

/-- Project the two pole components after a reference rotation (c,s) and
the additional angle z. The angle is constant along each orbit. -/
def projected (c s z X Y : ℝ) : ℝ :=
  Real.cos z * (c * X + s * Y) + Real.sin z * (-s * X + c * Y)

theorem PeriodMean.project {N : ℕ} {X Y : ℝ → ℝ} {x y : ℝ}
    (hX : PeriodMean N X x) (hY : PeriodMean N Y y) (c s z : ℝ) :
    PeriodMean N (fun t => projected c s z (X t) (Y t)) (projected c s z x y) :=
  (hX.linear hY c s).linear (hX.linear hY (-s) c) (Real.cos z) (Real.sin z)

theorem ReturnLaw.left {N : ℕ} {X Y : ℝ → ℝ} {a : Angular} (hN : 0 < N)
    (hX : PeriodMean N X a.x) (hY : PeriodMean N Y a.y) :
    ReturnLaw (fun t => projected (Band.a a.frame) (Band.b a.frame)
      (a.ε * Band.dp a.frame a.x a.y) (X t) (Y t) - leftJet a) := by
  have he : leftJet a = projected (Band.a a.frame) (Band.b a.frame)
      (a.ε * Band.dp a.frame a.x a.y) a.x a.y := by
    unfold leftJet Band.leftValue Band.turn projected Band.p Band.dp
    ring
  rw [he]
  exact (hX.project hY _ _ _).centered hN

theorem ReturnLaw.right {N : ℕ} {C E : ℝ → ℝ} {a : Angular} (hN : 0 < N)
    (hC : PeriodMean N C (-a.x + a.frame.k * a.y))
    (hE : PeriodMean N E (-a.y + a.frame.k * a.x)) :
    ReturnLaw (fun t => projected a.frame.c a.frame.s
      (a.ε * Band.dq a.frame a.x a.y) (C t) (E t) - rightJet a) := by
  have he : rightJet a = projected a.frame.c a.frame.s
      (a.ε * Band.dq a.frame a.x a.y) (-a.x + a.frame.k * a.y) (-a.y + a.frame.k * a.x) := by
    unfold rightJet Band.rightValue Band.turn projected Band.q
    rw [Band.right_derivative]
    poly_close
  rw [he]
  exact (hC.project hE _ _ _).centered hN

/-- The two opposite longitude weights of the normal covector have conjugate
multipliers. Their real sum satisfies the required return law on every
nonresonant label, including when one component vanishes identically. -/
theorem ReturnLaw.of_conjugates {U V : ℝ → ℂ} {τ : ℝ} {ρ : ℂ}
    (hρ : ρ ≠ 1) (hu : ‖ρ‖ = 1)
    (hU : ∀ t, U (t+τ) = ρ * U t)
    (hV : ∀ t, V (t+τ) = star ρ * V t) :
    ReturnLaw (fun t => (U t).re + (V t).re) := by
  have hunit : ρ.re ^ 2 + ρ.im ^ 2 = 1 := by
    simpa only [hu, Complex.normSq_apply, sq, one_mul] using (Complex.sq_norm ρ).symm
  have hc : ρ.re ≠ 1 := by
    intro hr
    apply hρ
    apply Complex.ext
    · exact hr
    · rw [Complex.one_im]
      rw [hr] at hunit
      nlinarith
  refine ReturnLaw.of_rotation (g := fun t => (U t).im - (V t).im)
    (τ := τ) hc hunit ?_ ?_
  · intro t
    simp only [hU, hV, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    poly_close
  · intro t
    simp only [hU, hV, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    poly_close

end Twisted.BandRealization

/-! The geometric inputs to the band part of BandAndTrim. -/
namespace Twisted.BandRealization
open Filter
open scoped Topology

theorem Tangential.bandRegularity {d : Data} (e : Tangential d) : BandRegularity d := by
  constructor
  · intro t ht q
    have he {s : ℝ} (hs : regular s) :
        (fun r => d.b.pull d.kBand d.b.X d.b.X r q) =ᶠ[𝓝 s] e.radial q := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact e.xx r q hr
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (e.diff q s).congr_of_eventuallyEq (he hs)
    · exact (e.diff' q t).congr_of_eventuallyEq (he ht).deriv
  · intro t ht q
    simp only [fun p => e.tt t p ht, TwiceAt, deriv_const']
    exact ⟨Eventually.of_forall (fun _ => differentiableAt_const _), differentiableAt_const _⟩

def componentX (a : Angular) : Side → ℝ
  | .minus => a.x
  | .plus => -a.x + a.frame.k * a.y

def componentY (a : Angular) : Side → ℝ
  | .minus => a.y
  | .plus => -a.y + a.frame.k * a.x

def rotated (a : Angular) : Side → ℝ → ℝ → ℝ
  | .minus => projected (Band.a a.frame) (Band.b a.frame) (a.ε * Band.dp a.frame a.x a.y)
  | .plus => projected a.frame.c a.frame.s (a.ε * Band.dq a.frame a.x a.y)

def poleValue (a : Angular) : Side → ℝ
  | .minus => leftJet a
  | .plus => rightJet a

/-- For resonant orbits prescribe the period integrals of the two unrotated
components. Off resonance give the two modes with conjugate multipliers.
The period and return time may depend on the label. -/
inductive PoleData (i : Side) (a : Angular) (j : ℝ → ℝ) : Prop where
  | resonant {N : ℕ} {X Y : ℝ → ℝ}
    (hN : 0 < N) (hX : PeriodMean N X (componentX a i)) (hY : PeriodMean N Y (componentY a i))
    (hj : ∀ t, j t = rotated a i (X t) (Y t))
  | nonresonant {U V : ℝ → ℂ} {τ : ℝ} {ρ : ℂ}
    (hz : a.size = 0) (hρ : ρ ≠ 1) (hu : ‖ρ‖ = 1)
    (hU : ∀ t, U (t+τ) = ρ * U t) (hV : ∀ t, V (t+τ) = star ρ * V t)
    (hj : ∀ t, j t = (U t).re + (V t).re)

theorem PoleData.returnLaw {i : Side} {a : Angular} {j : ℝ → ℝ} (h : PoleData i a j) :
    ReturnLaw (fun t => j t - poleValue a i) := by
  cases h with
  | resonant hN hX hY hj =>
    simp only [hj]
    cases i with
    | minus => exact ReturnLaw.left (a := a) hN hX hY
    | plus => exact ReturnLaw.right (a := a) hN hX hY
  | nonresonant hz hρ hu hU hV hj =>
    have h0 : poleValue a i = 0 := by
      unfold Angular.size at hz
      have hx : a.x = 0 := by nlinarith [sq_nonneg a.y]
      have hy : a.y = 0 := by nlinarith [sq_nonneg a.x]
      cases i <;> simp [poleValue, leftJet, rightJet, Band.leftValue, Band.rightValue,
        Band.turn, Band.p, Band.dp, Band.q, Band.dq, hx, hy]
    simp only [hj, h0, sub_zero]
    exact ReturnLaw.of_conjugates hρ hu hU hV

namespace Isotopy
variable {d : Data} {a : Label → Angular} {b : Budget d} {L M P : ℝ}

/-- Angular data in the individual pole's coordinates. -/
def source (g : Isotopy d.b a) (L : ℝ) : Side → Label → Angular
  | .minus, q => a q
  | .plus, q => a (g.G (1/L) q)

/-- Remaining inputs for the band part of the moment construction. The
constants M and P bound the two derivatives along the isotopy. -/
structure BandData (g : Isotopy d.b a) (e : Tangential d) (b : Budget d) (L M P : ℝ) : Prop where
  positive : 0 < L
  leftEnd : ∀ q, e.B 0 q = L * d.b.clairaut q ^ 2
  rightEnd : ∀ q, e.B Real.pi q = L * d.b.clairaut (g.G (1/L) q) ^ 2
  continuousJet : ∀ i, Continuous (e.jet i)
  poles : ∀ i q, PoleData i (g.source L i q) (fun t => e.jet i (d.b.φ t q))
  speedS : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M
  speedP : ∀ q, ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P
  smallS : M / (2*L) ≤ b.err
  smallP : P / L ≤ b.err
  gain : ∀ q, b.gain ≤ Band.margin (a q).frame (a q).ε / 2
  middle : ∀ q, d.middle q → (a q).size = 1

namespace BandData
variable {g : Isotopy d.b a} {e : Tangential d} (h : BandData g e b L M P)
include h

theorem jump (q : Label) : e.jump q = (g.realized L q).Δ := by
  simp only [Tangential.jump, h.leftEnd, h.rightEnd, realized]

theorem returns (i : Side) (q : Label) :
    ReturnLaw (fun t => e.jet i (d.b.φ t q) - prediction (g.realized L q) i) := by
  cases i with
  | minus => exact (h.poles .minus q).returnLaw
  | plus => exact (h.poles .plus q).returnLaw

theorem prefixes (i : Side) : smallPrefixes d.b (bandError d (g.realized L) i) := by
  refine BandRealization.prefixes e h.jump h.continuousJet (g.continuous_prediction L) ?_ i
  intro j q
  simp only [g.invariant_prediction]
  exact h.returns j q

theorem bandAndTrim (hr : RegularSource d) (hc : CutoffData d) (ht : TrimControl d b) :
    BandAndTrim d b (g.realized L) :=
  ⟨hr, hc, fun q => g.controls h.positive q (h.speedS q) (h.speedP q)
    h.smallS h.smallP (h.gain q), h.middle, g.continuous_value L, g.invariant_value L,
    h.prefixes, ht⟩

end BandData

end Isotopy
end Twisted.BandRealization

/-! Selection of both collar functions after the geometric data have been fixed.
Changing the potential, cutoff and filling profiles preserves the cylinder,
the background metric, the band tensor and the pre-conformal source. -/

namespace Twisted
open BandRealization LabelExtension
open scoped ContDiff

variable {d : Data} {r : ℝ}

/-- Only the three radial functions change. -/
def Data.prepared (d : Data) (B : ℝ) {r : ℝ} (hr : 0 < r) (cut : ℝ → ℝ) : Data :=
  { d with F := Conformal.potential B hr, cut := cut, β := Fill.beta }

/-- The numerical budget refers to the same scale after preparing the collars. -/
def Budget.prepared (b : Budget d) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    Budget (d.prepared B hr cut) :=
  ⟨b.gap, b.low, b.bound, b.gain, b.err, b.gap_pos, b.gain_pos, b.err_nonneg,
   b.scale_pos, b.initial, b.dominates, b.smallError⟩

def Background.Model.prepared (m : Background.Model d) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    Background.Model (d.prepared B hr cut) :=
  ⟨m.inv, m.initial, m.N, m.large, m.latitudeCut, m.ψ, m.ε, m.width, m.εpos,
   m.width_pos, m.mix, m.component, m.metricFormula, m.flatPair⟩

def BandRealization.Tangential.prepared (e : Tangential d) (B : ℝ) (hr : 0 < r)
    (cut : ℝ → ℝ) : Tangential (d.prepared B hr cut) :=
  ⟨e.B, e.xx, e.tt, e.tx, e.diff, e.diff', e.continuous₂⟩

/-- On the sphere the new source differs from Q₁ by a smooth radial function.
No extension or regularity at either singular orbit is used here. -/
theorem Data.regularSource_prepared
    (h : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels)
    (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) : RegularSource (d.prepared B hr cut) := by
  intro n
  obtain ⟨_, h₁⟩ := contDiff_infty_iff_deriv.mp
    (contDiff_infty.mpr (Conformal.potential_smooth B hr))
  obtain ⟨_, h₂⟩ := contDiff_infty_iff_deriv.mp h₁
  have hF : ContDiff ℝ n (fun p : ℝ × Atlas.X =>
      deriv (deriv (Conformal.potential B hr)) p.1) :=
    (contDiff_infty.mp h₂ n).comp contDiff_fst
  apply ((h n).sub hF.contDiffOn).congr
  intro p hp
  have hs : square p.2 = 1 := hp.2
  simp only [onLabel, dif_pos hs, Data.Q₂, Data.prepared]
  rfl

namespace BandRealization.Isotopy.BandData
variable {a : Label → Angular} {g : Isotopy d.b a} {e : Tangential d}
  {b : Budget d} {L M P : ℝ}

theorem prepared (h : BandData g e b L M P) (B : ℝ) (hr : 0 < r) (cut : ℝ → ℝ) :
    BandData (d := d.prepared B hr cut) g (e.prepared B hr cut) (b.prepared B hr cut) L M P :=
  ⟨h.positive, h.leftEnd, h.rightEnd, h.continuousJet, h.poles, h.speedS, h.speedP,
    h.smallS, h.smallP, h.gain, h.middle⟩

/-- Choose the cutoff and discharge the collar, band and moment conditions for
the very same updated datum. C bounds the original Q and C₁ bounds Q₁. -/
theorem prepare (h : BandData g e b L M P) (ref : Reference)
    {B C C₁ δ : ℝ} (hr : 0 < r) (hs : 2*r < Real.pi) (hB : C₁ + 1 ≤ B)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |d.Q₁ t q| ≤ C₁)
    (hd : ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₁) regularLabels)
    (hm : EndMargin d δ) (hδ : d.δ ≤ δ) (hQ : OpenRadial d.Q C)
    (hl : b.low ≤ 1/2) (hb : C * Real.pi ≤ b.bound) :
    ∃ cut : ℝ → ℝ,
      InputBounds (d.prepared B hr cut) ref (b.prepared B hr cut) (g.realized L) ∧
      Collar (d.prepared B hr cut) ∧ BandRegularity (d.prepared B hr cut) := by
  obtain ⟨cut, hc⟩ := Conformal.prepare hr hs b.gap_pos hB h₁
  obtain ⟨ht, hcol, hcut⟩ := hc (d.prepared B hr cut) (b.prepared B hr cut) rfl rfl rfl rfl
  have htrim := (h.prepared B hr cut).bandAndTrim (Data.regularSource_prepared hd B hr cut)
    hcut ht
  exact ⟨cut, EndMargin.inputs (d := d.prepared B hr cut) hm hδ hQ hl hb htrim,
    hcol, (e.prepared B hr cut).bandRegularity⟩

end BandRealization.Isotopy.BandData
end Twisted

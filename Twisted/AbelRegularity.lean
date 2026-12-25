import Twisted.Abel

/-!
# Smooth inversion on the closed Abel triangle

A profile vanishing on a terminal interval gives a coefficient vanishing
on that same interval. Successive differentiations are justified using
ordinary primitives and the swapped triangular integral. No smooth extension
of the input kernel across its diagonal is required.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Abel
open MeasureTheory Filter Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a d b : ℝ}

theorem Volterra.tail_zero (ha : a ≤ d) (hb : d ≤ b) {K : ℝ × ℝ → ℝ}
    {g c : ℝ → E} (hK : ContinuousOn K (triangle a b)) (hg : ContinuousOn g (Icc a b))
    (hc : ContinuousOn c (Icc a b)) (he : equation a b K g c) (hz : EqOn g 0 (Icc d b)) :
    EqOn c 0 (Icc d b) := by
  have hs : Icc d b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
  have ht : triangle d b ⊆ triangle a b := fun _ hx => ⟨ha.trans hx.1,hx.2⟩
  obtain ⟨_,_,_,uniq⟩ := Volterra.exists_unique hb (hK.mono ht) (hg.mono hs)
  have h0 : equation d b K g (0 : ℝ → E) := by
    intro t ht
    simp [hz ht]
  exact (uniq c (hc.mono hs) (fun t ht => he t (hs ht))).trans
    (uniq _ continuousOn_const h0).symm

omit [CompleteSpace E] in
theorem transform_tail_zero {g : ℝ → E} (hz : EqOn g 0 (Icc d b)) :
    EqOn (transform b g) 0 (Icc d b) := by
  intro t ht
  have he := transform_congr ht.2 (hz.mono (Icc_subset_Icc ht.1 le_rfl))
  simpa [transform] using he

omit [CompleteSpace E] in
theorem derivative_tail_zero (ha : a ≤ d) (hb : d < b) {g : ℝ → E}
    (hg : DifferentiableOn ℝ g (Icc a b)) (hz : EqOn g 0 (Icc d b)) :
    EqOn (derivWithin g (Icc a b)) 0 (Icc d b) := by
  intro x hx
  have hs : Icc d b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
  rw [← derivWithin_subset hs (uniqueDiffOn_Icc hb x hx) (hg x (hs hx))]
  have h : EqOn g (Function.const ℝ 0) (Icc d b) := hz
  rw [derivWithin_congr h (h hx), derivWithin_const]

theorem primitive_succ (h : a < b) {f : ℝ → E} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Icc a b)) :
    ContDiffOn ℝ (n+1 : ℕ) (fun x => ∫ y in x..b, f y) (Icc a b) := by
  let g := fun t => f (projIcc a b h.le t)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_restrict.mp hf.continuousOn).comp continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Icc a b) : g x = f x := by simp [g,projIcc_of_mem h.le hx]
  have hp (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ y in x..b, f y) = ∫ y in x..b, g y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    exact fun y hy => (he y ⟨hx.1.trans hy.1,hy.2⟩).symm
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt
      (fun u => ∫ y in u..b, f y) (-f x) (Icc a b) x := by
    have hd' := intervalIntegral.integral_hasDerivAt_left
      (hg.intervalIntegrable (μ := volume) x b)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    rw [← he x hx]
    exact hd'.hasDerivWithinAt.congr hp (hp x hx)
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc h)]
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
  exact hf.neg.congr fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc h x hx)

theorem primitive_of_deriv (ha : a ≤ d) (hb : d < b) {g : ℝ → E}
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (hz : EqOn g 0 (Icc d b)) :
    ∀ x ∈ Icc a b, g x = ∫ y in x..b, -derivWithin g (Icc a b) y := by
  have h := ha.trans_lt hb
  have hc := (hg.derivWithin (m := 0) (uniqueDiffOn_Icc h) (by simp)).continuousOn
  intro x hx
  have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have hd (t : ℝ) (ht : t ∈ Ioo x b) : HasDerivAt g (derivWithin g (Icc a b) t) t :=
    ((hg.differentiableOn (by simp)) t (hs (Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds (hx.1.trans_lt ht.1) ht.2)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hx.2 (hg.continuousOn.mono hs) hd ((hc.mono hs).intervalIntegrable_of_Icc hx.2),
    hz (show b ∈ Icc d b from ⟨hb.le,le_rfl⟩), Pi.zero_apply, zero_sub, neg_neg]

theorem transform_smooth (ha : a ≤ d) (hb : d < b) {g : ℝ → E}
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (hz : EqOn g 0 (Icc d b)) :
    ContDiffOn ℝ ∞ (transform b g) (Icc a b) := by
  have h := ha.trans_lt hb
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing g with
  | zero => simpa using (transform_continuous hg.continuousOn)
  | succ n ih =>
    have hc := (hg.derivWithin (m := ∞) (uniqueDiffOn_Icc h) (by simp)).neg
    have ht := derivative_tail_zero ha hb (hg.differentiableOn (by simp)) hz
    have hz' : EqOn (fun x => -derivWithin g (Icc a b) x) 0 (Icc d b) :=
      fun x hx => by simp [ht hx]
    apply (primitive_succ h (ih hc hz')).congr
    intro x hx
    exact transform_primitive hc.continuousOn (primitive_of_deriv ha hb hg hz) hx

theorem triangle_unique (h : a < b) : UniqueDiffOn ℝ (triangle a b) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy s t hs ht hm
    change a ≤ s*x.1+t*y.1 ∧ s*x.1+t*y.1 ≤ s*x.2+t*y.2 ∧ s*x.2+t*y.2 ≤ b
    have hh {u v z w : ℝ} (hu : u ≤ z) (hv : v ≤ w) : s*u+t*v ≤ s*z+t*w :=
      add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
    exact ⟨by simpa only [← add_mul,hm,one_mul] using hh hx.1 hy.1,
      hh hx.2.1 hy.2.1,by simpa only [← add_mul,hm,one_mul] using hh hx.2.2 hy.2.2⟩
  · obtain ⟨x,hx,hx'⟩ := exists_between h
    obtain ⟨y,hy,hy'⟩ := exists_between hx'
    let W := {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
    have ho : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    have hs : W ⊆ triangle a b := fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
    exact ⟨(x,y),mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ho.mem_nhds (show (x,y) ∈ W from ⟨hx,hy,hy'⟩)) hs)⟩

def leftD (a b : ℝ) (K : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ K (triangle a b) z (1,0)

theorem leftD_smooth (h : a < b) {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ K (triangle a b)) :
    ContDiffOn ℝ ∞ (leftD a b K) (triangle a b) :=
  (hK.fderivWithin (triangle_unique h) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
    contDiffOn_const

theorem leftD_is_derivative {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ K (triangle a b)) (y : ℝ) (hy : y ∈ Icc a b)
    (x : ℝ) (hx : x ∈ Ioo a y) :
    HasDerivAt (fun t => K (t,y)) (leftD a b K (x,y)) x := by
  have hd := (hK.differentiableOn (by simp) (x,y)
    ⟨hx.1.le,hx.2.le,hy.2⟩).hasFDerivWithinAt
  apply hd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
  exact ⟨ht.1,ht.2,hy.2⟩

def action (b : ℝ) (K : ℝ × ℝ → ℝ) (c : ℝ → E) (u : ℝ) : E :=
  ∫ y in u..b, K (u,y) • c y

omit [CompleteSpace E] in
theorem action_continuous {K : ℝ × ℝ → ℝ} {c : ℝ → E}
    (hK : ContinuousOn K (triangle a b)) (hc : ContinuousOn c (Icc a b)) :
    ContinuousOn (action b K c) (Icc a b) :=
  triangle_integral_continuous (F := fun p => K p • c p.2)
    (hK.smul (hc.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩)))

/-- The identity gives the derivative of a Volterra integral without
differentiating its possibly only continuous coefficient. -/
theorem action_primitive {K D : ℝ × ℝ → ℝ} {c : ℝ → E}
    (hK : ContinuousOn K (triangle a b)) (hD : ContinuousOn D (triangle a b))
    (hd : ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y, HasDerivAt (fun t => K (t,y)) (D (x,y)) x)
    (hc : ContinuousOn c (Icc a b)) (u : ℝ) (hu : u ∈ Icc a b) :
    action b K c u = ∫ x in u..b, K (x,x) • c x - action b D c x := by
  let F : ℝ × ℝ → E := fun p => D p • c p.2
  have hF : ContinuousOn F (triangle a b) :=
    hD.smul (hc.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩))
  have hdiag : ContinuousOn (fun x => K (x,x)) (Icc a b) :=
    hK.comp (f := fun x => (x,x)) (by fun_prop) (fun _ hx => ⟨hx.1,le_rfl,hx.2⟩)
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hi := ((hdiag.smul hc).mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.2
  have hj := ((action_continuous hD hc).mono hsub).intervalIntegrable_of_Icc
    (μ := volume) hu.2
  have hs : triangle u b ⊆ triangle a b := fun _ hz => ⟨hu.1.trans hz.1,hz.2⟩
  have hsw : (∫ x in u..b, action b D c x) = ∫ y in u..b, ∫ x in u..y, F (x,y) :=
    triangle_swap hu.2 (hF.mono hs)
  rw [intervalIntegral.integral_sub hi hj, hsw]
  have hright : (∫ y in u..b, ∫ x in u..y, F (x,y)) =
      ∫ y in u..b, K (y,y) • c y - K (u,y) • c y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.2]
    intro y hy
    have hm : MapsTo (fun x => (x,y)) (Icc u y) (triangle a b) :=
      fun _ hx => ⟨hu.1.trans hx.1,hx.2,hy.2⟩
    have hder (x : ℝ) (hx : x ∈ Ioo u y) :=
      hd y (hsub hy) x ⟨hu.1.trans_lt hx.1,hx.2⟩
    have he : (∫ x in u..y, D (x,y)) = K (y,y) - K (u,y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        (hK.comp (Continuous.prodMk_left y).continuousOn hm) hder
        ((hD.comp (Continuous.prodMk_left y).continuousOn hm).intervalIntegrable_of_Icc hy.1)
    simp only [F, intervalIntegral.integral_smul_const, he, sub_smul]
  have hk' := Volterra.slice_integrable hu (F := fun z => K z • c z.2)
    (hK.smul (hc.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩)))
  rw [hright, intervalIntegral.integral_sub hi hk', sub_sub_cancel]
  rfl

/-- Closure under one left derivative suffices for the induction. This
applies both to smooth kernels and to their singular weighted averages. -/
structure KernelFamily (a b : ℝ) (P : (ℝ × ℝ → ℝ) → Prop) : Prop where
  continuous : ∀ K, P K → ContinuousOn K (triangle a b)
  diagonal : ∀ K, P K → ContDiffOn ℝ ∞ (fun x => K (x,x)) (Icc a b)
  derivative : ∀ K, P K → ∃ D, P D ∧ ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y,
    HasDerivAt (fun t => K (t,y)) (D (x,y)) x

theorem smooth_family (h : a < b) :
    KernelFamily a b (fun K => ContDiffOn ℝ ∞ K (triangle a b)) where
  continuous _ hk := hk.continuousOn
  diagonal _ hk := hk.comp (f := fun x => (x,x)) (by fun_prop)
    (fun _ hx => ⟨hx.1,le_rfl,hx.2⟩)
  derivative K hk := ⟨leftD a b K,leftD_smooth h hk,leftD_is_derivative hk⟩

namespace KernelFamily
variable {P : (ℝ × ℝ → ℝ) → Prop}

theorem action_gain (fam : KernelFamily a b P) (h : a < b) {K : ℝ × ℝ → ℝ}
    (hk : P K) {c : ℝ → E} {n : ℕ} (hc : ContDiffOn ℝ n c (Icc a b)) :
    ContDiffOn ℝ (n+1 : ℕ) (action b K c) (Icc a b) := by
  induction n generalizing K with
  | zero =>
    obtain ⟨D,hD,hd⟩ := fam.derivative K hk
    have h0 : ContDiffOn ℝ (0:ℕ) (action b D c) (Icc a b) := by
      simpa using action_continuous (fam.continuous D hD) hc.continuousOn
    have hj := ((contDiffOn_infty.mp (fam.diagonal K hk) 0).smul hc).sub h0
    exact (primitive_succ h hj).congr
      (fun u hu => action_primitive (fam.continuous K hk) (fam.continuous D hD)
        hd hc.continuousOn u hu)
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := fam.derivative K hk
    have hu := ih hD (hc.of_le (by exact_mod_cast Nat.le_succ n))
    have hj := ((contDiffOn_infty.mp (fam.diagonal K hk) (n+1)).smul hc).sub hu
    exact (primitive_succ h hj).congr
      (fun u hu => action_primitive (fam.continuous K hk) (fam.continuous D hD)
        hd hc.continuousOn u hu)

/-- Bootstrap a continuous solution, including a smooth nonconstant
factor in front of the integral. -/
theorem bootstrap (fam : KernelFamily a b P) (h : a < b) {K : ℝ × ℝ → ℝ}
    (hk : P K) {g c : ℝ → E} {m : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (hm : ContDiffOn ℝ ∞ m (Icc a b))
    (hc : ContinuousOn c (Icc a b))
    (he : ∀ x ∈ Icc a b, c x = g x + m x • action b K c x) :
    ContDiffOn ℝ ∞ c (Icc a b) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    exact ((contDiffOn_infty.mp hg (n+1)).add
      ((contDiffOn_infty.mp hm (n+1)).smul (fam.action_gain h hk ih))).congr
      (fun x hx => he x hx)

end KernelFamily

theorem Volterra.smooth (h : a < b) {K : ℝ × ℝ → ℝ} {g c : ℝ → E}
    (hK : ContDiffOn ℝ ∞ K (triangle a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hc : ContinuousOn c (Icc a b)) (he : equation a b K g c) :
    ContDiffOn ℝ ∞ c (Icc a b) :=
  (smooth_family h).bootstrap h (K := K) hK hg (m := fun _ => 1) contDiffOn_const hc
    (fun x hx => by rw [one_smul]; exact he x hx)

/-- The weight is kept explicit. Every further left derivative multiplies
the same integrable weight by 1-t. -/
def average (w : ℝ → ℝ) (k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, w t • k (p.1+(p.2-p.1)*t,p.2)

def nextWeight (w : ℝ → ℝ) (t : ℝ) : ℝ := w t * (1-t)

theorem nextWeight_integrable {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1) :
    IntervalIntegrable (nextWeight w) volume 0 1 := hw.mul_continuousOn (by fun_prop)

theorem average_continuous {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k (triangle a b)) :
    ContinuousOn (average w k) (triangle a b) := by
  apply continuous_weighted (F := fun z : (ℝ × ℝ) × ℝ =>
      k (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2)) (triangle_compact a b) hw
  apply hk.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2))
    (by fun_prop)
  intro z hz
  have h := affine_mem hz.1.2.1 hz.2
  exact ⟨hz.1.1.trans h.1,h.2,hz.1.2.2⟩

theorem average_diagonal (w : ℝ → ℝ) (k : ℝ × ℝ → ℝ) (x : ℝ) :
    average w k (x,x) = (∫ t in (0:ℝ)..1, w t) * k (x,x) := by
  simp only [average, sub_self, zero_mul, add_zero, smul_eq_mul, intervalIntegral.integral_mul_const]

theorem average_derivative {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {k D : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (triangle a b)) (hD : ContinuousOn D (triangle a b))
    (hd : ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y, HasDerivAt (fun t => k (t,y)) (D (x,y)) x)
    (y : ℝ) (hy : y ∈ Icc a b) (x : ℝ) (hx : x ∈ Ioo a y) :
    HasDerivAt (fun u => average w k (u,y)) (average (nextWeight w) D (x,y)) x := by
  let F (u t : ℝ) := w t • k (u+(y-u)*t,y)
  let G (u t : ℝ) := nextWeight w t • D (u+(y-u)*t,y)
  have hmem (u : ℝ) (hu : u ∈ Ioo a y) :
      MapsTo (fun t => (u+(y-u)*t,y)) (uIcc (0:ℝ) 1) (triangle a b) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h := affine_mem hu.2.le ht
    exact ⟨hu.1.le.trans h.1,h.2,hy.2⟩
  have hFi (u : ℝ) (hu : u ∈ Ioo a y) :
      IntegrableOn (F u) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (hw.smul_continuousOn (hk.comp (by fun_prop) (hmem u hu)))
  have hGi : IntegrableOn (G x) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((nextWeight_integrable hw).smul_continuousOn
        (hD.comp (by fun_prop) (hmem x hx)))
  obtain ⟨M,hM⟩ := (triangle_compact a b).exists_bound_of_continuousOn hD
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hx.1 hx.2)
  have hi : IntegrableOn w (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hw
  simp only [average,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun t => ‖w t‖ * M) hε ?_ (hFi x hx) hGi.aestronglyMeasurable
    ?_ ((Integrable.norm hi).mul_const M) ?_).2
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (hFi u hu).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro u hu
    have ha : t ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
    unfold G nextWeight
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
      mul_right_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) (sub_le_self 1 ht.1.le)).trans
        (hM _ (hmem u (hball hu) ha))) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro u hu
    have hh := hball hu
    have ha : u+(y-u)*t ∈ Ioo a y := by
      have hm := affine_mem hh.2.le (Ioo_subset_Icc_self ht)
      exact ⟨hh.1.trans_le hm.1,by linarith only [mul_lt_of_lt_one_right (sub_pos.mpr hh.2) ht.2]⟩
    have hg : HasDerivAt (fun z => z+(y-z)*t) (1-t) u := by
      simpa using (hasDerivAt_id' u).add (((hasDerivAt_id' u).const_sub y).mul_const t)
    apply (((hd y hy _ ha).comp u hg).const_mul (w t)).congr_deriv
    simp only [G, nextWeight, smul_eq_mul]
    ring

def Averaged (a b : ℝ) (K : ℝ × ℝ → ℝ) : Prop :=
  ∃ w k, IntervalIntegrable w volume 0 1 ∧ ContDiffOn ℝ ∞ k (triangle a b) ∧ K = average w k

theorem averaged_family (h : a < b) : KernelFamily a b (Averaged a b) := by
  constructor
  · rintro _ ⟨w,k,hw,hk,rfl⟩
    exact average_continuous hw hk.continuousOn
  · rintro _ ⟨w,k,_,hk,rfl⟩
    simp only [average_diagonal]
    exact contDiffOn_const.mul ((smooth_family h).diagonal k hk)
  · rintro _ ⟨w,k,hw,hk,rfl⟩
    have hd := leftD_smooth h hk
    exact ⟨average (nextWeight w) (leftD a b k),
      ⟨_,_,nextWeight_integrable hw,hd,rfl⟩,
      average_derivative hw hk.continuousOn hd.continuousOn (leftD_is_derivative hk)⟩

theorem primitive_unique (h : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ∀ x ∈ Icc a b, (∫ y in x..b, f y) = ∫ y in x..b, g y) :
    EqOn f g (Icc a b) := by
  have hi : EqOn f g (Ioo a b) := by
    intro x hx
    have hl : (fun t => ∫ y in t..b, f y) =ᶠ[𝓝 x] (fun t => ∫ y in t..b, g y) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
      exact he t ht
    exact neg_injective ((integral_derivative hx hf).unique
      ((integral_derivative hx hg).congr_of_eventuallyEq hl))
  exact hi.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo h.ne])

/-- Smooth first-kind Volterra inversion, with support and uniqueness
among all continuous coefficients. -/
theorem KernelFamily.invert {P : (ℝ × ℝ → ℝ) → Prop} (fam : KernelFamily a b P)
    (ha : a ≤ d) (hb : d < b) {K : ℝ × ℝ → ℝ} (hk : P K)
    (hne : ∀ x ∈ Icc a b, K (x,x) ≠ 0)
    {G : ℝ → E} (hG : ContDiffOn ℝ ∞ G (Icc a b)) (hz : EqOn G 0 (Icc d b)) :
    ∃ c : ℝ → E, ContDiffOn ℝ ∞ c (Icc a b) ∧ EqOn c 0 (Icc d b) ∧
      (∀ x ∈ Icc a b, action b K c x = ∫ y in x..b, G y) ∧
      ∀ f : ℝ → E, ContinuousOn f (Icc a b) →
        (∀ x ∈ Icc a b, action b K f x = ∫ y in x..b, G y) → EqOn f c (Icc a b) := by
  have h := ha.trans_lt hb
  obtain ⟨D,hD,hd⟩ := fam.derivative K hk
  let m : ℝ → ℝ := fun x => (K (x,x))⁻¹
  have hm : ContDiffOn ℝ ∞ m (Icc a b) := (fam.diagonal K hk).inv hne
  let M : ℝ × ℝ → ℝ := fun p => m p.1 * D p
  have hM : ContinuousOn M (triangle a b) :=
    (hm.continuousOn.comp continuous_fst.continuousOn
      (fun _ hp => ⟨hp.1,hp.2.1.trans hp.2.2⟩)).mul (fam.continuous D hD)
  let g : ℝ → E := fun t => m t • G t
  have hg : ContDiffOn ℝ ∞ g (Icc a b) := hm.smul hG
  have hgz : EqOn g 0 (Icc d b) := fun x hx => by simp [g,hz hx]
  obtain ⟨c,hc,he,hu⟩ := Volterra.exists_unique h.le hM hg.continuousOn
  have hact (f : ℝ → E) (x : ℝ) :
      (∫ v in x..b, M (x,v) • f v) = m x • action b D f x := by
    simp only [M, action, mul_smul, intervalIntegral.integral_smul]
  have he' (x : ℝ) (hx : x ∈ Icc a b) : c x = g x + m x • action b D c x :=
    (he x hx).trans (by rw [hact])
  refine ⟨c,fam.bootstrap h hD hg hm hc he',
    Volterra.tail_zero ha hb.le hM hg.continuousOn hc he hgz,?_,?_⟩
  · intro x hx
    rw [action_primitive (fam.continuous K hk) (fam.continuous D hD) hd hc x hx]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro t ht
    have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1,ht.2⟩
    change K (t,t) • c t - action b D c t = G t
    rw [he' t ht']
    unfold g m
    rw [← smul_add, smul_inv_smul₀ (hne t ht'), add_sub_cancel_right]
  · intro f hf hf'
    have hp := action_primitive (fam.continuous K hk) (fam.continuous D hD) hd hf
    have hi := primitive_unique h
      (((fam.diagonal K hk).continuousOn.smul hf).sub
        (action_continuous (fam.continuous D hD) hf)) hG.continuousOn
      (fun t ht => (hp t ht).symm.trans (hf' t ht))
    apply hu f hf
    intro t ht
    have hh : K (t,t) • f t - action b D f t = G t := hi ht
    rw [hact,show g t = m t • G t from rfl,← smul_add,← sub_eq_iff_eq_add.mp hh]
    exact (inv_smul_smul₀ (hne t ht) _).symm

/-- Section 10 on a closed interval. The coefficient is smooth and has
the same terminal zero interval as the requested profile. No smoothness
or nonvanishing hypothesis is imposed on the kernel off the triangle. -/
theorem solve_smooth (ha : a ≤ d) (hb : d < b) {k : ℝ × ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (triangle a b)) (hne : ∀ x ∈ Icc a b, k (x,x) ≠ 0)
    {R : ℝ → E} (hR : ContDiffOn ℝ ∞ R (Icc a b)) (hz : EqOn R 0 (Icc d b)) :
    ∃ c : ℝ → E, ContDiffOn ℝ ∞ c (Icc a b) ∧ EqOn c 0 (Icc d b) ∧
      (∀ x ∈ Icc a b, transform b (fun y => k (x,y) • c y) x = R x) ∧
      ∀ f : ℝ → E, ContinuousOn f (Icc a b) →
        (∀ x ∈ Icc a b, transform b (fun y => k (x,y) • f y) x = R x) → EqOn f c (Icc a b) := by
  have h := ha.trans_lt hb
  let g := fun x => -derivWithin R (Icc a b) x
  have hg : ContDiffOn ℝ ∞ g (Icc a b) :=
    (hR.derivWithin (uniqueDiffOn_Icc h) (by simp)).neg
  have ht := derivative_tail_zero ha hb (hR.differentiableOn (by simp)) hz
  have hgz : EqOn g 0 (Icc d b) := fun x hx => by simp [g,ht hx]
  have hp (x : ℝ) (hx : x ∈ Icc a b) :
      transform b R x = ∫ y in x..b, transform b g y :=
    transform_primitive hg.continuousOn (primitive_of_deriv ha hb hR hz) hx
  let K := average density k
  have hm : Averaged a b K := ⟨_,_,density_integrable,hk,rfl⟩
  have hn (x : ℝ) (hx : x ∈ Icc a b) : K (x,x) ≠ 0 := by
    rw [show K (x,x) = kernel k x x from rfl, kernel_diagonal]
    exact mul_ne_zero Real.pi_ne_zero (hne x hx)
  obtain ⟨c,hc,hcz,he,hu⟩ := (averaged_family h).invert ha hb hm hn
    (transform_smooth ha hb hg hgz) (transform_tail_zero hgz)
  let A (f : ℝ → E) (x : ℝ) := transform b (fun y => k (x,y) • f y) x
  have hcomp (f : ℝ → E) (hf : ContinuousOn f (Icc a b)) (x : ℝ) (hx : x ∈ Icc a b) :
      transform b (A f) x = action b K f x :=
    weighted_transform hx.2 (hk.continuousOn.mono (fun _ hp => ⟨hx.1.trans hp.1,hp.2⟩))
      (hf.mono (Icc_subset_Icc hx.1 le_rfl))
  have hAc : ContinuousOn (A c) (Icc a b) :=
    row_continuous (F := fun p => k p • c p.2)
      (hk.continuousOn.smul (hc.continuousOn.comp continuous_snd.continuousOn
        (fun _ hq => ⟨hq.1.trans hq.2.1,hq.2.2⟩)))
  refine ⟨c,hc,hcz,injective h hAc hR.continuousOn ?_,?_⟩
  · intro x hx
    exact (hcomp c hc.continuousOn x hx).trans ((he x hx).trans (hp x hx).symm)
  · intro f hf hf'
    have hh : EqOn (A f) R (Icc a b) := fun x hx => hf' x hx
    apply hu f hf
    intro x hx
    exact (hcomp f hf x hx).symm.trans
      ((transform_congr hx.2 (hh.mono (Icc_subset_Icc hx.1 le_rfl))).trans (hp x hx))

/-- A cutoff before the smallest sampled latitude gives a globally smooth
compactly supported coefficient with the same prescribed Abel averages. -/
theorem solve_supported {m : ℝ} (ha : a < m) (hm : m < d) (hb : d < b)
    {k : ℝ × ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (triangle a b))
    (hne : ∀ x ∈ Icc a b, k (x,x) ≠ 0)
    {R : ℝ → E} (hR : ContDiffOn ℝ ∞ R (Icc a b)) (hz : EqOn R 0 (Icc d b)) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo a b ∧
      ∀ x ∈ Icc m b, transform b (fun y => k (x,y) • f y) x = R x := by
  obtain ⟨c,hc,hcz,he,_⟩ := solve_smooth (ha.trans hm).le hb hk hne hR hz
  let center := (m+d)/2
  let r := (d-m)/2
  let ε := min (m-a) (b-d) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  let β : ContDiffBump center := ⟨r,r+ε,half_pos (sub_pos.mpr hm),lt_add_of_pos_right _ hε⟩
  have hs : Metric.closedBall center β.rOut ⊆ Ioo a b := by
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(r+ε) ≤ x-center ∧ x-center ≤ r+ε at hx
    dsimp only [r,ε,center] at hx
    constructor <;> linarith [min_le_left (m-a) (b-d), min_le_right (m-a) (b-d)]
  let f := fun x => β x • c x
  have hsupport : tsupport f ⊆ Ioo a b :=
    (tsupport_smul_subset_left β c).trans (by rw [β.tsupport_eq]; exact hs)
  refine ⟨f,?_,β.hasCompactSupport.smul_right,hsupport,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ioo a b
    · exact (β.contDiff (n := ⊤)).contDiffAt.smul
        (hc.contDiffAt (Icc_mem_nhds hx.1 hx.2))
    · have hn : x ∉ Metric.closedBall center β.rOut := fun h => hx (hs h)
      apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      have hd : β.rOut < dist x center := lt_of_not_ge
        (fun h => hn (Metric.mem_closedBall.mpr h))
      have hdist : Continuous (fun y : ℝ => dist y center) := continuous_id'.dist continuous_const
      filter_upwards [continuousAt_const.eventually_lt hdist.continuousAt hd] with y hy
      simp [f,β.zero_of_le_dist hy.le]
  · intro x hx
    refine Eq.trans (transform_congr hx.2 ?_) (he x ⟨ha.le.trans hx.1,hx.2⟩)
    intro y hy
    have hf : f y = c y := by
      rcases le_total y d with hl | hr
      · have hi : y ∈ Metric.closedBall center β.rIn := by
          rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
          change -((d-m)/2) ≤ y-(m+d)/2 ∧ y-(m+d)/2 ≤ (d-m)/2
          constructor <;> linarith [hx.1,hy.1]
        simp [f,β.one_of_mem_closedBall hi]
      · simp [f,hcz (show y ∈ Icc d b from ⟨hr,hy.2⟩)]
    exact congrArg (fun z => k (x,y) • z) hf

end Twisted.Abel
end

import Mathlib

/-!
# The Abel transformation and its square

The inverse square root is zero on nonpositive inputs.  This convention
extends the triangular integrand by zero in the missing half of the square.
It also makes the values on the singular diagonal immaterial.  Integrability
is proved before applying Fubini.  The coefficient can take values in a
real Banach space, including the complex numbers.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Abel
open MeasureTheory Filter Set

def root (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

theorem root_nonneg (x : ℝ) : 0 ≤ root x := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem root_zero {x : ℝ} (h : x ≤ 0) : root x = 0 := by
  rw [root, Real.sqrt_eq_zero_of_nonpos h, inv_zero]

def density (t : ℝ) : ℝ := root t * root (1 - t)

theorem density_nonneg (t : ℝ) : 0 ≤ density t :=
  mul_nonneg (root_nonneg _) (root_nonneg _)

theorem density_derivative (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.arcsin (2*x-1)) (density t) t := by
  have h1 : 2*t-1 ≠ -1 := by linarith [ht.1]
  have h2 : 2*t-1 ≠ 1 := by linarith [ht.2]
  have hl : HasDerivAt (fun x : ℝ => 2*x-1) 2 t := by
    simpa using (((hasDerivAt_id' t).const_mul (2:ℝ)).sub_const 1)
  apply ((Real.hasDerivAt_arcsin h1 h2).comp t hl).congr_deriv
  rw [show 1-(2*t-1)^2 = 2^2 * (t*(1-t)) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul ht.1.le]
  simp only [density, root, one_div, mul_inv]
  ring

theorem density_integrable : IntervalIntegrable density volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) density_derivative
    (fun t _ => density_nonneg t)

theorem density_mass : (∫ t in (0:ℝ)..1, density t) = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop) density_derivative density_integrable]
  norm_num [Real.arcsin_one, Real.arcsin_neg_one]

def weight (u s v : ℝ) : ℝ := root (s-u) * root (v-s)

theorem weight_nonneg (u s v : ℝ) : 0 ≤ weight u s v :=
  mul_nonneg (root_nonneg _) (root_nonneg _)

theorem weight_affine {u v : ℝ} (h : u < v) (t : ℝ) :
    (v-u) * weight u (u + (v-u)*t) v = density t := by
  have hp := sub_pos.mpr h
  have he : (v-u) * ((Real.sqrt (v-u))⁻¹ * (Real.sqrt (v-u))⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  unfold weight density root
  rw [show u+(v-u)*t-u = (v-u)*t by ring, show v-(u+(v-u)*t) = (v-u)*(1-t) by ring,
    Real.sqrt_mul hp.le, Real.sqrt_mul hp.le, mul_inv, mul_inv]
  linear_combination (Real.sqrt t)⁻¹ * (Real.sqrt (1-t))⁻¹ * he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_substitution {u v : ℝ} (h : u < v) (F : ℝ → E) :
    (∫ s in u..v, weight u s v • F s) =
      ∫ t in (0:ℝ)..1, density t • F (u+(v-u)*t) := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => weight u s v • F s) (v-u) u
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, ← intervalIntegral.integral_smul] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smul_smul, weight_affine h]

theorem weight_mass {u v : ℝ} (h : u < v) :
    (∫ s in u..v, weight u s v) = Real.pi := by
  simpa only [smul_eq_mul, mul_one, density_mass] using
    weight_substitution h (fun _ => (1:ℝ))

/-- The zero extension allows the single fixed upper bound b in Fubini. -/
theorem weight_extend {u v b : ℝ} (h : u < v) (hv : v ≤ b) (F : ℝ → E) :
    (∫ s in Ioo u b, weight u s v • F s) = ∫ s in u..v, weight u s v • F s := by
  have hz (s : ℝ) (hs : s ∉ Ioo u v) : weight u s v • F s = 0 := by
    rcases le_or_gt s u with ha | ha
    · rw [weight, root_zero (sub_nonpos.mpr ha), zero_mul, zero_smul]
    have hl : v ≤ s := le_of_not_gt (fun h' => hs ⟨ha,h'⟩)
    rw [weight, root_zero (sub_nonpos.mpr hl), mul_zero, zero_smul]
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ioo u b)) hz
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hv)] at he
  rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo, he]

theorem weight_on_square {u b v : ℝ} (hv : v ∈ Ioo u b) :
    (∫ s in Ioo u b, weight u s v) = Real.pi := by
  simpa only [smul_eq_mul, mul_one, weight_mass hv.1] using
    weight_extend hv.1 hv.2.le (fun _ => (1:ℝ))

/-- Absolute integrability follows by slicing in the order with constant
inner mass. This uses no interchange of integrals. -/
theorem weight_integrable (u b : ℝ) :
    Integrable (fun z : ℝ × ℝ => weight u z.1 z.2)
      ((volume.restrict (Ioo u b)).prod (volume.restrict (Ioo u b))) := by
  have hm : Measurable (fun z : ℝ × ℝ => weight u z.1 z.2) :=
    ((measurable_fst.sub measurable_const).sqrt.inv).mul
      ((measurable_snd.sub measurable_fst).sqrt.inv)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    by_contra hn
    exact Real.pi_ne_zero ((weight_on_square hv).symm.trans (integral_undef hn))
  · have hπ : IntegrableOn (fun _ : ℝ => Real.pi) (Ioo u b) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    apply Integrable.congr hπ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp only [Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact (weight_on_square hv).symm

def triangle (u b : ℝ) : Set (ℝ × ℝ) := {z | u ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b}

theorem triangle_compact (u b : ℝ) : IsCompact (triangle u b) := by
  have he : triangle u b = (Icc u b ×ˢ Icc u b) ∩ {z : ℝ × ℝ | z.1 ≤ z.2} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.1,h.2.1.trans h.2.2⟩,⟨h.1.trans h.2.1,h.2.2⟩⟩,h.2.1⟩,
      fun h => ⟨h.1.1.1,h.2,h.1.2.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

/-- Only continuity on the closed triangle is used. Outside it, clipping
the second coordinate gives a measurable representative on the square. -/
theorem weighted_integrable {u b : ℝ} {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle u b)) :
    Integrable (fun z : ℝ × ℝ => weight u z.1 z.2 • F z)
      ((volume.restrict (Ioo u b)).prod (volume.restrict (Ioo u b))) := by
  let clip : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, max z.1 z.2)
  have hc : Continuous clip := continuous_fst.prodMk (continuous_fst.max continuous_snd)
  have hm : MapsTo clip (Ioo u b ×ˢ Ioo u b) (triangle u b) :=
    fun _ h => ⟨h.1.1.le, le_max_left _ _, max_le h.1.2.le h.2.2.le⟩
  have he : (fun z : ℝ × ℝ => weight u z.1 z.2 • F z) =
      (fun z : ℝ × ℝ => weight u z.1 z.2 • (F ∘ clip) z) := by
    funext z
    rcases le_total z.1 z.2 with h | h
    · simp [clip, max_eq_right h]
    · simp [weight, root_zero (sub_nonpos.mpr h)]
  obtain ⟨C,hC⟩ := (triangle_compact u b).exists_bound_of_continuousOn hF
  have hw := weight_integrable u b
  rw [he, Measure.prod_restrict]
  rw [Measure.prod_restrict] at hw
  apply (hw.mul_const C).mono'
  · exact hw.aestronglyMeasurable.smul
      ((hF.comp hc.continuousOn hm).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hC _ (hm hz)) (weight_nonneg _ _ _)

def transform (b : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  ∫ v in u..b, root (v-u) • f v

theorem transform_extend {u s b : ℝ} (hs : s ∈ Icc u b) (f : ℝ → E) :
    (∫ v in Ioo u b, root (v-s) • f v) = transform b f s := by
  have h := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ioo u b)) (s := Ioi s) (f := fun v => root (v-s) • f v)
    (fun v hv => by dsimp only; rw [root_zero (sub_nonpos.mpr (not_lt.mp hv)), zero_smul])
  have he : Ioi s ∩ Ioo u b = Ioo s b := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans_lt h.1,h.2⟩⟩
  rw [Measure.restrict_restrict measurableSet_Ioi, he] at h
  rw [transform, intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo, h]

def row (b : ℝ) (F : ℝ × ℝ → E) (s : ℝ) : E :=
  transform b (fun v => F (s,v)) s

def column (u : ℝ) (F : ℝ × ℝ → E) (v : ℝ) : E :=
  ∫ t in (0:ℝ)..1, density t • F (u+(v-u)*t,v)

theorem row_eq {u s b : ℝ} (hs : s ∈ Ioo u b) (F : ℝ × ℝ → E) :
    (∫ v in Ioo u b, weight u s v • F (s,v)) = root (s-u) • row b F s := by
  simp only [weight, mul_smul, integral_smul]
  exact congrArg (fun x => root (s-u) • x)
    (transform_extend (Ioo_subset_Icc_self hs) (fun v => F (s,v)))

theorem column_eq {u v b : ℝ} (hv : v ∈ Ioo u b) (F : ℝ × ℝ → E) :
    (∫ s in Ioo u b, weight u s v • F (s,v)) = column u F v :=
  (weight_extend hv.1 hv.2.le (fun s => F (s,v))).trans
    (weight_substitution hv.1 (fun s => F (s,v)))

theorem outer_integrable {u b : ℝ} (h : u ≤ b) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle u b)) :
    IntervalIntegrable (fun s => root (s-u) • row b F s) volume u b ∧
      IntervalIntegrable (column u F) volume u b := by
  have hi := weighted_integrable hF
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr
    apply hi.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact row_eq hs F
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr
    apply hi.integral_prod_right.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact column_eq hv F

/-- Reversal of order and the affine change of variable on each slice. -/
theorem reverse_order {u b : ℝ} (h : u ≤ b) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle u b)) :
    transform b (row b F) u = ∫ v in u..b, column u F v := by
  simp only [transform, intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  have he := integral_integral_swap
    (f := fun s v => weight u s v • F (s,v)) (weighted_integrable hF)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (row_eq hs F).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact column_eq hv F

variable [CompleteSpace E]

def kernel (k : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := column u k v

theorem kernel_diagonal (k : ℝ × ℝ → ℝ) (u : ℝ) :
    kernel k u u = Real.pi * k (u,u) := by
  simp only [kernel, column, sub_self, zero_mul, add_zero, smul_eq_mul,
    intervalIntegral.integral_mul_const, density_mass]

theorem kernel_diagonal_pos {k : ℝ × ℝ → ℝ} {u : ℝ} (hk : 0 < k (u,u)) :
    0 < kernel k u u := by
  rw [kernel_diagonal]
  exact mul_pos Real.pi_pos hk

/-- The composed equation for a continuous scalar kernel and a possibly
complex-valued coefficient, with no assumptions outside the triangle. -/
theorem weighted_transform {u b : ℝ} (h : u ≤ b) {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (triangle u b)) {c : ℝ → E} (hc : ContinuousOn c (Icc u b)) :
    transform b (fun s => transform b (fun v => k (s,v) • c v) s) u =
      ∫ v in u..b, kernel k u v • c v := by
  let F : ℝ × ℝ → E := fun z => k z • c z.2
  have hF : ContinuousOn F (triangle u b) :=
    hk.smul (hc.comp continuous_snd.continuousOn (fun _ hz => ⟨hz.1.trans hz.2.1,hz.2.2⟩))
  refine (reverse_order h hF).trans ?_
  apply intervalIntegral.integral_congr
  intro v _
  simp only [F, kernel, column, ← mul_smul, smul_eq_mul, intervalIntegral.integral_smul_const]

/-- A²f(u) = π times the integral of f from u to b. -/
theorem square {u b : ℝ} (h : u ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Icc u b)) :
    transform b (transform b f) u = Real.pi • ∫ v in u..b, f v := by
  have he := weighted_transform h (k := fun _ => (1:ℝ)) continuousOn_const hf
  have hk (v : ℝ) : kernel (fun _ => 1) u v = Real.pi := by
    simp only [kernel, column, smul_eq_mul, mul_one, density_mass]
  simpa only [one_smul, hk, intervalIntegral.integral_smul] using he

omit [CompleteSpace E] in
theorem transform_congr {u b : ℝ} (h : u ≤ b) {f g : ℝ → E}
    (e : EqOn f g (Icc u b)) : transform b f u = transform b g u := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact fun x hx => congrArg (fun v => root (x-u) • v) (e hx)

theorem integral_derivative {a x b : ℝ} (hx : x ∈ Ioo a b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    HasDerivAt (fun u => ∫ v in u..b, f v) (-f x) x := by
  apply intervalIntegral.integral_hasDerivAt_left
  · exact (hf.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc hx.2.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx
  · exact hf.continuousAt (Icc_mem_nhds hx.1 hx.2)

/-- Injectivity on a nondegenerate closed interval, including the end values. -/
theorem injective {a b : ℝ} (h : a < b) {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (e : EqOn (transform b f) (transform b g) (Icc a b)) : EqOn f g (Icc a b) := by
  have he : EqOn (fun u => ∫ v in u..b, f v) (fun u => ∫ v in u..b, g v) (Icc a b) := by
    intro u hu
    have hs : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
    have ht := transform_congr hu.2 (e.mono hs)
    rw [square hu.2 (hf.mono hs), square hu.2 (hg.mono hs)] at ht
    exact smul_right_injective E Real.pi_ne_zero ht
  have hi : EqOn f g (Ioo a b) := by
    intro x hx
    have hd := integral_derivative hx hf
    have hd' := integral_derivative hx hg
    exact neg_injective (hd.unique (hd'.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2))))
  exact hi.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo h.ne])

theorem root_integrable : IntervalIntegrable root volume 0 1 := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => 2 * Real.sqrt x) (root t) t := by
    apply ((Real.hasDerivAt_sqrt ht.1.ne').const_mul (2:ℝ)).congr_deriv
    simp only [root, div_eq_mul_inv, mul_inv]
    ring
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) hd (fun t _ => root_nonneg t)

/-- Removing the variable endpoint makes the remaining singular factor
independent of the parameter. The zero-length case is included. -/
theorem transform_substitution {u b : ℝ} (h : u ≤ b) (f : ℝ → E) :
    transform b f u =
      Real.sqrt (b-u) • ∫ t in (0:ℝ)..1, root t • f (u+(b-u)*t) := by
  rcases h.eq_or_lt with rfl | h
  · simp [transform]
  have h' := sub_pos.mpr h
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun v => root (v-u) • f v) (b-u) u
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, ← intervalIntegral.integral_smul] at he
  rw [transform, ← he, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  have hs : (b-u) * (Real.sqrt (b-u))⁻¹ = Real.sqrt (b-u) := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr h').ne', Real.mul_self_sqrt h'.le]
  simp only [smul_smul, root, add_sub_cancel_left, Real.sqrt_mul h'.le, mul_inv, ← mul_assoc, hs]

omit [CompleteSpace E] in
theorem transform_integrable {u b : ℝ} (h : u ≤ b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc u b)) :
    IntervalIntegrable (fun v => root (v-u) • f v) volume u b := by
  have hd (v : ℝ) (hv : v ∈ Ioo u b) :
      HasDerivAt (fun x => 2 * Real.sqrt (x-u)) (root (v-u)) v := by
    have he := ((hasDerivAt_id' v).sub_const u).sqrt (sub_pos.mpr hv.1).ne'
    apply (he.const_mul (2:ℝ)).congr_deriv
    simp only [root, div_eq_mul_inv, mul_inv]
    ring
  have hi : IntervalIntegrable (fun v => root (v-u)) volume u b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) hd (fun t _ => root_nonneg _))
  exact hi.smul_continuousOn (by rwa [uIcc_of_le h])

omit [CompleteSpace E] in
theorem continuous_weighted {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (hs : IsCompact S) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {F : X × ℝ → E} (hF : ContinuousOn F (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..1, w t • F (x,t)) S := by
  obtain ⟨M,hM⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hw
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_of_dominated (F := fun x : S => fun t => w t • F (x.val,t))
    (bound := fun t => ‖w t‖ * M)
  · intro x
    have hc : ContinuousOn (fun t => F (x.val,t)) (Ioc 0 1) :=
      hF.comp (Continuous.prodMk_right x.val).continuousOn
        (fun _ ht => ⟨x.property,Ioc_subset_Icc_self ht⟩)
    exact hi.aestronglyMeasurable.smul (hc.aestronglyMeasurable measurableSet_Ioc)
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨x.property,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · exact (Integrable.norm hi).mul_const M
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact continuous_const.smul
      (hF.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun x => ⟨x.property,Ioc_subset_Icc_self ht⟩))

theorem affine_mem {x y t : ℝ} (h : x ≤ y) (ht : t ∈ Icc (0:ℝ) 1) :
    x+(y-x)*t ∈ Icc x y := by
  have hz := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hz ht.1),
    by linarith only [mul_le_of_le_one_right hz ht.2]⟩

theorem kernel_continuous {a b : ℝ} {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k (triangle a b)) :
    ContinuousOn (fun p : ℝ × ℝ => kernel k p.1 p.2) (triangle a b) := by
  apply continuous_weighted (F := fun z : (ℝ × ℝ) × ℝ =>
      k (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2)) (triangle_compact a b) density_integrable
  apply hk.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2))
    (by fun_prop)
  intro z hz
  have h := affine_mem hz.1.2.1 hz.2
  exact ⟨hz.1.1.trans h.1,h.2,hz.1.2.2⟩

theorem row_continuous {a b : ℝ} {F : ℝ × ℝ → E} (hF : ContinuousOn F (triangle a b)) :
    ContinuousOn (row b F) (Icc a b) := by
  let G : ℝ × ℝ → E := fun z => F (z.1,z.1+(b-z.1)*z.2)
  have hg : ContinuousOn G (Icc a b ×ˢ Icc 0 1) := by
    apply hF.comp (f := fun z : ℝ × ℝ => (z.1,z.1+(b-z.1)*z.2)) (by fun_prop)
    exact fun _ hz => ⟨hz.1.1,affine_mem hz.1.2 hz.2⟩
  have hc : ContinuousOn (fun x => Real.sqrt (b-x)) (Icc a b) := by fun_prop
  apply (hc.smul (continuous_weighted isCompact_Icc root_integrable hg)).congr
  intro x hx
  exact transform_substitution hx.2 (fun t => F (x,t))

theorem transform_continuous {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (transform b f) (Icc a b) :=
  row_continuous (F := fun z => f z.2)
    (hf.comp continuous_snd.continuousOn (fun _ hz => ⟨hz.1.trans hz.2.1,hz.2.2⟩))

/-! ## Existence and uniqueness for the resulting Volterra equation

An exponential change of the unknown makes the integral operator a strict
contraction on the original closed interval.  There is no smallness
condition on the size of the continuous kernel.
-/

omit [CompleteSpace E] in
theorem triangle_integral_continuous {a b : ℝ} {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle a b)) :
    ContinuousOn (fun x => ∫ y in x..b, F (x,y)) (Icc a b) := by
  let G : ℝ × ℝ → E := fun z => F (z.1,z.1+(b-z.1)*z.2)
  have hg : ContinuousOn G (Icc a b ×ˢ Icc 0 1) := by
    apply hF.comp (f := fun z : ℝ × ℝ => (z.1,z.1+(b-z.1)*z.2)) (by fun_prop)
    exact fun _ hz => ⟨hz.1.1,affine_mem hz.1.2 hz.2⟩
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hc : ContinuousOn (fun x => b-x) (Icc a b) := by fun_prop
  apply (hc.smul (continuous_weighted isCompact_Icc hi hg)).congr
  intro x _
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun v => F (x,v)) (b-x) x
  simpa only [G, one_smul, mul_zero, add_zero, mul_one, add_sub_cancel] using he.symm

theorem exp_integral_le {L : ℝ} (hL : 0 < L) (t b : ℝ) :
    (∫ y in t..b, Real.exp (L*(t-y))) ≤ L⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun y => Real.exp (L*y)) t,
    intervalIntegral.integral_comp_mul_left Real.exp hL.ne', integral_exp,
    sub_self, mul_zero, Real.exp_zero, smul_eq_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hL.le)
    (sub_le_self _ (Real.exp_pos _).le)

def damp (L : ℝ) (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (L * (p.1 - p.2)) * K p

omit [CompleteSpace E] in
theorem damp_continuous {a b : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (triangle a b)) (L : ℝ) :
    ContinuousOn (damp L K) (triangle a b) :=
  ContinuousOn.mul (by fun_prop) hK

def equation (a b : ℝ) (K : ℝ × ℝ → ℝ) (g f : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, f t = g t + ∫ y in t..b, K (t,y) • f y

namespace Volterra
variable {a b : ℝ} {K : ℝ × ℝ → ℝ} {g : ℝ → E}

omit [CompleteSpace E] in
theorem damped_field (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (L : ℝ) (x : C(Icc a b,E)) :
    ContinuousOn (fun p : ℝ × ℝ => damp L K p • x (projIcc a b h p.2)) (triangle a b) :=
  (damp_continuous hK L).smul
    (x.continuous.comp (continuous_projIcc.comp continuous_snd)).continuousOn

def operator (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) (L : ℝ) (x : C(Icc a b,E)) : C(Icc a b,E) :=
  ⟨fun t => Real.exp (L*t.val) • g t.val +
      ∫ y in t.val..b, damp L K (t.val,y) • x (projIcc a b h y),
    continuousOn_iff_continuous_restrict.mp
      ((((continuous_const.mul continuous_id').rexp).continuousOn.smul hg).add
        (triangle_integral_continuous (damped_field h hK L x)))⟩

omit [CompleteSpace E] in
omit [NormedSpace ℝ E] in
theorem slice_integrable {t : ℝ} (ht : t ∈ Icc a b) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (triangle a b)) :
    IntervalIntegrable (fun y => F (t,y)) volume t b :=
  (hF.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hy => ⟨ht.1,hy⟩)).intervalIntegrable_of_Icc ht.2

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
theorem operator_lipschitz (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hb : ∀ z ∈ triangle a b, ‖K z‖ ≤ M) (x y : C(Icc a b,E)) :
    dist (operator h hK hg L x) (operator h hK hg L y) ≤ (M / L) * dist x y := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let A := fun (z : C(Icc a b,E)) (v : ℝ) => damp L K (t.val,v) • z (projIcc a b h v)
  have hi (z : C(Icc a b,E)) : IntervalIntegrable (A z) volume t.val b :=
    slice_integrable t.property (damped_field h hK L z)
  change dist (Real.exp (L*t.val) • g t.val + ∫ v in t.val..b, A x v)
    (Real.exp (L*t.val) • g t.val + ∫ v in t.val..b, A y v) ≤ _
  rw [dist_add_left, dist_eq_norm_sub, ← intervalIntegral.integral_sub (hi x) (hi y)]
  refine (intervalIntegral.norm_integral_le_integral_norm t.property.2).trans ?_
  have hc : Continuous (fun v : ℝ => Real.exp (L*(t.val-v)) * (M * dist x y)) := by fun_prop
  refine (intervalIntegral.integral_mono_on t.property.2 ((hi x).sub (hi y)).norm
    (hc.intervalIntegrable _ _) ?_).trans ?_
  · intro v hv
    dsimp only [A]
    rw [← smul_sub, norm_smul, damp, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← dist_eq_norm_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _ ⟨t.property.1,hv⟩)
      (ContinuousMap.dist_apply_le_dist _) dist_nonneg hM) (Real.exp_pos _).le
  · rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (exp_integral_le hL t.val b)
      (mul_nonneg hM dist_nonneg)).trans (by rw [div_eq_mul_inv]; exact le_of_eq (by ring))

omit [CompleteSpace E] in
theorem fixed_iff (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) (L : ℝ) (x : C(Icc a b,E)) (f : ℝ → E)
    (he : ∀ t (ht : t ∈ Icc a b), x ⟨t,ht⟩ = Real.exp (L*t) • f t) :
    Function.IsFixedPt (operator h hK hg L) x ↔ equation a b K g f := by
  have ho (t : Icc a b) : operator h hK hg L x t =
      Real.exp (L*t.val) • (g t.val + ∫ v in t.val..b, K (t.val,v) • f v) := by
    rw [smul_add, ← intervalIntegral.integral_smul]
    change Real.exp (L*t.val) • g t.val +
      (∫ y in t.val..b, damp L K (t.val,y) • x (projIcc a b h y)) = _
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.2]
    intro y hy
    have hy' : y ∈ Icc a b := ⟨t.property.1.trans hy.1, hy.2⟩
    simp only [projIcc_of_mem h hy', he, damp, smul_smul]
    rw [mul_right_comm, ← Real.exp_add, show L*(t.val-y)+L*y = L*t.val by ring]
  constructor
  · intro hv t ht
    have hv' : operator h hK hg L x ⟨t,ht⟩ = x ⟨t,ht⟩ :=
      congrArg (fun y : C(Icc a b,E) => y ⟨t,ht⟩) hv
    rw [ho, he] at hv'
    exact smul_right_injective E (Real.exp_ne_zero _) hv'.symm
  · intro hv
    apply ContinuousMap.ext
    intro t
    rw [ho, he t.val t.property, ← hv t.val t.property]

theorem exists_unique (h : a ≤ b) (hK : ContinuousOn K (triangle a b))
    (hg : ContinuousOn g (Icc a b)) :
    ∃ f : ℝ → E, ContinuousOn f (Icc a b) ∧ equation a b K g f ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc a b) → equation a b K g y → EqOn y f (Icc a b) := by
  obtain ⟨M,hM⟩ := (triangle_compact a b).exists_bound_of_continuousOn hK
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM (a,a) ⟨le_rfl,le_rfl,h⟩)
  let L := M + 1
  have hL : 0 < L := by unfold L; positivity
  let κ : NNReal := ⟨M/L, div_nonneg h0 hL.le⟩
  have hc : ContractingWith κ (operator h hK hg L) := by
    refine ⟨NNReal.coe_lt_coe.mp ?_, LipschitzWith.of_dist_le_mul
      (operator_lipschitz h hK hg hL h0 hM)⟩
    exact (div_lt_one hL).mpr (lt_add_one M)
  let x := ContractingWith.fixedPoint _ hc
  let f := fun t : ℝ => Real.exp (-(L*t)) • x (projIcc a b h t)
  have hf : Continuous f := by
    exact Continuous.smul (by fun_prop) (x.continuous.comp continuous_projIcc)
  have he (t : ℝ) (ht : t ∈ Icc a b) : x ⟨t,ht⟩ = Real.exp (L*t) • f t := by
    unfold f
    rw [projIcc_of_mem h ht, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨f,hf.continuousOn,(fixed_iff h hK hg L x f he).mp hc.fixedPoint_isFixedPt,?_⟩
  intro y hy hy' t ht
  let z : C(Icc a b,E) := ⟨fun t => Real.exp (L*t.val) • y t.val,
    Continuous.smul (by fun_prop) (continuousOn_iff_continuous_restrict.mp hy)⟩
  have hz : z = x := hc.fixedPoint_unique
    ((fixed_iff h hK hg L z y (fun _ _ => rfl)).mpr hy')
  apply smul_right_injective E (Real.exp_ne_zero (L*t))
  exact (congrArg (fun w : C(Icc a b,E) => w ⟨t,ht⟩) hz).trans (he t ht)

end Volterra

omit [CompleteSpace E] in
/-- Rectangular Fubini applied to the zero extension of a continuous
function on the closed triangle. -/
theorem triangle_swap {u b : ℝ} (h : u ≤ b) {F : ℝ × ℝ → E}
    (hf : ContinuousOn F (triangle u b)) :
    (∫ x in u..b, ∫ y in x..b, F (x,y)) = ∫ y in u..b, ∫ x in u..y, F (x,y) := by
  let T := triangle u b
  have hi : Integrable (T.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff (triangle_compact _ _).measurableSet).mpr
      (hf.integrableOn_compact (triangle_compact u b))
  have hs := integral_integral_swap (f := fun x y => T.indicator F (x,y)) hi
  have hl (x : ℝ) : (∫ y, T.indicator F (x,y)) =
      (Icc u b).indicator (fun x => ∫ y in x..b, F (x,y)) x := by
    by_cases hx : x ∈ Icc u b
    · rw [indicator_of_mem hx, intervalIntegral.integral_of_le hx.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by simp [T,triangle,indicator,hx.1])
    · rw [indicator_of_notMem hx]
      have he (y : ℝ) : (x,y) ∉ T := fun hy => hx ⟨hy.1,hy.2.1.trans hy.2.2⟩
      simp only [indicator_of_notMem (he _), integral_zero]
  have hr (y : ℝ) : (∫ x, T.indicator F (x,y)) =
      (Icc u b).indicator (fun y => ∫ x in u..y, F (x,y)) y := by
    by_cases hy : y ∈ Icc u b
    · rw [indicator_of_mem hy, intervalIntegral.integral_of_le hy.1,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simp [T,triangle,indicator,hy.2])
    · rw [indicator_of_notMem hy]
      have he (x : ℝ) : (x,y) ∉ T := fun hx => hy ⟨hx.1.trans hx.2.1,hx.2.2⟩
      simp only [indicator_of_notMem (he _), integral_zero]
  simp only [hl,hr,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc] at hs
  simpa only [intervalIntegral.integral_of_le h] using hs

/-- Commutation with an ordinary primitive follows by computing the
third iterate in the two possible orders. -/
theorem transform_primitive {a b : ℝ} {f g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (he : ∀ t ∈ Icc a b, f t = ∫ v in t..b, g v) {u : ℝ} (hu : u ∈ Icc a b) :
    transform b f u = ∫ v in u..b, transform b g v := by
  have hs : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hi : EqOn (transform b (transform b g)) (fun t => Real.pi • f t) (Icc u b) := by
    intro t ht
    dsimp only
    rw [square ht.2 (hg.mono (Icc_subset_Icc (hs ht).1 le_rfl)), he t (hs ht)]
  have hh := transform_congr hu.2 hi
  rw [square hu.2 ((transform_continuous hg).mono hs)] at hh
  have hsmul : transform b (fun t => Real.pi • f t) u = Real.pi • transform b f u := by
    rw [transform, transform, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v _
    exact smul_comm _ _ _
  rw [hsmul] at hh
  exact smul_right_injective E Real.pi_ne_zero hh.symm

/-- Integration of the second-kind equation restores the first-kind
equation. This uses a continuous partial derivative only in the first
argument. No derivative of the unknown coefficient is used. -/
theorem first_kind {a b : ℝ} (h : a ≤ b) {K D : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (triangle a b)) (hD : ContinuousOn D (triangle a b))
    (hne : ∀ x ∈ Icc a b, K (x,x) ≠ 0)
    (hd : ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y, HasDerivAt (fun t => K (t,y)) (D (x,y)) x)
    {G : ℝ → E} (hG : ContinuousOn G (Icc a b)) :
    ∃ c : ℝ → E, ContinuousOn c (Icc a b) ∧ ∀ u ∈ Icc a b,
      (∫ y in u..b, K (u,y) • c y) = ∫ y in u..b, G y := by
  let d : ℝ → ℝ := fun t => K (t,t)
  have hc : ContinuousOn d (Icc a b) := hK.comp (f := fun t => (t,t))
    (by fun_prop) (fun _ hx => ⟨hx.1,le_rfl,hx.2⟩)
  have hinv := hc.inv₀ hne
  let M : ℝ × ℝ → ℝ := fun p => (d p.1)⁻¹ * D p
  have hM : ContinuousOn M (triangle a b) :=
    (hinv.comp continuous_fst.continuousOn (fun _ hp => ⟨hp.1,hp.2.1.trans hp.2.2⟩)).mul hD
  obtain ⟨c,hc',he,_⟩ := Volterra.exists_unique h hM (hinv.smul hG)
  let F : ℝ × ℝ → E := fun p => D p • c p.2
  have hF : ContinuousOn F (triangle a b) :=
    hD.smul (hc'.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩))
  have hv (x : ℝ) (hx : x ∈ Icc a b) :
      G x = d x • c x - ∫ y in x..b, F (x,y) := by
    have hx' : c x = (d x)⁻¹ • (G x + ∫ y in x..b, F (x,y)) := by
      simpa only [M, F, mul_smul, smul_add, intervalIntegral.integral_smul] using he x hx
    exact eq_sub_iff_add_eq.mpr (by
      conv => rhs; rw [hx', smul_inv_smul₀ (hne x hx)])
  refine ⟨c,hc',?_⟩
  intro u hu
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hi := ((hc.smul hc').mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.2
  have hj := ((triangle_integral_continuous hF).mono hsub).intervalIntegrable_of_Icc
    (μ := volume) hu.2
  have hs : triangle u b ⊆ triangle a b := fun _ hz => ⟨hu.1.trans hz.1,hz.2⟩
  have hs' := triangle_swap hu.2 (hF.mono hs)
  have hpr : (∫ x in u..b, G x) =
      ∫ x in u..b, d x • c x - ∫ y in x..b, F (x,y) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.2]
    exact fun x hx => hv x (hsub hx)
  rw [hpr, intervalIntegral.integral_sub hi hj, hs']
  have hinner (y : ℝ) (hy : y ∈ Icc u b) :
      (∫ x in u..y, F (x,y)) = d y • c y - K (u,y) • c y := by
    have hm : MapsTo (fun x => (x,y)) (Icc u y) (triangle a b) :=
      fun _ hx => ⟨hu.1.trans hx.1,hx.2,hy.2⟩
    have hK' := hK.comp (Continuous.prodMk_left y).continuousOn hm
    have hD' := hD.comp (Continuous.prodMk_left y).continuousOn hm
    have hder (x : ℝ) (hx : x ∈ Ioo u y) :=
      hd y (hsub hy) x ⟨hu.1.trans_lt hx.1,hx.2⟩
    have he' : (∫ x in u..y, D (x,y)) = K (y,y) - K (u,y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hK' hder
        (hD'.intervalIntegrable_of_Icc hy.1)
    simp only [F, intervalIntegral.integral_smul_const, he', sub_smul, d]
  have hright : (∫ y in u..b, ∫ x in u..y, F (x,y)) =
      ∫ y in u..b, d y • c y - K (u,y) • c y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.2]
    exact fun y hy => hinner y hy
  have hk' := Volterra.slice_integrable hu
    (F := fun z => K z • c z.2)
    (hK.smul (hc'.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩)))
  rw [hright, intervalIntegral.integral_sub hi hk', sub_sub_cancel]

def slope (D : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, density t • (D (p.1+(p.2-p.1)*t,p.2) * (1-t))

theorem slope_continuous {a b : ℝ} {D : ℝ × ℝ → ℝ} (hD : ContinuousOn D (triangle a b)) :
    ContinuousOn (slope D) (triangle a b) := by
  apply continuous_weighted (F := fun z : (ℝ × ℝ) × ℝ =>
      D (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2) * (1-z.2))
    (triangle_compact a b) density_integrable
  apply ContinuousOn.mul _ (by fun_prop)
  apply hD.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1+(z.1.2-z.1.1)*z.2,z.1.2))
    (by fun_prop)
  intro z hz
  have h := affine_mem hz.1.2.1 hz.2
  exact ⟨hz.1.1.trans h.1,h.2,hz.1.2.2⟩

theorem kernel_derivative {a b : ℝ} {k D : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (triangle a b)) (hD : ContinuousOn D (triangle a b))
    (hd : ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y, HasDerivAt (fun t => k (t,y)) (D (x,y)) x)
    (y : ℝ) (hy : y ∈ Icc a b) (x : ℝ) (hx : x ∈ Ioo a y) :
    HasDerivAt (fun u => kernel k u y) (slope D (x,y)) x := by
  let F (u t : ℝ) := density t • k (u+(y-u)*t,y)
  let G (u t : ℝ) := density t • (D (u+(y-u)*t,y) * (1-t))
  have hmem (u : ℝ) (hu : u ∈ Ioo a y) :
      MapsTo (fun t => (u+(y-u)*t,y)) (uIcc (0:ℝ) 1) (triangle a b) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h := affine_mem hu.2.le ht
    exact ⟨hu.1.le.trans h.1,h.2,hy.2⟩
  have hFi (u : ℝ) (hu : u ∈ Ioo a y) :
      IntegrableOn (F u) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (density_integrable.smul_continuousOn (hk.comp (by fun_prop) (hmem u hu)))
  have hGi : IntegrableOn (G x) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (density_integrable.smul_continuousOn
        ((hD.comp (by fun_prop) (hmem x hx)).mul (by fun_prop)))
  obtain ⟨M,hM⟩ := (triangle_compact a b).exists_bound_of_continuousOn hD
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hx.1 hx.2)
  have hi : IntegrableOn density (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp density_integrable
  simp only [kernel,column,slope,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun t => ‖density t‖ * M) hε ?_ (hFi x hx) hGi.aestronglyMeasurable
    ?_ ((Integrable.norm hi).mul_const M) ?_).2
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (hFi u hu).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro u hu
    have ha : t ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
    unfold G
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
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
    exact ((hd y hy _ ha).comp u hg).const_mul (density t)

/-- Prescribe any continuously differentiable profile vanishing at the
upper endpoint, for a continuous triangular kernel with continuous first
partial derivative and nonzero diagonal. This gives a continuous solution.
The smoothness bootstrap is separate. -/
theorem solve {a b : ℝ} (h : a < b) {k D : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (triangle a b)) (hD : ContinuousOn D (triangle a b))
    (hne : ∀ x ∈ Icc a b, k (x,x) ≠ 0)
    (hd : ∀ y ∈ Icc a b, ∀ x ∈ Ioo a y, HasDerivAt (fun t => k (t,y)) (D (x,y)) x)
    {R R' : ℝ → E} (hR : ContinuousOn R (Icc a b)) (hR' : ContinuousOn R' (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt R (R' t) t) (hb : R b = 0) :
    ∃ c : ℝ → E, ContinuousOn c (Icc a b) ∧
      ∀ t ∈ Icc a b, transform b (fun v => k (t,v) • c v) t = R t := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : R x = ∫ y in x..b, -R' y := by
    have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hx.2 (hR.mono hs) (fun t ht => hder t ⟨hx.1.trans_lt ht.1,ht.2⟩)
      ((hR'.mono hs).intervalIntegrable_of_Icc hx.2), hb, zero_sub, neg_neg]
  obtain ⟨c,hc,he⟩ := first_kind h.le (kernel_continuous hk) (slope_continuous hD)
    (fun x hx => by
      change kernel k x x ≠ 0
      rw [kernel_diagonal]
      exact mul_ne_zero Real.pi_ne_zero (hne x hx))
    (kernel_derivative hk hD hd) (transform_continuous hR'.neg)
  let F : ℝ × ℝ → E := fun z => k z • c z.2
  have hF : ContinuousOn F (triangle a b) :=
    hk.smul (hc.comp continuous_snd.continuousOn (fun _ hz => ⟨hz.1.trans hz.2.1,hz.2.2⟩))
  refine ⟨c,hc,injective h (row_continuous hF) hR ?_⟩
  intro t ht
  have hsub : triangle t b ⊆ triangle a b := fun _ hz => ⟨ht.1.trans hz.1,hz.2⟩
  exact (weighted_transform ht.2 (hk.mono hsub) (hc.mono (Icc_subset_Icc ht.1 le_rfl))).trans
    ((he t ht).trans (transform_primitive hR'.neg hp ht).symm)

end Twisted.Abel
end

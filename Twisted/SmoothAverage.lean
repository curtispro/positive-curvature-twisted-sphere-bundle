import Twisted.Filling

/-!
# Smoothness of the two finite-time averages

The derivative in the ambient label variable has a bound on the product
of a closed ball and the integration interval. The same argument applies
after every differentiation, taking values in continuous linear maps.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open MeasureTheory

/-- Integrating a smooth family over a fixed finite interval preserves all
orders of differentiability. The endpoints need not be ordered. -/
theorem smooth_label_integral (a b : ℝ) (n : ℕ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × X → E} (hF : ∀ k : ℕ, ContDiff ℝ k F) :
    ContDiff ℝ n (fun x : X => ∫ t in a..b, F (t,x)) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (x : X) (t : ℝ) => F (t,x))
      ((hF 0).continuous.comp (continuous_snd.prodMk continuous_fst)) a b
  | succ n ih =>
    let D : ℝ × X → X →L[ℝ] E :=
      fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ X)
    have hD (k : ℕ) : ContDiff ℝ k D := by
      have hk := hF (k+1)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hk
      exact hk.2.2.clm_comp contDiff_const
    have hdiff (t : ℝ) (x : X) :
        HasFDerivAt (fun y => F (t,y)) (D (t,x)) x := by
      have hx := ((hF 1).differentiable (by simp) (t,x)).hasFDerivAt
      exact hx.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have h (x : X) :
        HasFDerivAt (fun y : X => ∫ t in a..b, F (t,y))
          (∫ t in a..b, D (t,x)) x := by
      obtain ⟨C,hC⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
        (isCompact_closedBall x 1)).exists_bound_of_continuousOn (hD 0).continuous.continuousOn
      have hc (y : X) : Continuous (fun t => F (t,y)) :=
        (hF 0).continuous.comp (Continuous.prodMk_left y)
      have hd : Continuous (fun t => D (t,x)) :=
        (hD 0).continuous.comp (Continuous.prodMk_left x)
      exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y t => F (t,y)) (F' := fun y t => D (t,y)) (bound := fun _ => C)
        (ε := 1) zero_lt_one
        (Filter.Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
        ((hc x).intervalIntegrable a b)
        (intervalIntegrable_iff.mp (hd.intervalIntegrable a b)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ht y hy =>
          hC (t,y) ⟨Set.uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hy⟩)
        (continuous_const.intervalIntegrable a b)
        (Filter.Eventually.of_forall fun t _ y _ => hdiff t y)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [funext fun x => (h x).fderiv]
      exact ih hD

/-- Joint smoothness on the ambient space of labels after the cutoff. -/
def SmoothTrimmed (d : Data) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
    ∀ t (q : Label), F (t,q.val) = d.trimmed t q

theorem SmoothTrimmed.continuous {d : Data} (h : SmoothTrimmed d) :
    Continuous (Function.uncurry d.trimmed) := by
  obtain ⟨F,hF,he⟩ := h
  have hx : Function.uncurry d.trimmed = fun p : ℝ × Label => F (p.1,p.2.val) :=
    funext fun p => (he p.1 p.2).symm
  rw [hx]
  exact (hF 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem SmoothTrimmed.moments {d : Data} (h : SmoothTrimmed d) :
    ∃ V : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (V i)) ∧
      ∀ i (q : Label), V i q.val = d.V i q := by
  obtain ⟨F,hF,he⟩ := h
  let G (i : Side) (p : ℝ × Atlas.X) := weight i p.1 * F p
  have hG (i : Side) (n : ℕ) : ContDiff ℝ n (G i) := by
    have hw : ContDiff ℝ n (fun p : ℝ × Atlas.X => weight i p.1) := by
      cases i with
      | minus => exact contDiff_const.sub (contDiff_fst.div_const Real.pi)
      | plus => exact contDiff_fst.div_const Real.pi
    exact hw.mul (hF n)
  refine ⟨fun i x => ∫ t in (0 : ℝ)..Real.pi, G i (t,x),
    fun i n => smooth_label_integral 0 Real.pi n (hG i), ?_⟩
  intro i q
  unfold Data.V moment
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (fun z => weight i t * z) (he t q)

/-- Integrate along the ambient smooth extension of the spin flow. Its
restriction to the sphere gives the finite-time mean for either weight. -/
theorem SmoothTrimmed.averages {d : Data} (h : SmoothTrimmed d) (T : ℝ) :
    RegularAverages d T := by
  obtain ⟨V,hV,he⟩ := h.moments
  obtain ⟨Φ,hΦ,hp⟩ := d.b.smoothFlow
  let H (i : Side) (p : ℝ × Atlas.X) := V i (Φ p)
  have hH (i : Side) (n : ℕ) : ContDiff ℝ n (H i) := (hV i n).comp (hΦ n)
  refine ⟨fun i x => (∫ t in (-T)..T, H i (t,x)) / (2 * T),
    fun i n => (smooth_label_integral (-T) T n (hH i)).div_const (2 * T), ?_⟩
  intro i q
  unfold Data.avg timeMean
  apply congrArg (fun z : ℝ => z / (2 * T))
  apply intervalIntegral.integral_congr
  intro t _
  change V i (Φ (t,q.val)) = d.V i (d.b.φ t q)
  rw [hp, he]

end Twisted
end

import StepMatching
import StepMatched

/-! Weighted derivatives under a shrinking radial cutoff.
We keep z=t/δ as an independent compact variable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Twisted.Rescale9
open Filter Topology Set
open scoped ContDiff

abbrev E := ℝ × ℝ × ℝ × Atlas.X
def point (δ : ℝ) (q : Label) (s t : ℝ) : E := (s,t,t/δ,q.val)
def atWidth (F : E → ℝ) (δ : ℝ) (q : Label) (s t : ℝ) := F (point δ q s t)
def e : E := (1,0,0,0)
def b (δ : ℝ) : E := (0,1,1/δ,0)
def r (p : E) : E := (0,p.2.1,p.2.2.1,0)

theorem radial (δ : ℝ) (q : Label) (s t : ℝ) :
    HasDerivAt (point δ q s) (b δ) t :=
  (hasDerivAt_const t s).prodMk ((hasDerivAt_id' t).prodMk
    (((hasDerivAt_id' t).div_const δ).prodMk (hasDerivAt_const t q.val)))

theorem angular (δ : ℝ) (q : Label) (s t : ℝ) :
    HasDerivAt (fun u => point δ q u t) e s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s (t,t/δ,q.val))

theorem radial_smul (δ : ℝ) (q : Label) (s t : ℝ) :
    t • b δ = r (point δ q s t) := by
  simp [b,r,point,Prod.smul_mk,div_eq_mul_inv]

theorem smooth_param (δ : ℝ) (q : Label) :
    ContDiff ℝ 2 (Function.uncurry (point δ q)) := by
  unfold Function.uncurry point
  fun_prop

variable {F : E → ℝ} {δ s t : ℝ} {q : Label}

def jet₁ (F : E → ℝ) (p a : E) := fderiv ℝ F p a
def jet₂ (F : E → ℝ) (p a b : E) := fderiv ℝ (fderiv ℝ F) p a b

theorem first_t (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (atWidth F δ q s) t = jet₁ F (point δ q s t) (b δ) :=
  ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (radial δ q s t)).deriv

theorem first_s (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (fun a => atWidth F δ q a t) s = jet₁ F (point δ q s t) e :=
  ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (angular δ q s t)).deriv

theorem second_dir (h : ContDiffAt ℝ 2 F (point δ q s t)) (a : E) :
    HasDerivAt (fun u => jet₁ F (point δ q s u) a)
      (jet₂ F (point δ q s t) (b δ) a) t := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hh : HasFDerivAt (fun z => fderiv ℝ F z a)
      ((fderiv ℝ (fderiv ℝ F) (point δ q s t)).flip a) (point δ q s t) := by
    simpa using hd.clm_apply (hasFDerivAt_const a (point δ q s t))
  exact hh.comp_hasDerivAt t (radial δ q s t)

theorem second_t (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (deriv (atWidth F δ q s)) t = jet₂ F (point δ q s t) (b δ) (b δ) := by
  have he := (radial δ q s t).continuousAt.eventually (h.eventually (by norm_num))
  exact ((second_dir h (b δ)).congr_of_eventuallyEq (f₁ := deriv (atWidth F δ q s))
    (by filter_upwards [he] with x hx using first_t hx)).deriv

theorem second_ts (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (fun v => deriv (fun a => atWidth F δ q a v) s) t =
      jet₂ F (point δ q s t) (b δ) e := by
  have he := (radial δ q s t).continuousAt.eventually (h.eventually (by norm_num))
  exact ((second_dir h e).congr_of_eventuallyEq
    (f₁ := fun v => deriv (fun a => atWidth F δ q a v) s)
    (by filter_upwards [he] with x hx using first_s hx)).deriv

def size (F : E → ℝ) (p : E) :=
  |F p| + |jet₁ F p (r p)| + |jet₂ F p (r p) (r p)| +
    |jet₁ F p e| + |jet₂ F p (r p) e|

theorem size_continuous {p : E} (h : ContDiffAt ℝ 2 F p) : ContinuousAt (size F) p := by
  have h₁ := h.fderiv_right (m := 1) (by norm_num)
  have h₂ := h₁.fderiv_right (m := 0) (by norm_num)
  have hc : ContinuousAt r p := by unfold r; fun_prop
  have h0 := h.continuousAt
  have hd := h₁.continuousAt
  have he := h₂.continuousAt
  unfold size jet₁ jet₂
  fun_prop

open PolarCalculation

theorem remainder {D : ℝ} (h : ContDiffAt ℝ 2 F (point δ q s t))
    (hD : size F (point δ q s t) ≤ D) :
    RemainderJet D s t (atWidth F δ q) := by
  have hsm : ContDiffAt ℝ 2 (Function.uncurry (atWidth F δ q)) (s,t) :=
    h.comp (s,t) (smooth_param δ q).contDiffAt
  have ht : t*dTime (atWidth F δ q) s t = jet₁ F (point δ q s t) (r (point δ q s t)) := by
    rw [dTime,first_t h,← radial_smul]
    simp [jet₁]
  have htt : t^2*dTime (dTime (atWidth F δ q)) s t =
      jet₂ F (point δ q s t) (r (point δ q s t)) (r (point δ q s t)) := by
    change t^2*deriv (deriv (atWidth F δ q s)) t = _
    rw [second_t h, ← radial_smul]
    simp [jet₂, sq,mul_assoc]
  have hm : t*dTime (dAngle (atWidth F δ q)) s t =
      jet₂ F (point δ q s t) (r (point δ q s t)) e := by
    unfold dTime dAngle
    rw [second_ts h, ← radial_smul]
    simp [jet₂]
  have whole (a b c d e D : ℝ) (hx : |a|+|b|+|c|+|d|+|e| ≤ D) :
      |a| ≤ D ∧ |b| ≤ D ∧ |c| ≤ D ∧ |d| ≤ D ∧ |e| ≤ D := by
    exact ⟨by linarith [abs_nonneg b,abs_nonneg c,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg c,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d]⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := whole _ _ _ _ _ _ hD
  refine ⟨hsm,?_,?_,?_,?_,?_⟩
  · exact h1
  · rw [ht]; exact h2
  · rw [htt]; exact h3
  · rw [dAngle,first_s h]; exact h4
  · rw [hm]; exact h5

/-- A single compact box covers both orientations of the spin parameter. -/
def angles := Icc (-(2*Real.pi)) (2*Real.pi)
def box (ε : ℝ) : Set E :=
  angles ×ˢ (Icc (0:ℝ) ε ×ˢ (Icc (0:ℝ) 3 ×ˢ Set.range (fun q : Label => q.val)))

theorem compact_box (ε : ℝ) : IsCompact (box ε) := by
  letI : CompactSpace Label := compact_labels
  exact isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_range continuous_subtype_val)))

def Good (F : E → ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ s z x, ContDiffAt ℝ 2 F (s,t,z,x)

theorem bound (hg : Good F) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∀ p ∈ box ε, ContDiffAt ℝ 2 F p ∧ size F p ≤ D := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hg
  have hf : ∀ p ∈ box (ε/2), ContDiffAt ℝ 2 F p := by
    rintro ⟨s,t,z,x⟩ ⟨_,⟨ht,ht'⟩,_⟩
    apply hb (a:=t) _ s z x
    rw [Metric.mem_ball,Real.dist_eq, sub_zero,abs_of_nonneg ht]
    linarith
  have hc : ContinuousOn (size F) (box (ε/2)) :=
    fun p hp => (size_continuous (hf p hp)).continuousWithinAt
  obtain ⟨D,hD⟩ := (compact_box (ε/2)).exists_bound_of_continuousOn hc
  refine ⟨max D 1,ε/2,lt_of_lt_of_le zero_lt_one (le_max_right _ _),half_pos he,?_⟩
  intro p hp
  exact ⟨hf p hp,(le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hD p hp).trans (le_max_left _ _))⟩

def orbit (a : Label → ℝ) (k : ℝ) (q : Label) (s : ℝ) := a (Hopf.spin (k*s) q)

theorem circle {a : Label → ℝ} (ha : Kernel9.SmoothLabel a) (k : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ D, ∀ q s, s ∈ angles → CircleJet d s (orbit a k q) := by
  obtain ⟨f,hf,he⟩ := ha
  let F : E → ℝ := fun p => f (Hopf.rotate (k*p.1) p.2.2.2)
  have hg : ContDiff ℝ 2 F :=
    (hf 2).comp ((Hopf.rotate_smooth 2).comp
      (f:=fun p : E => (k*p.1,p.2.2.2)) (by fun_prop))
  obtain ⟨D,ε,hd,hε,hb⟩ := bound (F:=F) (Eventually.of_forall (fun _ _ _ _ => hg.contDiffAt))
  refine ⟨D,hd,?_⟩
  intro d hD q σ hσ
  let p : E := (σ,0,0,q.val)
  have hp : p ∈ box ε := ⟨hσ,⟨le_rfl,hε.le⟩,⟨le_rfl,by norm_num⟩,q,rfl⟩
  have h := (hb p hp).2.trans hD

  have hu : HasDerivAt (orbit a k q) (jet₁ F p e) σ := by
    have hh : orbit a k q = fun v => F (v,0,0,q.val) := funext fun v =>
      (he (Hopf.spin (k*v) q)).symm
    rw [hh]
    exact (hg.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ ((0:ℝ),(0:ℝ),q.val)))
  refine ⟨hu.differentiableAt,?_,?_⟩
  · rw [orbit,← he]
    change |F p| ≤ d
    unfold size at h
    linarith only [h, abs_nonneg (jet₁ F p (r p)), abs_nonneg (jet₂ F p (r p) (r p)),
      abs_nonneg (jet₁ F p e),abs_nonneg (jet₂ F p (r p) e)]
  · rw [hu.deriv]
    unfold size at h
    linarith only [h, abs_nonneg (jet₁ F p (r p)), abs_nonneg (jet₂ F p (r p) (r p)),
      abs_nonneg (F p),abs_nonneg (jet₂ F p (r p) e)]

abbrev Family := ℝ → Label → ℝ → ℝ → ℝ

/-- The two jets with cubic remainders smooth in t and the independent ratio t/δ. -/
def Fits (U V : Family) : Prop :=
  ∃ (a b : Label → ℝ) (k : ℝ) (F G : E → ℝ),
    Kernel9.SmoothLabel a ∧ Kernel9.SmoothLabel b ∧ Good F ∧ Good G ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ q s,
      U δ q s t = leftW₁ (orbit a k q) (atWidth F δ q) s t ∧
      V δ q s t = leftW₂ (orbit b k q) (atWidth G δ q) s t

end Twisted.Rescale9
end

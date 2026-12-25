import Twisted.CoreDepth

/-!
# Angular relabeling in the two disk bundles

At each regular time the gluing may be any equivalence of the sphere of
labels. Recover the original label by applying its inverse at the recovered
time. The core calculation is independent of angular derivatives.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff

/-- The representatives may be in any chart of the atlas. -/
structure AngularCharts (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop where
  represents : ∀ t q, regular t →
    SamePoint (b.chart t q) (b.point t q)
      (chart (A t q)) (point (Real.tan (t / 2)) (A t q))

namespace AngularCharts
variable {b : Cylinder} {A : ℝ → Label ≃ Label}

theorem of_eq
    (hc : ∀ t q, regular t → b.chart t q = chart (A t q))
    (hp : ∀ t q, regular t → b.point t q = point (Real.tan (t / 2)) (A t q)) :
    AngularCharts b A := by
  constructor
  intro t q ht
  rw [hc t q ht, hp t q ht]
  exact .refl _ _

def inverseLabel (A : ℝ → Label ≃ Label) (c : Chart) (p : X) (hw : w p ≠ 0) : Label :=
  (A (time c p)).symm (label c p hw)

theorem recover (h : AngularCharts b A) {c : Chart} {p : X} {t : ℝ} {q : Label}
    (ht : regular t) (hw : w p ≠ 0) (hp : SamePoint (b.chart t q) (b.point t q) c p) :
    time c p = t ∧ inverseLabel A c p hw = q := by
  obtain ⟨ht',hq⟩ := Hopf.recover ht hw ((h.represents t q ht).symm.trans hp)
  refine ⟨ht', ?_⟩
  rw [inverseLabel, ht', hq, Equiv.symm_apply_apply]

theorem nonzero (h : AngularCharts b A) {c : Chart} {p : X} {t : ℝ} {q : Label}
    (ht : regular t) (hp : SamePoint (b.chart t q) (b.point t q) c p) : w p ≠ 0 :=
  nonzero_of_samePoint ht ((h.represents t q ht).symm.trans hp)

theorem injective (h : AngularCharts b A) : b.RegularInjective := by
  intro s t u v hs ht hp
  have hw := h.nonzero hs hp
  obtain ⟨hs',hu⟩ := h.recover hs hw hp
  obtain ⟨ht',hv⟩ := h.recover ht hw (SamePoint.refl _ _)
  exact ⟨hs'.symm.trans ht', hu.symm.trans hv⟩

theorem cover (h : AngularCharts b A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    OrbitCoordinates.liesOver b c p (time c p, inverseLabel A c p hw) := by
  have ht := time_regular c hw
  refine ⟨ht, (h.represents _ _ ht).trans ?_⟩
  simp only [inverseLabel, Equiv.apply_symm_apply]
  exact Hopf.cover c hw

theorem read_known (h : AngularCharts b A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    (OrbitCoordinates.of_injective h.injective).read c p =
      some (OrbitCoordinates.inChart b c (time c p, inverseLabel A c p hw)) :=
  OrbitCoordinates.readAt_known h.injective (h.cover c hw)

theorem radialCharts (h : AngularCharts b A) :
    RadialCharts (OrbitCoordinates.of_injective h.injective) := by
  constructor
  · intro c p
    constructor
    · intro he
      by_contra hw
      rw [h.read_known c hw] at he
      contradiction
    · intro hw
      have he : ¬∃ a, OrbitCoordinates.liesOver b c p a := by
        rintro ⟨a,ht,hp⟩
        exact h.nonzero ht hp hw
      change OrbitCoordinates.readAt b c p = none
      rw [OrbitCoordinates.readAt, dif_neg he]
  · intro c p hw
    rw [OrbitCoordinates.radialTime, h.read_known c hw]
    rfl

theorem coreCharts (h : AngularCharts b A) :
    (OrbitCoordinates.of_injective h.injective).CoreCharts :=
  h.radialCharts.core


/-- Evaluate a vector field on the label sphere, extending it by zero for
the sole purpose of taking derivatives within that sphere. -/
def onSphere (f : ℝ → Label → X) (x : ℝ × X) : X :=
  if h : LabelExtension.square x.2 = 1 then f x.1 ⟨x.2, h⟩ else 0

theorem onSphere_eq (f : ℝ → Label → X) (t : ℝ) (q : Label) :
    onSphere f (t,q.val) = f t q := by
  unfold onSphere
  rw [dif_pos (show LabelExtension.square (t,q.val).2 = 1 from q.property)]

def inverseValue (A : ℝ → Label ≃ Label) : ℝ × X → X :=
  onSphere fun t q => ((A t).symm q).val

def SmoothInverse (A : ℝ → Label ≃ Label) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (inverseValue A) LabelExtension.regularLabels

/-- The field components in a fixed chart are defined over all regular
times and labels that fall in this chart. The chosen cylinder chart may
switch inside this domain. -/
def frameDomain (b : Cylinder) (c : Chart) : Set (ℝ × X) :=
  {x | ∃ q : Label, x.2 = q.val ∧ regular x.1 ∧
    overlap (b.chart x.1 q) c (b.point x.1 q)}

def field (b : Cylinder) (c : Chart) (F : OrbitPoint → X) : ℝ × X → X :=
  onSphere fun t q => F (OrbitCoordinates.inChart b c (t,q))

def SmoothFrame (b : Cylinder) : Prop :=
  ∀ (c : Chart) (n : ℕ), ContDiffOn ℝ n (field b c OrbitPoint.T) (frameDomain b c) ∧
    ContDiffOn ℝ n (field b c OrbitPoint.X) (frameDomain b c)

private theorem compose_on {n : ℕ} {f : X → ℝ × X} {g : ℝ × X → X}
    {p : X} {s : Set (ℝ × X)} (hg : ContDiffOn ℝ n g s)
    (hf : ContDiffAt ℝ n f p) (hs : ∀ᶠ y in 𝓝 p, f y ∈ s) :
    ContDiffAt ℝ n (g ∘ f) p :=
  ((hg _ hs.self_of_nhds).comp p hf.contDiffWithinAt
    (Set.mapsTo_preimage f s)).contDiffAt hs

theorem inverseValue_eq (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    inverseValue A (ambientCoords c p) = (inverseLabel A c p hw).val :=
  onSphere_eq (fun t q => ((A t).symm q).val) (time c p) (label c p hw)

theorem inverseValue_smooth (ha : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0)
    (n : ℕ) : ContDiffAt ℝ n (inverseValue A ∘ ambientCoords c) p := by
  apply compose_on (ha n) (contDiffAt_infty.mp (coord_smooth c hw) n)
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  exact ⟨time_regular c hy, labelValue_unit c hy⟩

/-- The inverse angular change acts only on the recovered label. The
actual tangent vectors are transported by the full chart derivative. -/
theorem regularCharts (h : AngularCharts b A) (ha : SmoothInverse A) (hf : SmoothFrame b) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts := by
  intro c p hp
  have hw : w p ≠ 0 := mt h.radialCharts.none.mpr hp
  let q : X → Label := fun y =>
    if hy : w y ≠ 0 then inverseLabel A c y hy else inverseLabel A c p hw
  have h₀ := w_smooth.continuous.continuousAt.eventually_ne hw
  have hq : ∀ᶠ y in 𝓝 p, OrbitCoordinates.liesOver b c y (time c y, q y) := by
    filter_upwards [h₀] with y hy
    simp only [q,dif_pos hy]
    exact h.cover c hy
  let f : X → ℝ × X := fun y => (time c y, (q y).val)
  have hs : ∀ᶠ y in 𝓝 p, f y ∈ frameDomain b c := by
    filter_upwards [hq] with y hy
    exact ⟨q y,rfl, hy.1, (samePoint_iff_change.mp hy.2).1⟩
  refine ⟨fun y => OrbitCoordinates.inChart b c (time c y, q y), ?_, ?_⟩
  · exact hq.mono fun _ hy => OrbitCoordinates.readAt_known h.injective hy
  · intro n
    have ht := contDiffAt_infty.mp (time_smooth c hw) n
    have hv : ContDiffAt ℝ n (fun y => (q y).val) p := by
      apply (inverseValue_smooth ha c hw n).congr_of_eventuallyEq
      filter_upwards [h₀] with y hy
      simp only [q, dif_pos hy, Function.comp_apply, inverseValue_eq A c hy]
    have hfield (F : OrbitPoint → X) (hF : ContDiffOn ℝ n (field b c F) (frameDomain b c)) :
        ContDiffAt ℝ n (fun y => F (OrbitCoordinates.inChart b c (time c y, q y))) p := by
      have hd := compose_on hF (f := f) (ht.prodMk hv) hs
      simpa only [Function.comp_def, f, field, onSphere_eq] using hd
    exact ⟨ht, hv, hfield _ (hf c n).1, hfield _ (hf c n).2⟩


/-! ## Recovering frame smoothness directly from the geometric velocities -/

def forwardValue (A : ℝ → Label ≃ Label) : ℝ × X → X :=
  onSphere fun t q => (A t q).val

def SmoothForward (A : ℝ → Label ≃ Label) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (forwardValue A) LabelExtension.regularLabels

/-- Radial projection in the label variables allows ordinary ambient
differentiation of the map in a fixed chart. -/
def forwardExt (A : ℝ → Label ≃ Label) := forwardValue A ∘ LabelExtension.project

theorem forwardExt_eq (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :
    forwardExt A (t,q.val) = (A t q).val := by
  rw [forwardExt, Function.comp_apply, LabelExtension.project_eq, forwardValue, onSphere_eq]

theorem forwardExt_smooth (ha : SmoothForward A) {t : ℝ} (ht : regular t) (q : Label) :
    ContDiffAt ℝ ∞ (forwardExt A) (t,q.val) := by
  apply contDiffAt_infty.mpr
  intro n
  have hp : 0 < LabelExtension.square (t,q.val).2 := by
    rw [show LabelExtension.square (t,q.val).2 = 1 from q.property]
    exact one_pos
  exact ((ha n _ (LabelExtension.project_mem ht hp)).comp (t,q.val)
    (LabelExtension.project_smooth n (t,q.val) hp).contDiffWithinAt
    (Set.mapsTo_preimage _ _)).contDiffAt (LabelExtension.project_nhds ht hp)

def fixedMap (A : ℝ → Label ≃ Label) (c : Chart) (x : ℝ × X) : X :=
  parameter c (x.1, forwardExt A x)

theorem fixedMap_eq (A : ℝ → Label ≃ Label) (c : Chart) (t : ℝ) (q : Label) :
    fixedMap A c (t,q.val) = parameter c (t,(A t q).val) := by
  rw [fixedMap, forwardExt_eq]

theorem fixedMap_rep (h : AngularCharts b A) {c : Chart} {t : ℝ} {q : Label}
    (ht : regular t) (ho : overlap (b.chart t q) c (b.point t q)) :
    fixedMap A c (t,q.val) = chartChange (b.chart t q) c (b.point t q) ∧
    primary c.1 (A t q).val ≠ 0 := by
  let p := chartChange (b.chart t q) c (b.point t q)
  have hw : w p ≠ 0 := h.nonzero ht ho.samePoint
  obtain ⟨hr,hq⟩ := Hopf.recover ht hw ((h.represents t q ht).symm.trans ho.samePoint)
  have he : ambientCoords c p = (t,(A t q).val) := Prod.ext hr (congrArg Subtype.val hq)
  rw [fixedMap_eq, ← he, ← hq]
  exact ⟨parameter_ambientCoords c hw, primary_ne c hw⟩

theorem fixedMap_smooth (h : AngularCharts b A) (ha : SmoothForward A)
    {c : Chart} {x : ℝ × X} (hx : x ∈ frameDomain b c) : ContDiffAt ℝ ∞ (fixedMap A c) x := by
  rcases x with ⟨t,y⟩
  obtain ⟨q,hq,ht,ho⟩ := hx
  change y = q.val at hq
  subst y
  have hn : primary c.1 (forwardExt A (t,q.val)) ≠ 0 := by
    rw [forwardExt_eq]
    exact (h.fixedMap_rep ht ho).2
  exact (parameter_smooth c (x := (t,forwardExt A (t,q.val))) ht hn).comp (t,q.val)
    (contDiffAt_fst.prodMk (forwardExt_smooth ha ht q))

/-- Velocities in a fixed chart are the derivatives of the paths obtained
by changing time and by applying the given flow to the original label. -/
def Velocities (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop :=
  ∀ (c : Chart) (t : ℝ) (q : Label), regular t → overlap (b.chart t q) c (b.point t q) →
    HasDerivAt (fun u => parameter c (u,(A u q).val))
      (OrbitCoordinates.inChart b c (t,q)).T t ∧
    HasDerivAt (fun u => parameter c (t,(A t (b.φ u q)).val))
      (OrbitCoordinates.inChart b c (t,q)).X 0

private theorem field_smooth_of_eq (h : AngularCharts b A) (ha : SmoothForward A)
    {c : Chart} {F : OrbitPoint → X} {v : ℝ × X → ℝ × X} (hv : ContDiff ℝ ∞ v)
    (he : ∀ t q, regular t → overlap (b.chart t q) c (b.point t q) →
      F (OrbitCoordinates.inChart b c (t,q)) = fderiv ℝ (fixedMap A c) (t,q.val) (v (t,q.val)))
    (n : ℕ) : ContDiffOn ℝ n (field b c F) (frameDomain b c) := by
  intro x hx
  have hd : ContDiffAt ℝ n (fderiv ℝ (fixedMap A c)) x :=
    (h.fixedMap_smooth ha hx).fderiv_right
      (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) + 1 ≤ ⊤))
  apply (hd.clm_apply (contDiff_infty.mp hv n).contDiffAt).contDiffWithinAt.congr_of_mem _ hx
  rintro ⟨t,y⟩ ⟨q,hq,ht,ho⟩
  change y = q.val at hq
  subst y
  rw [field, onSphere_eq]
  exact he t q ht ho


theorem smoothFrame (h : AngularCharts b A) (ha : SmoothForward A) (hv : Velocities b A) :
    SmoothFrame b := by
  obtain ⟨Φ,hΦ,hflow⟩ := b.smoothFlow
  have hs := contDiff_infty.mpr hΦ
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hs.fderiv_right (by simp)
  let v : ℝ × X → ℝ × X := fun x => (0, fderiv ℝ Φ (0,x.2) (1,0))
  have hv' : ContDiff ℝ ∞ v := contDiff_const.prodMk
    ((hd.comp (contDiff_const.prodMk contDiff_snd)).clm_apply contDiff_const)
  intro c n
  constructor
  · refine h.field_smooth_of_eq ha (v := fun _ => (1,0)) contDiff_const ?_ n
    intro t q ht ho
    have hx : (t,q.val) ∈ frameDomain b c := ⟨q,rfl,ht,ho⟩
    have hm := (h.fixedMap_smooth ha hx).differentiableAt (by simp)
    have hr := hm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
    have he : (fun u => parameter c (u,(A u q).val)) =ᶠ[𝓝 t]
        fixedMap A c ∘ (fun u => (u,q.val)) :=
      Eventually.of_forall fun u => (fixedMap_eq A c u q).symm
    exact (hv c t q ht ho).1.unique (hr.congr_of_eventuallyEq he)
  · refine h.field_smooth_of_eq ha hv' ?_ n
    intro t q ht ho
    have hx : (t,q.val) ∈ frameDomain b c := ⟨q,rfl,ht,ho⟩
    have hm : DifferentiableAt ℝ (fixedMap A c) (t,(b.φ 0 q).val) := by
      rw [b.start]
      exact (h.fixedMap_smooth ha hx).differentiableAt (by simp)
    have hdΦ := ((hs.differentiable (by simp)) (0,q.val)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q.val))
    have hp : HasDerivAt (fun s => (b.φ s q).val) (fderiv ℝ Φ (0,q.val) (1,0)) 0 :=
      hdΦ.congr_of_eventuallyEq (Eventually.of_forall fun u => (hflow u q).symm)
    have hr := hm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk hp)
    have he : (fun u => parameter c (t,(A t (b.φ u q)).val)) =ᶠ[𝓝 0]
        fixedMap A c ∘ (fun u => (t,(b.φ u q).val)) :=
      Eventually.of_forall fun u => (fixedMap_eq A c t (b.φ u q)).symm
    simpa only [v, b.start] using (hv c t q ht ho).2.unique (hr.congr_of_eventuallyEq he)

theorem regular_of_velocities (h : AngularCharts b A) (ha : SmoothForward A)
    (hi : SmoothInverse A) (hv : Velocities b A) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts :=
  h.regularCharts hi (h.smoothFrame ha hv)


/-- For geometric velocities it suffices to check the derivatives in the
chosen chart, held fixed as the path varies. This avoids differentiating
the discontinuous choice of chart. -/
def ChosenVelocities (b : Cylinder) (A : ℝ → Label ≃ Label) : Prop :=
  ∀ t q, regular t →
    HasDerivAt (fun u => parameter (b.chart t q) (u,(A u q).val)) (b.T t q) t ∧
    HasDerivAt (fun u => parameter (b.chart t q) (t,(A t (b.φ u q)).val)) (b.X t q) 0

theorem parameter_rep {c : Chart} {t : ℝ} {q : Label}
    (ht : regular t) (hn : primary c.1 q.val ≠ 0) :
    SamePoint (chart q) (point (Real.tan (t / 2)) q) c (parameter c (t,q.val)) := by
  rcases c with ⟨u,v⟩
  have h : SamePoint (chart q) (point (Real.tan (t / 2)) q)
      (u,false) (parameter (u,false) (t,q.val)) := by
    cases u
    · exact first hn _
    · exact second hn _
  cases v
  · exact h
  · have hf := h.trans (.fiber u false _ (nonzero_of_samePoint ht h))
    simpa only [parameter, changeFiber, pack_z, pack_w, Bool.false_eq_true, if_true, if_false]
      using hf

private theorem parameter_change_along (ha : SmoothForward A)
    {c d : Chart} {τ : ℝ → ℝ} {σ : ℝ → Label} {s : ℝ}
    (hs : ContinuousAt (fun u => (τ u, (σ u).val)) s) (ht : regular (τ s))
    (hc : primary c.1 (A (τ s) (σ s)).val ≠ 0)
    (hd : primary d.1 (A (τ s) (σ s)).val ≠ 0) :
    (fun u => parameter d (τ u,(A (τ u) (σ u)).val)) =ᶠ[𝓝 s]
      chartChange c d ∘ (fun u => parameter c (τ u,(A (τ u) (σ u)).val)) := by
  have hv : ContinuousAt (fun u => (A (τ u) (σ u)).val) s := by
    simpa only [Function.comp_def, forwardExt_eq] using
      ((forwardExt_smooth ha ht (σ s)).continuousAt.comp (f := fun u => (τ u, (σ u).val)) hs)
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp hv).eventually_ne hc
  have h₂ := ((primary_smooth d.1).continuous.continuousAt.comp hv).eventually_ne hd
  filter_upwards [hs.fst.eventually (Ioo_mem_nhds ht.1 ht.2), h₁, h₂] with u hu hcu hdu
  have h₃ := parameter_rep (t := τ u) (q := A (τ u) (σ u)) (c := c) hu hcu
  have h₄ := parameter_rep (t := τ u) (q := A (τ u) (σ u)) (c := d) hu hdu
  exact (samePoint_iff_change.mp (h₃.symm.trans h₄)).2.symm

theorem velocities (h : AngularCharts b A) (ha : SmoothForward A)
    (hv : ChosenVelocities b A) : Velocities b A := by
  intro c t q ht ho
  obtain ⟨hr,hs⟩ := hv t q ht
  obtain ⟨he,hn⟩ := h.fixedMap_rep ht (overlap_refl (b.chart t q) (b.point t q))
  rw [fixedMap_eq, chartChange_refl, id_eq] at he
  have hn' := (h.fixedMap_rep ht ho).2
  have hd := (chartChange_differentiable ho).hasFDerivAt
  rw [← he] at hd
  constructor
  · have hc : ContinuousAt (fun u : ℝ => (u,q.val)) t := continuousAt_id.prodMk continuousAt_const
    have hx := parameter_change_along ha (τ := id) (σ := fun _ => q)
      (c := b.chart t q) (d := c) hc ht hn hn'
    simpa only [he, OrbitCoordinates.inChart, OrbitPoint.move] using
      (hd.comp_hasDerivAt t hr).congr_of_eventuallyEq hx
  · have hc : ContinuousAt (fun u : ℝ => (t,(b.φ u q).val)) 0 :=
      continuousAt_const.prodMk
        (continuous_subtype_val.comp (b.continuousFlow.comp
          (continuous_id.prodMk continuous_const))).continuousAt
    have hx := parameter_change_along ha (τ := fun _ => t) (σ := fun u => b.φ u q)
      (c := b.chart t q) (d := c) hc ht (by simp only [b.start]; exact hn) (by simp only [b.start]; exact hn')
    have hd' : HasFDerivAt (chartChange (b.chart t q) c)
        (fderiv ℝ (chartChange (b.chart t q) c) (b.point t q))
        (parameter (b.chart t q) (t,(A t (b.φ 0 q)).val)) := by
      rw [b.start, he]
      exact (chartChange_differentiable ho).hasFDerivAt
    exact (hd'.comp_hasDerivAt 0 hs).congr_of_eventuallyEq hx

theorem regular_of_chosen (h : AngularCharts b A) (ha : SmoothForward A)
    (hi : SmoothInverse A) (hv : ChosenVelocities b A) :
    (OrbitCoordinates.of_injective h.injective).RegularCharts :=
  h.regular_of_velocities ha hi (h.velocities ha hv)


/-! ## The recovered time and label as smooth ambient functions -/

def inverseMap (A : ℝ → Label ≃ Label) (c : Chart) (p : X) : ℝ × X :=
  (time c p, inverseValue A (ambientCoords c p))

theorem inverseMap_eq (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    inverseMap A c p = (time c p, (inverseLabel A c p hw).val) :=
  Prod.ext rfl (inverseValue_eq A c hw)

theorem inverseMap_recover (h : AngularCharts b A) {t : ℝ} {q : Label} {c : Chart} {p : X}
    (ht : regular t) (hp : SamePoint (b.chart t q) (b.point t q) c p) :
    inverseMap A c p = (t,q.val) := by
  have hw := h.nonzero ht hp
  obtain ⟨he,hq⟩ := h.recover ht hw hp
  rw [inverseMap_eq A c hw,hq,he]

theorem inverseMap_smooth (hi : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (inverseMap A c) p :=
  (time_smooth c hw).prodMk (contDiffAt_infty.mpr (inverseValue_smooth hi c hw))

theorem inverseMap_change {c d : Chart} {p q : X} (hp : SamePoint c p d q)
    (A : ℝ → Label ≃ Label) : inverseMap A c p = inverseMap A d q := by
  simp only [inverseMap, ambientCoords, time_eq hp, labelValue_eq hp]

theorem inverseMap_fderiv_change (hi : SmoothInverse A)
    {c d : Chart} {p : X} (hw : w p ≠ 0) (ho : overlap c d p) (v : X) :
    fderiv ℝ (inverseMap A d) (chartChange c d p) (fderiv ℝ (chartChange c d) p v) =
      fderiv ℝ (inverseMap A c) p v := by
  have he : inverseMap A d ∘ chartChange c d =ᶠ[𝓝 p] inverseMap A c := by
    filter_upwards [(overlap_isOpen c d).eventually_mem ho] with y hy
    exact (inverseMap_change (overlap.samePoint hy) A).symm
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hf := inverseMap_smooth hi d ((regular_iff ho.samePoint).mp hw)
  rw [fderiv_comp p (hf.differentiableAt (by simp)) (chartChange_differentiable ho)] at hd
  exact congrArg (fun L : X →L[ℝ] ℝ × X => L v) hd

theorem fixedMap_inverse (A : ℝ → Label ≃ Label) (c : Chart) {p : X} (hw : w p ≠ 0) :
    fixedMap A c (inverseMap A c p) = p := by
  rw [inverseMap_eq A c hw, fixedMap_eq, inverseLabel, Equiv.apply_symm_apply]
  exact parameter_ambientCoords c hw

theorem inverseMap_fderiv_injective (h : AngularCharts b A)
    (ha : SmoothForward A) (hi : SmoothInverse A) (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.Injective (fderiv ℝ (inverseMap A c) p) := by
  have hx : inverseMap A c p ∈ frameDomain b c := by
    rw [inverseMap_eq A c hw]
    exact ⟨inverseLabel A c p hw,rfl,time_regular c hw,
      (samePoint_iff_change.mp (h.cover c hw).2).1⟩
  have he : fixedMap A c ∘ inverseMap A c =ᶠ[𝓝 p] id :=
    (w_smooth.continuous.continuousAt.eventually_ne hw).mono
      fun _ hy => fixedMap_inverse A c hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((h.fixedMap_smooth ha hx).differentiableAt (by simp))
    ((inverseMap_smooth hi c hw).differentiableAt (by simp)), fderiv_id] at hd
  have hl : Function.LeftInverse (fderiv ℝ (fixedMap A c) (inverseMap A c p))
      (fderiv ℝ (inverseMap A c) p) :=
    fun v => congrArg (fun L : X →L[ℝ] X => L v) hd
  exact hl.injective

/-- The two coordinate equations alone give regular injectivity, exact
radial recovery and smooth squared depth at the cores. -/
theorem of_chart_point
    (hc : ∀ t q, regular t → b.chart t q = chart (A t q))
    (hp : ∀ t q, regular t → b.point t q = point (Real.tan (t / 2)) (A t q)) :
    ∃ hi : b.RegularInjective, RadialCharts (OrbitCoordinates.of_injective hi) ∧
      (OrbitCoordinates.of_injective hi).CoreCharts := by
  have h := of_eq hc hp
  exact ⟨h.injective,h.radialCharts,h.coreCharts⟩

end AngularCharts
end Twisted.Hopf
end

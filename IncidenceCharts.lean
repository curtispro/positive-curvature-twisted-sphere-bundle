import Twisted.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! The point blow-up of the complex projective plane in homogeneous coordinates.
The base coordinates [A:B] record a line through [0:0:1]. The incidence
equation for a point [X:Y:Z] on that line is XB = YA. -/
noncomputable section
namespace Twisted.Incidence
open Atlas Projectivization

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)

def incident (r : CP 2 × CP 1) : Prop :=
  r.1.rep 0 * r.2.rep 1 = r.1.rep 1 * r.2.rep 0

abbrev BlowUp := {r : CP 2 × CP 1 // incident r}

/-- The equation is independent of the two choices of homogeneous coordinates. -/
theorem incident_mk (f : Fin 3 → ℂ) (g : Fin 2 → ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    incident (mk ℂ f hf,mk ℂ g hg) ↔ f 0 * g 1 = f 1 * g 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ f hf
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep ℂ g hg
  dsimp only [incident]
  rw [← ha,← hb]
  change (a.val * f 0) * (b.val * g 1) = (a.val * f 1) * (b.val * g 0) ↔ _
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (f 1),
    mul_right_inj' (mul_ne_zero a.ne_zero b.ne_zero)]

def line (a : Bool) (u : ℂ) : Fin 2 → ℂ :=
  if a then ![u,1] else ![1,u]

def plane (a b : Bool) (u v : ℂ) : Fin 3 → ℂ :=
  if a then
    if b then ![u,1,v] else ![u*v,v,1]
  else
    if b then ![1,u,v] else ![v,u*v,1]

theorem line_ne (a : Bool) (u : ℂ) : line a u ≠ 0 := by
  intro h
  have he := congrFun h (if a then 1 else 0)
  cases a <;> simp [line] at he

theorem plane_ne (a b : Bool) (u v : ℂ) : plane a b u v ≠ 0 := by
  intro h
  have he := congrFun h (if b then if a then 1 else 0 else 2)
  cases a <;> cases b <;> simp [plane] at he

def affine (c : Chart) (p : X) : BlowUp :=
  ⟨(mk ℂ (plane c.1 c.2 (z p) (w p)) (plane_ne _ _ _ _),
    mk ℂ (line c.1 (z p)) (line_ne _ _)),by
      rw [incident_mk]
      rcases c with ⟨a,b⟩
      cases a <;> cases b <;> simp [line,plane,mul_comm]⟩

theorem affine_eq {a b c d : Bool} {p q : X} :
    affine (a,b) p = affine (c,d) q ↔
      (∃ r : ℂ, r • plane c d (z q) (w q) = plane a b (z p) (w p)) ∧
      (∃ s : ℂ, s • line c (z q) = line a (z p)) := by
  simp only [affine,Subtype.mk.injEq,Prod.mk.injEq,mk_eq_mk_iff']

theorem affine_base (a b : Bool) (p : X) (h : z p ≠ 0) :
    affine (a,b) p = affine (!a,b) (changeBase b p) := by
  rw [affine_eq]
  constructor
  · refine ⟨if b then z p else 1,?_⟩
    funext i
    cases a <;> cases b <;> fin_cases i <;>
      simp [changeBase,pack_z,pack_w,plane] <;> field_simp
  · refine ⟨z p,?_⟩
    funext i
    cases a <;> fin_cases i <;> simp [changeBase,pack_z,line,h]

theorem affine_fiber (a b : Bool) (p : X) (h : w p ≠ 0) :
    affine (a,b) p = affine (a,!b) (changeFiber p) := by
  rw [affine_eq]
  constructor
  · refine ⟨w p,?_⟩
    funext i
    cases a <;> cases b <;> fin_cases i <;>
      simp [changeFiber,pack_z,pack_w,plane] <;> field_simp
  · exact ⟨1,by simp [changeFiber,pack_z]⟩

theorem affine_same {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    affine c p = affine d q := by
  induction h with
  | refl => rfl
  | base a b p h => exact affine_base a b p h
  | fiber a b p h => exact affine_fiber a b p h
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

def toBlowUp : Surface → BlowUp :=
  Quotient.lift (fun p : Chart × X => affine p.1 p.2) (fun _ _ h => affine_same h)

theorem toBlowUp_param (c : Chart) (p : X) :
    toBlowUp (param c p) = affine c p := rfl

end Twisted.Incidence
end

/-! The four affine patches exhaust the incidence locus and identify
two representatives exactly when they represent the same atlas point. -/
noncomputable section
namespace Twisted.Incidence
open Atlas Projectivization

theorem affine_injective (c : Chart) : Function.Injective (affine c) := by
  rcases c with ⟨a,b⟩
  intro p q he
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := affine_eq.mp he
  have h₁ : s = 1 := by
    have hv := congrFun hs (if a then 1 else 0)
    cases a <;> simpa [line] using hv
  have h₂ : r = 1 := by
    have hv := congrFun hr (if b then if a then 1 else 0 else 2)
    cases a <;> cases b <;> simpa [plane] using hv
  rw [h₁,one_smul] at hs
  rw [h₂,one_smul] at hr
  have hz : z p = z q := by
    have hv := congrFun hs.symm (if a then 0 else 1)
    cases a <;> simpa [line] using hv
  have hw : w p = w q := by
    have hv := congrFun hr.symm (if b then 2 else if a then 1 else 0)
    cases a <;> cases b <;> simpa [plane] using hv
  exact (unpack p).symm.trans ((congrArg₂ pack hz hw).trans (unpack q))

theorem affine_overlap {c d : Chart} {p q : X} (h : affine c p = affine d q) :
    overlap c d p := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨c,d⟩
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := affine_eq.mp h.symm
  constructor
  · intro hne hz
    have hv := congrFun hs (if c then 1 else 0)
    cases a <;> cases c <;> simp [line,hz] at hne hv
  · intro hne hw
    have hv := congrFun hr (if d then if c then 1 else 0 else 2)
    cases b <;> cases d <;> cases a <;> cases c <;> simp [plane,hw] at hne hv

theorem affine_iff {c d : Chart} {p q : X} :
    affine c p = affine d q ↔ SamePoint c p d q := by
  refine ⟨fun he => ?_,affine_same⟩
  have h := (affine_overlap he).samePoint
  have hq := affine_injective d ((affine_same h).symm.trans he)
  rwa [← hq]

theorem toBlowUp_injective : Function.Injective toBlowUp := by
  refine fun r s => Quotient.inductionOn₂ r s ?_
  rintro ⟨c,p⟩ ⟨d,q⟩ h
  exact param_eq.mpr (affine_iff.mp h)

theorem line_normalize (g : Fin 2 → ℂ) (hg : g ≠ 0) :
    ∃ (a : Bool) (u s : ℂ), s ≠ 0 ∧ s • line a u = g := by
  by_cases h : g 0 = 0
  · have h₁ : g 1 ≠ 0 := by
      intro h'
      exact hg (by funext i;fin_cases i <;> simp [h,h'])
    refine ⟨true,0,g 1,h₁,?_⟩
    funext i
    fin_cases i <;> simp [line,h]
  · refine ⟨false,g 1 / g 0,g 0,h,?_⟩
    funext i
    fin_cases i <;> simp [line]
    field_simp

theorem plane_normalize (a : Bool) (u : ℂ) (f : Fin 3 → ℂ)
    (h : f 0 * line a u 1 = f 1 * line a u 0) :
    ∃ (b : Bool) (v r : ℂ), r • plane a b u v = f := by
  let t := f (if a then 1 else 0)
  have h₀ : f 0 = line a u 0 * t := by
    cases a <;> simp [line,t] at h ⊢
    exact h.trans (mul_comm _ _)
  have h₁ : f 1 = line a u 1 * t := by
    cases a <;> simp [line,t] at h ⊢
    exact h.symm.trans (mul_comm _ _)
  by_cases hz : f 2 = 0
  · refine ⟨true,0,t,?_⟩
    funext i
    fin_cases i
    · change _ = f 0; rw [h₀];cases a <;> simp [line,plane,mul_comm]
    · change _ = f 1; rw [h₁];cases a <;> simp [line,plane,mul_comm]
    · cases a <;> simp [plane,hz]
  · refine ⟨false,t / f 2,f 2,?_⟩
    funext i
    fin_cases i
    · change _ = f 0; rw [h₀];cases a <;> simp [line,plane] <;> field_simp
    · change _ = f 1; rw [h₁];cases a <;> simp [line,plane] <;> field_simp
    · cases a <;> simp [plane]

theorem toBlowUp_surjective : Function.Surjective toBlowUp := by
  rintro ⟨⟨P,L⟩,h⟩
  obtain ⟨a,u,s,hs,hg⟩ := line_normalize L.rep L.rep_nonzero
  change P.rep 0 * L.rep 1 = P.rep 1 * L.rep 0 at h
  rw [← hg,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm,mul_left_comm (P.rep 1),mul_right_inj' hs] at h
  obtain ⟨b,v,r,hr⟩ := plane_normalize a u P.rep h
  refine ⟨param (a,b) (pack u v),Subtype.ext ?_⟩
  rw [toBlowUp_param]
  apply Prod.ext
  · dsimp only [affine,pack_z,pack_w]
    exact (((mk_eq_mk_iff' ℂ _ _ P.rep_nonzero (plane_ne a b u v)).mpr ⟨r,hr⟩).symm.trans
      (mk_rep P))
  · dsimp only [affine,pack_z,pack_w]
    exact (((mk_eq_mk_iff' ℂ _ _ L.rep_nonzero (line_ne a u)).mpr ⟨s,hg⟩).symm.trans
      (mk_rep L))

/-- Bijection with the incidence subspace of ℂP² × ℂP¹. -/
def surfaceEquiv : Surface ≃ BlowUp :=
  Equiv.ofBijective toBlowUp ⟨toBlowUp_injective,toBlowUp_surjective⟩

theorem surfaceEquiv_param (c : Chart) (p : X) :
    surfaceEquiv (param c p) = affine c p := rfl

end Twisted.Incidence
end

/-! The homogeneous-coordinate comparison is a homeomorphism for
the quotient topologies on complex projective space and the
subspace topology on the incidence locus. -/
noncomputable section
namespace Twisted.Incidence
open Atlas Projectivization Set

abbrev Nonzero (n : ℕ) := {v : Fin (n+1) → ℂ // v ≠ 0}

/-- Give complex projective space its quotient topology. -/
scoped instance projectiveTopology (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced (mk' ℂ : Nonzero n → CP n) inferInstance

variable {n : ℕ}

theorem proj_continuous : Continuous (mk' ℂ : Nonzero n → CP n) :=
  continuous_coinduced_rng

def rescale (a : ℂˣ) (v : Nonzero n) : Nonzero n :=
  ⟨(a : ℂ) • v.val,smul_ne_zero a.ne_zero v.property⟩

theorem rescale_continuous (a : ℂˣ) :
    Continuous (rescale a : Nonzero n → Nonzero n) :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

theorem proj_open : IsOpenMap (mk' ℂ : Nonzero n → CP n) := by
  intro s hs
  apply (isOpen_coinduced (f := (mk' ℂ : Nonzero n → CP n))).mpr
  have he : (mk' ℂ : Nonzero n → CP n) ⁻¹' (mk' ℂ '' s) =
      ⋃ a : ℂˣ, rescale a ⁻¹' s := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨a,ha⟩ := (mk_eq_mk_iff ℂ _ _ w.property v.property).mp he
      have hw' : rescale a v = w := Subtype.ext ha
      exact ⟨a,show rescale a v ∈ s by rwa [hw']⟩
    · rintro ⟨a,ha⟩
      exact ⟨rescale a v,ha,(mk_eq_mk_iff ℂ _ _ (rescale a v).property v.property).mpr ⟨a,rfl⟩⟩
  rw [he]
  exact isOpen_iUnion fun a => hs.preimage (rescale_continuous a)

theorem proj_minors (v w : Nonzero n) :
    mk' ℂ v = mk' ℂ w ↔ ∀ i j, v.val i * w.val j = v.val j * w.val i := by
  rw [mk'_eq_mk,mk'_eq_mk,mk_eq_mk_iff']
  constructor
  · rintro ⟨a,ha⟩ i j
    rw [← ha]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp w.property
    change w.val j ≠ 0 at hj
    refine ⟨v.val j / w.val j,?_⟩
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj,he i j]

theorem closed_proj_graph :
    IsClosed {q : Nonzero n × Nonzero n | mk' ℂ q.1 = mk' ℂ q.2} := by
  simp only [proj_minors,setOf_forall]
  have hl (i : Fin (n+1)) : Continuous (fun q : Nonzero n × Nonzero n => q.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hr (i : Fin (n+1)) : Continuous (fun q : Nonzero n × Nonzero n => q.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    ((hl i).mul (hr j)) ((hl j).mul (hr i))

theorem projective_t2 (n : ℕ) : T2Space (CP n) := by
  constructor
  intro x y
  let p : Nonzero n := ⟨x.rep,x.rep_nonzero⟩
  let q : Nonzero n := ⟨y.rep,y.rep_nonzero⟩
  have hp : mk' ℂ p = x := mk_rep _
  have hq : mk' ℂ q = y := mk_rep _
  rw [← hp,← hq]
  intro h
  obtain ⟨u,v,hu,hv,hp',hq',hd⟩ := isOpen_prod_iff.mp
    closed_proj_graph.isOpen_compl p q h
  refine ⟨mk' ℂ '' u,mk' ℂ '' v,proj_open _ hu,proj_open _ hv,
    ⟨p,hp',rfl⟩,⟨q,hq',rfl⟩,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨p',h₁,rfl⟩ ⟨q',h₂,he⟩
  exact hd (show (p',q') ∈ u ×ˢ v from ⟨h₁,h₂⟩) he.symm

theorem affine_continuous (c : Chart) : Continuous (affine c) := by
  have hz := z_smooth.continuous
  have hw := w_smooth.continuous
  have hf : Continuous (fun p => plane c.1 c.2 (z p) (w p)) := by
    apply continuous_pi
    intro i
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> fin_cases i <;> simp [plane] <;> fun_prop
  have hg : Continuous (fun p => line c.1 (z p)) := by
    apply continuous_pi
    intro i
    rcases c with ⟨a,b⟩
    cases a <;> fin_cases i <;> simp [line] <;> fun_prop
  exact ((proj_continuous.comp (hf.subtype_mk (fun p => plane_ne _ _ _ _))).prodMk
    (proj_continuous.comp (hg.subtype_mk (fun p => line_ne _ _)))).subtype_mk _

theorem surfaceEquiv_continuous : Continuous surfaceEquiv := by
  have hc : Continuous (surfaceEquiv ∘ Quotient.mk chartEquiv) :=
    continuous_prod_of_discrete_left.mpr affine_continuous
  exact continuous_coinduced_dom.mpr hc

/-- The projective comparison respects the subspace topology inherited
from the product of the two projective spaces. -/
def surfaceHomeomorph : Surface ≃ₜ BlowUp := by
  letI : CompactSpace Surface := surface_compact
  letI : T2Space (CP 2) := projective_t2 _
  letI : T2Space (CP 1) := projective_t2 _
  exact surfaceEquiv.toHomeomorphOfContinuousClosed surfaceEquiv_continuous
    surfaceEquiv_continuous.isClosedMap

theorem surfaceHomeomorph_param (c : Chart) (p : X) :
    surfaceHomeomorph (param c p) = affine c p := rfl

end Twisted.Incidence
end

/-! The ordinary affine charts on the incidence locus. The chart
inverses divide by the selected nonzero homogeneous coordinates in
each factor. All four patches use the unmodified Euclidean topology. -/
noncomputable section
namespace Twisted.Incidence
open Atlas Projectivization Set Topology
open scoped ContDiff Manifold

def lineIndex (a : Bool) : Fin 2 := if a then 1 else 0
def planeIndex (a b : Bool) : Fin 3 := if b then if a then 1 else 0 else 2

def domain (c : Chart) : Set BlowUp :=
  {r | r.val.2.rep (lineIndex c.1) ≠ 0 ∧
       r.val.1.rep (planeIndex c.1 c.2) ≠ 0}

def ratios (c : Chart) (r : BlowUp) : X :=
  pack (r.val.2.rep (lineIndex (!c.1)) / r.val.2.rep (lineIndex c.1))
    (r.val.1.rep (planeIndex c.1 (!c.2)) / r.val.1.rep (planeIndex c.1 c.2))

theorem affine_rep (c : Chart) (p : X) :
    (∃ s : ℂ, s ≠ 0 ∧ (affine c p).val.2.rep = s • line c.1 (z p)) ∧
    (∃ t : ℂ, t ≠ 0 ∧ (affine c p).val.1.rep = t • plane c.1 c.2 (z p) (w p)) := by
  obtain ⟨s,hs⟩ := exists_smul_eq_mk_rep ℂ _ (line_ne c.1 (z p))
  obtain ⟨t,ht⟩ := exists_smul_eq_mk_rep ℂ _ (plane_ne c.1 c.2 (z p) (w p))
  exact ⟨⟨s,s.ne_zero,hs.symm⟩,⟨t,t.ne_zero,ht.symm⟩⟩

theorem ratios_affine (c : Chart) (p : X) : ratios c (affine c p) = p := by
  obtain ⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩ := affine_rep c p
  rw [ratios,he,hf]
  refine Eq.trans (congrArg₂ pack ?_ ?_) (unpack p)
  · rcases c with ⟨a,b⟩
    cases a <;> simp [line,lineIndex] <;> field_simp
  · rcases c with ⟨a,b⟩
    cases a <;> cases b <;> simp [plane,planeIndex] <;> field_simp

theorem affine_domain (c : Chart) (p : X) : affine c p ∈ domain c := by
  obtain ⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩ := affine_rep c p
  simp only [domain,mem_setOf_eq,he,hf]
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> simp [line,plane,lineIndex,planeIndex,hs,ht]

theorem domain_overlap {c d : Chart} {p : X} (h : affine c p ∈ domain d) :
    overlap c d p := by
  obtain ⟨⟨s,_,he⟩,⟨t,_,hf⟩⟩ := affine_rep c p
  simp only [domain,mem_setOf_eq,he,hf] at h
  rcases c with ⟨a,b⟩
  rcases d with ⟨c,d⟩
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · intro hn hz
    cases a <;> cases c <;> simp [lineIndex,line,hz] at hn h₁
  · intro hn hw
    cases a <;> cases c <;> cases b <;> cases d <;> simp [planeIndex,plane,hw] at hn h₂

theorem affine_cover (r : BlowUp) : ∃ c : Chart, r ∈ range (affine c) := by
  obtain ⟨x,rfl⟩ := toBlowUp_surjective r
  refine Quotient.inductionOn x ?_
  rintro ⟨c,p⟩
  exact ⟨c,p,rfl⟩

theorem affine_range (c : Chart) : range (affine c) = domain c := by
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact affine_domain c p
  · obtain ⟨d,p,rfl⟩ := affine_cover r
    intro h
    exact ⟨_,(affine_same (domain_overlap h).samePoint).symm⟩

theorem affine_embedding (c : Chart) : IsOpenEmbedding (affine c) :=
  surfaceHomeomorph.isOpenEmbedding.comp (param_embedding c)

def projectivePatch (c : Chart) : OpenPartialHomeomorph BlowUp X :=
  ((affine_embedding c).toOpenPartialHomeomorph (affine c)).symm

theorem projectivePatch_source (c : Chart) : (projectivePatch c).source = domain c :=
  (IsOpenEmbedding.toOpenPartialHomeomorph_target _ (affine_embedding c)).trans (affine_range c)

theorem projectivePatch_symm (c : Chart) : ⇑(projectivePatch c).symm = affine c :=
  (affine_embedding c).toOpenPartialHomeomorph_apply (affine c)

theorem projectivePatch_affine (c : Chart) (p : X) :
    projectivePatch c (affine c p) = p :=
  (affine_embedding c).toOpenPartialHomeomorph_left_inv (affine c)

theorem projectivePatch_ratios {c : Chart} {r : BlowUp} (h : r ∈ domain c) :
    projectivePatch c r = ratios c r := by
  rw [← affine_range] at h
  obtain ⟨p,rfl⟩ := h
  rw [projectivePatch_affine,ratios_affine]

theorem projectivePatch_change {c d : Chart} {p : X} (h : overlap c d p) :
    projectivePatch d (affine c p) = chartChange c d p := by
  rw [affine_same h.samePoint,projectivePatch_affine]

scoped instance blowUpCharts : ChartedSpace X BlowUp where
  atlas := range projectivePatch
  chartAt r := projectivePatch (affine_cover r).choose
  mem_chart_source := by
    intro r
    rw [projectivePatch_source,← affine_range]
    exact (affine_cover r).choose_spec
  chart_mem_atlas r := ⟨_,rfl⟩

theorem blowUp_smooth : IsManifold 𝓘(ℝ,X) ∞ BlowUp := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
  let s := 𝓘(ℝ,X).symm ⁻¹' ((projectivePatch c).symm.trans (projectivePatch d)).source ∩
    range 𝓘(ℝ,X)
  have hs : ∀ p ∈ s, overlap c d p := by
    intro p hp
    have h : (projectivePatch c).symm p ∈ (projectivePatch d).source := hp.1.2
    rw [projectivePatch_symm,projectivePatch_source] at h
    exact domain_overlap h
  have hd : ContDiffOn ℝ ∞ (chartChange c d) s :=
    fun p hp => (chartChange_smooth (hs p hp)).contDiffWithinAt
  apply hd.congr
  intro p hp
  change projectivePatch d ((projectivePatch c).symm p) = chartChange c d p
  rw [projectivePatch_symm]
  exact projectivePatch_change (hs p hp)

end Twisted.Incidence
end

/-! The quotient atlas is diffeomorphic to the projective incidence locus
with its affine ratio charts. -/
noncomputable section
namespace Twisted.Incidence
open Atlas Set Topology Filter
open scoped ContDiff Manifold

local instance : IsManifold 𝓘(ℝ,X) ∞ Surface := surface_smooth
local instance : IsManifold 𝓘(ℝ,X) ∞ BlowUp := blowUp_smooth

theorem affine_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (affine c) := by
  intro p
  rw [← projectivePatch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas
      (show projectivePatch c ∈ atlas X BlowUp from ⟨c,rfl⟩)
  · change p ∈ ((affine_embedding c).toOpenPartialHomeomorph (affine c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem param_smooth (c : Chart) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (param c) := by
  intro p
  rw [← patch_symm]
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · exact IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)
  · change p ∈ ((param_embedding c).toOpenPartialHomeomorph (param c)).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _

theorem surfaceEquiv_smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ surfaceEquiv := by
  intro x
  obtain ⟨c,p,rfl⟩ : ∃ c p, param c p = x := ⟨x.out.1,x.out.2,x.out_eq⟩
  have hs : param c p ∈ (patch c).source := by
    rw [patch_source]
    exact ⟨p,rfl⟩
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (patch c) (param c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show patch c ∈ atlas X Surface from ⟨c,rfl⟩)) hs
  apply ((affine_smooth c _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(patch c).open_source.mem_nhds hs] with y hy
  rw [patch_source] at hy
  obtain ⟨q,rfl⟩ := hy
  rw [Function.comp_apply,patch_param,surfaceEquiv_param]

theorem surfaceEquiv_symm_smooth :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ surfaceEquiv.symm := by
  intro y
  obtain ⟨c,p,rfl⟩ := affine_cover y
  have hs : affine c p ∈ (projectivePatch c).source := by
    rw [projectivePatch_source]
    exact affine_domain _ _
  have hp : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (projectivePatch c) (affine c p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show projectivePatch c ∈ atlas X BlowUp from ⟨c,rfl⟩)) hs
  apply ((param_smooth c _).comp _ hp).congr_of_eventuallyEq
  filter_upwards [(projectivePatch c).open_source.mem_nhds hs] with v hv
  rw [projectivePatch_source,← affine_range] at hv
  obtain ⟨q,rfl⟩ := hv
  rw [Function.comp_apply,projectivePatch_affine,← surfaceEquiv_param,Equiv.symm_apply_apply]

def surfaceDiffeomorph : Surface ≃ₘ⟮𝓘(ℝ,X), 𝓘(ℝ,X)⟯ BlowUp where
  toEquiv := surfaceEquiv
  contMDiff_toFun := surfaceEquiv_smooth
  contMDiff_invFun := surfaceEquiv_symm_smooth

theorem surfaceDiffeomorph_param (c : Chart) (p : X) :
    surfaceDiffeomorph (param c p) = affine c p := rfl

theorem coordinates (c : Chart) (p : X) :
    ratios c (surfaceDiffeomorph (param c p)) = p :=
  ratios_affine _ _

end Twisted.Incidence
end

/-! The projection to the projective plane replaces precisely [0:0:1]
by a projective line. Off that point the projection is a homeomorphism.
In the two affine charts around the exceptional curve the formulas are
(u,v) ↦ (v,uv) and (u,v) ↦ (uv,v). -/
noncomputable section
namespace Twisted.Incidence
open Atlas Projectivization Set

def blowDown (r : BlowUp) : CP 2 := r.val.1

def center : CP 2 := mk ℂ ![0,0,1] (by
  intro h
  have h₂ := congrFun h 2
  simp at h₂)

theorem center_iff (P : CP 2) :
    P = center ↔ P.rep 0 = 0 ∧ P.rep 1 = 0 := by
  have h : ![(0 : ℂ),0,1] ≠ (0 : Fin 3 → ℂ) := by
    intro he
    have hv := congrFun he 2
    simp at hv
  have he : P = center ↔ ∃ c : ℂ, c • ![(0 : ℂ),0,1] = P.rep := by
    rw [← mk_eq_mk_iff' ℂ _ _ P.rep_nonzero h,mk_rep]
    rfl
  rw [he]
  constructor
  · rintro ⟨c,hc⟩
    rw [← hc]
    simp
  · rintro ⟨h₀,h₁⟩
    refine ⟨P.rep 2,?_⟩
    funext i
    fin_cases i <;> simp [h₀,h₁]

theorem incident_center (L : CP 1) : incident (center,L) := by
  have h := (center_iff center).mp rfl
  simp [incident,h.1,h.2]

/-- The fiber over the center is the full projective line. -/
def exceptional : CP 1 ≃ₜ {r : BlowUp // blowDown r = center} where
  toFun L := ⟨⟨(center,L),incident_center L⟩,rfl⟩
  invFun r := r.val.val.2
  left_inv _ := rfl
  right_inv r := Subtype.ext (Subtype.ext (Prod.ext r.property.symm rfl))
  continuous_toFun := ((continuous_const.prodMk continuous_id).subtype_mk
    incident_center).subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_val.snd

theorem incident_unique {P : CP 2} (h : P ≠ center) :
    ∃! L : CP 1, incident (P,L) := by
  let f : Fin 2 → ℂ := ![P.rep 0,P.rep 1]
  have hf : f ≠ 0 := by
    intro he
    exact h ((center_iff _).mpr ⟨congrFun he 0,congrFun he 1⟩)
  refine ⟨mk ℂ f hf,?_,?_⟩
  · have hi : incident (mk ℂ P.rep P.rep_nonzero,mk ℂ f hf) :=
      (incident_mk _ _ _ _).mpr (mul_comm _ _)
    rwa [mk_rep] at hi
  · intro L hL
    change P.rep 0 * L.rep 1 = P.rep 1 * L.rep 0 at hL
    apply Eq.symm
    refine Eq.trans ?_ (mk_rep L)
    apply (proj_minors (n:=1) ⟨f,hf⟩ ⟨L.rep,L.rep_nonzero⟩).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hL | exact hL.symm

theorem blowDown_continuous : Continuous blowDown := continuous_subtype_val.fst

theorem blowDown_closed : IsClosedMap blowDown := by
  letI : CompactSpace Surface := surface_compact
  letI : CompactSpace BlowUp := surfaceHomeomorph.compactSpace
  letI : T2Space (CP 2) := projective_t2 _
  exact blowDown_continuous.isClosedMap

theorem blowDown_bijective :
    Function.Bijective (fun r : {r : BlowUp // blowDown r ≠ center} =>
      (⟨blowDown r.val,r.property⟩ : {P : CP 2 // P ≠ center})) := by
  constructor
  · rintro ⟨⟨⟨P,L⟩,hi⟩,hn⟩ ⟨⟨⟨Q,M⟩,hj⟩,_⟩ he
    have h : P = Q := congrArg Subtype.val he
    subst Q
    have h' : L = M := (incident_unique (P:=P) hn).unique hi hj
    subst M
    rfl
  · rintro ⟨P,hP⟩
    obtain ⟨L,hL,_⟩ := incident_unique hP
    exact ⟨⟨⟨(P,L),hL⟩,hP⟩,rfl⟩

/-- The only non-singleton fiber lies over [0:0:1]. -/
def offCenter : {r : BlowUp // blowDown r ≠ center} ≃ₜ {P : CP 2 // P ≠ center} :=
  (Equiv.ofBijective _ blowDown_bijective).toHomeomorphOfContinuousClosed
    ((blowDown_continuous.comp continuous_subtype_val).subtype_mk _)
    (blowDown_closed.restrictPreimage {P | P ≠ center})

theorem offCenter_apply (r : {r : BlowUp // blowDown r ≠ center}) :
    (offCenter r).val = blowDown r.val := rfl

theorem blowDown_left (u v : ℂ) :
    blowDown (affine (false,false) (pack u v)) =
      mk ℂ ![v,u*v,1] (plane_ne false false u v) := rfl

theorem blowDown_right (u v : ℂ) :
    blowDown (affine (true,false) (pack u v)) =
      mk ℂ ![u*v,v,1] (plane_ne true false u v) := rfl

end Twisted.Incidence
end

/-! The punctured projective plane is covered by the affine charts
[1:u:v] and [u:1:v]. Where v is nonzero these charts meet the
punctured affine plane [r:s:1] about the deleted point. -/
noncomputable section
namespace Twisted.Incidence.SumModel
open Atlas Projectivization Set Topology

abbrev Piece := {P : CP 2 // P ≠ center}

theorem ne_center (f : Fin 3 → ℂ) (h : f 0 ≠ 0 ∨ f 1 ≠ 0) (hf : f ≠ 0) :
    mk ℂ f hf ≠ center := by
  intro he
  obtain ⟨h₀,h₁⟩ := (center_iff _).mp he
  obtain ⟨s,hs⟩ := exists_smul_eq_mk_rep ℂ f hf
  rw [← hs] at h₀ h₁
  rcases h with h|h
  · exact mul_ne_zero s.ne_zero h h₀
  · exact mul_ne_zero s.ne_zero h h₁

theorem pc_ne (a : Bool) (p : X) : blowDown (affine (a,true) p) ≠ center := by
  apply ne_center _ _ (plane_ne a true (z p) (w p))
  cases a <;> simp [plane]

def pc (a : Bool) (p : X) : Piece :=
  ⟨mk ℂ (plane a true (z p) (w p)) (plane_ne _ _ _ _),pc_ne a p⟩

theorem pc_eq {a b : Bool} {p q : X} :
    pc a p = pc b q ↔ affine (a,true) p = affine (b,true) q := by
  have h : pc a p = pc b q ↔
      offCenter ⟨affine (a,true) p,pc_ne a p⟩ =
      offCenter ⟨affine (b,true) q,pc_ne b q⟩ := Iff.rfl
  rw [h,offCenter.injective.eq_iff,Subtype.mk.injEq]

theorem pc_embedding (a : Bool) : IsOpenEmbedding (pc a) := by
  let D := {r : BlowUp | blowDown r ≠ center}
  have he := affine_embedding (a,true)
  have h : IsOpenEmbedding (D.codRestrict (affine (a,true)) (pc_ne a)) :=
    .of_isEmbedding_isOpenMap (he.isEmbedding.codRestrict D (pc_ne a))
      (he.isOpenMap.codRestrict (pc_ne a))
  exact offCenter.isOpenEmbedding.comp h

theorem pc_cover (x : Piece) : ∃ a p, pc a p = x := by
  have h : x.val.rep 0 ≠ 0 ∨ x.val.rep 1 ≠ 0 := by
    by_contra! hh
    exact x.property ((center_iff _).mpr hh)
  rcases h with h|h
  · refine ⟨false,pack (x.val.rep 1 / x.val.rep 0) (x.val.rep 2 / x.val.rep 0),
      Subtype.ext ?_⟩
    refine Eq.trans ?_ (mk_rep x.val)
    symm
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨x.val.rep 0,?_⟩
    funext i
    fin_cases i <;> simp [plane,pack_z,pack_w] <;> field_simp
  · refine ⟨true,pack (x.val.rep 0 / x.val.rep 1) (x.val.rep 2 / x.val.rep 1),
      Subtype.ext ?_⟩
    refine Eq.trans ?_ (mk_rep x.val)
    symm
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨x.val.rep 1,?_⟩
    funext i
    fin_cases i <;> simp [plane,pack_z,pack_w] <;> field_simp

theorem pt_vec_ne (r s : ℂ) : ![r,s,(1 : ℂ)] ≠ 0 := by
  intro h
  have hv := congrFun h 2
  simp at hv

def pt (r s : ℂ) (h : r ≠ 0 ∨ s ≠ 0) : Piece :=
  ⟨mk ℂ ![r,s,1] (pt_vec_ne r s),ne_center _ h (pt_vec_ne r s)⟩

theorem pt_eq {r s t u : ℂ} {h : r ≠ 0 ∨ s ≠ 0} {k : t ≠ 0 ∨ u ≠ 0} :
    pt r s h = pt t u k ↔ r = t ∧ s = u := by
  constructor
  · intro he
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℂ _ _ (pt_vec_ne r s) (pt_vec_ne t u)).mp
      (congrArg Subtype.val he)
    have h₁ : c = 1 := by simpa using congrFun hc 2
    rw [h₁,one_smul] at hc
    exact ⟨congrFun hc.symm 0,congrFun hc.symm 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem pt_ne (a : Bool) (p : X) (h : w p ≠ 0) :
    line a (z p) 0 / w p ≠ 0 ∨ line a (z p) 1 / w p ≠ 0 := by
  cases a <;> simp [line,h]

theorem pc_pt (a : Bool) (p : X) (h : w p ≠ 0) :
    pc a p = pt (line a (z p) 0 / w p) (line a (z p) 1 / w p) (pt_ne a p h) := by
  apply Subtype.ext
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨w p,?_⟩
  funext i
  cases a <;> fin_cases i <;> simp [line,plane] <;> field_simp

end Twisted.Incidence.SumModel
end

/-! The fiberwise conjugate duality map between the two bundle charts.
    Its denominator is the squared Hermitian length of a normalized
    representative of a projective line. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

def flip (p : X) : X :=
  pack (z p) (conj (w p) / (1 + (Complex.normSq (z p) : ℂ)))

def unflip (p : X) : X :=
  pack (z p) (conj (w p) * (1 + (Complex.normSq (z p) : ℂ)))

theorem flip_z (p : X) : z (flip p) = z p := pack_z _ _
theorem flip_w (p : X) : w (flip p) = conj (w p) / (1 + (Complex.normSq (z p) : ℂ)) :=
  pack_w _ _
theorem unflip_z (p : X) : z (unflip p) = z p := pack_z _ _
theorem unflip_w (p : X) : w (unflip p) = conj (w p) * (1 + (Complex.normSq (z p) : ℂ)) :=
  pack_w _ _

theorem flip_denom_ne (u : ℂ) : 1 + (Complex.normSq u : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg u)).ne'

private lemma pack_smooth {f : X → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => pack (z p) (f p)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp z_smooth
  · exact Complex.imCLM.contDiff.comp z_smooth
  · exact Complex.reCLM.contDiff.comp hf
  · exact Complex.imCLM.contDiff.comp hf

private lemma denom_smooth :
    ContDiff ℝ ∞ (fun p => 1 + (Complex.normSq (z p) : ℂ)) := by
  simp only [Complex.normSq_eq_conj_mul_self]
  exact contDiff_const.add ((Complex.conjCLE.contDiff.comp z_smooth).mul z_smooth)

theorem flip_smooth : ContDiff ℝ ∞ flip :=
  by
    unfold flip
    simp only [div_eq_mul_inv]
    exact pack_smooth ((Complex.conjCLE.contDiff.comp w_smooth).mul
      (denom_smooth.inv fun p => flip_denom_ne (z p)))

theorem unflip_smooth : ContDiff ℝ ∞ unflip :=
  pack_smooth ((Complex.conjCLE.contDiff.comp w_smooth).mul denom_smooth)

theorem flip_unflip (p : X) : flip (unflip p) = p := by
  rw [flip,unflip_z,unflip_w,map_mul,map_add,map_one,Complex.conj_ofReal,starRingEnd_self_apply,
    mul_div_cancel_right₀ _ (flip_denom_ne _),unpack]

theorem unflip_flip (p : X) : unflip (flip p) = p := by
  rw [unflip,flip_z,flip_w,map_div₀,map_add,map_one,Complex.conj_ofReal,starRingEnd_self_apply,
    div_mul_cancel₀ _ (flip_denom_ne _),unpack]

theorem flip_injective : Function.Injective flip :=
  Function.LeftInverse.injective unflip_flip

theorem flip_changeBase (p : X) (hp : z p ≠ 0) :
    flip (changeBase true p) = changeBase false (flip p) := by
  have hn : conj (z p) ≠ 0 := by simpa using hp
  simp only [flip,changeBase,if_true,Bool.false_eq_true,if_false,pack_z,pack_w,map_div₀]
  congr 1
  rw [div_eq_iff (flip_denom_ne _)]
  rw [Complex.normSq_inv,Complex.ofReal_inv]
  have hd := flip_denom_ne (z p)
  have hs := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hp).ne'
  field_simp
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem flip_compat {a b : Bool} {p q : X} :
    affine (a,true) p = affine (b,true) q ↔ affine (a,false) (flip p) = affine (b,false) (flip q) := by
  by_cases h : a = b
  · subst b
    rw [(affine_injective (a,true)).eq_iff,(affine_injective (a,false)).eq_iff,
      flip_injective.eq_iff]
  have hb : b = !a := by cases a <;> cases b <;> simp_all
  subst b
  by_cases hp : z p = 0
  · constructor
    · intro he
      exact False.elim ((affine_overlap he).1 h hp)
    · intro he
      exact False.elim ((affine_overlap he).1 h ((flip_z p).trans hp))
  rw [affine_base a true p hp,affine_base a false (flip p) (by rwa [flip_z]),
    ← flip_changeBase p hp,(affine_injective _).eq_iff,(affine_injective _).eq_iff,
    flip_injective.eq_iff]

theorem flip_mixed {a b : Bool} {p q : X} :
    affine (a,true) p = affine (b,false) (flip q) ↔
      w p ≠ 0 ∧ affine (a,true) (unflip (changeFiber p)) = affine (b,true) q := by
  rw [flip_compat,flip_unflip]
  constructor
  · intro he
    have hw : w p ≠ 0 := (affine_overlap he).2 (show true ≠ false by decide)
    exact ⟨hw,(affine_fiber a true p hw).symm.trans he⟩
  · rintro ⟨hw,he⟩
    exact (affine_fiber a true p hw).trans he

end Twisted.Incidence.SumModel
end

/-! Punctured projective charts on the two sides of the neck. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas Topology Set Filter
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth

def radialChart (b : Bool) : X ≃ₜ X := if b then Homeomorph.refl X else
  ⟨⟨flip,unflip,unflip_flip,flip_unflip⟩, flip_smooth.continuous, unflip_smooth.continuous⟩

theorem radialChart_smooth (b : Bool) : ContDiff ℝ ∞ (radialChart b) := by
  cases b
  · exact flip_smooth
  · exact contDiff_id

theorem radialChart_symm_smooth (b : Bool) : ContDiff ℝ ∞ (radialChart b).symm := by
  cases b
  · exact unflip_smooth
  · exact contDiff_id

def inChart (b a : Bool) (p : X) : BlowUp := affine (a,b) (radialChart b p)

theorem pc_inChart {a d : Bool} {p q : X} (b : Bool) :
    pc a p = pc d q ↔ inChart b a p = inChart b d q := by
  cases b
  · exact pc_eq.trans flip_compat
  · exact pc_eq

def sideMap (b : Bool) (x : Piece) : BlowUp :=
  inChart b (pc_cover x).choose (pc_cover x).choose_spec.choose

theorem sideMap_pc (b a : Bool) (p : X) : sideMap b (pc a p) = inChart b a p :=
  (pc_inChart b).mp (pc_cover (pc a p)).choose_spec.choose_spec

theorem sideMap_injective (b : Bool) : Function.Injective (sideMap b) := by
  intro x y
  obtain ⟨a,p,rfl⟩ := pc_cover x
  obtain ⟨d,q,rfl⟩ := pc_cover y
  rw [sideMap_pc,sideMap_pc]
  exact (pc_inChart b).mpr

theorem sideMap_continuous (b : Bool) : Continuous (sideMap b) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a,p,rfl⟩ := pc_cover x
  apply (pc_embedding a).continuousAt_iff.mp
  rw [show sideMap b ∘ pc a = affine (a,b) ∘ radialChart b from funext (sideMap_pc b a)]
  exact ((affine_continuous (a,b)).comp (radialChart b).continuous).continuousAt

theorem sideMap_mixed (a d : Bool) (p q : X) :
    sideMap true (pc a p) = sideMap false (pc d q) ↔
      w p ≠ 0 ∧ pc a (unflip (changeFiber p)) = pc d q := by
  rw [sideMap_pc,sideMap_pc,pc_eq]
  exact flip_mixed

end Twisted.Incidence.SumModel
end

/-! Radial inversion of the shared punctured affine four-space.
It interchanges the two sides of the unit sphere and fixes the sphere pointwise. -/
noncomputable section
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

def radial (r s : ℂ) : ℂ × ℂ :=
  (r / (Complex.normSq r + Complex.normSq s : ℝ), s / (Complex.normSq r + Complex.normSq s : ℝ))

lemma sum_positive {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    0 < Complex.normSq r + Complex.normSq s := by
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)

theorem radial_ne {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    (radial r s).1 ≠ 0 ∨ (radial r s).2 ≠ 0 := by
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  exact h.imp (fun hr => div_ne_zero hr d) (fun hs => div_ne_zero hs d)

theorem radial_norm (r s : ℂ) :
    Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 =
      (Complex.normSq r + Complex.normSq s)⁻¹ := by
  simp only [radial,Complex.normSq_div,Complex.normSq_ofReal,← add_div]
  by_cases h : Complex.normSq r + Complex.normSq s = 0
  · simp [h]
  field_simp

theorem radial_radial {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    radial (radial r s).1 (radial r s).2 = (r,s) := by
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  unfold radial at *
  have e := radial_norm r s
  unfold radial at e
  rw [e,Complex.ofReal_inv]
  exact Prod.ext (by dsimp;field_simp) (by dsimp;field_simp)

theorem radial_sphere {r s : ℂ} (h : Complex.normSq r + Complex.normSq s = 1) :
    radial r s = (r,s) := by simp [radial,h]

theorem radial_smooth {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s) := by
  have hd : ContDiff ℝ ∞ (fun z : ℂ × ℂ => (↑(Complex.normSq z.1 + Complex.normSq z.2) : ℂ)) := by
    simp only [Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
    exact ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_fst).add
      ((Complex.conjCLE.contDiff.comp contDiff_snd).mul contDiff_snd)
  have d := Complex.ofReal_ne_zero.mpr (sum_positive h).ne'
  unfold radial
  apply ContDiffAt.prodMk
  · simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (hd.contDiffAt.inv d)
  · simp only [div_eq_mul_inv]
    exact contDiffAt_snd.mul (hd.contDiffAt.inv d)

theorem radial_inside {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 < 1 ↔
      1 < Complex.normSq r + Complex.normSq s := by
  rw [radial_norm,inv_lt_one_iff₀]
  simp [(sum_positive h).not_ge]

theorem radial_outside {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    1 < Complex.normSq (radial r s).1 + Complex.normSq (radial r s).2 ↔
      Complex.normSq r + Complex.normSq s < 1 := by
  rw [radial_norm,one_lt_inv₀ (sum_positive h)]
end Twisted.Incidence.SumModel
end

/-! In the punctured affine plane at the deleted projective point, the
transition between the two pieces is precisely real radial inversion. -/
noncomputable section
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

lemma unflip_fiber_ne {p : X} (h : w p ≠ 0) : w (unflip (changeFiber p)) ≠ 0 := by
  rw [unflip_w,changeFiber,pack_z,pack_w,map_inv₀]
  exact mul_ne_zero (inv_ne_zero (by simpa)) (flip_denom_ne _)

lemma radial_factor (a : Bool) (p : X) (h : w p ≠ 0) :
    w p * (↑(Complex.normSq (line a (z p) 0 / w p) +
      Complex.normSq (line a (z p) 1 / w p)) : ℂ) =
      w (unflip (changeFiber p)) := by
  have hu : Complex.normSq (line a (z p) 0) + Complex.normSq (line a (z p) 1) =
      1 + Complex.normSq (z p) := by
    cases a <;> simp [line,add_comm]
  have hc : conj (w p) ≠ 0 := by simpa
  rw [Complex.normSq_div,Complex.normSq_div,← add_div,hu,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,unflip_w,changeFiber,pack_z,pack_w,map_inv₀]
  rw [Complex.normSq_eq_conj_mul_self]
  field_simp

theorem radial_pc (a : Bool) (p : X) (h : w p ≠ 0) :
    pc a (unflip (changeFiber p)) =
      pt (radial (line a (z p) 0 / w p) (line a (z p) 1 / w p)).1
        (radial (line a (z p) 0 / w p) (line a (z p) 1 / w p)).2
          (radial_ne (pt_ne a p h)) := by
  rw [pc_pt a _ (unflip_fiber_ne h),pt_eq]
  have he : z (unflip (changeFiber p)) = z p := by rw [unflip_z,changeFiber,pack_z]
  simp only [radial,div_div,radial_factor a p h,he,and_self]

theorem radial_pt (r s : ℂ) (h : r ≠ 0 ∨ s ≠ 0) :
    ∃ a p, w p ≠ 0 ∧ pc a p = pt r s h ∧
      pc a (unflip (changeFiber p)) = pt (radial r s).1 (radial r s).2 (radial_ne h) := by
  have hp : ∃ a p, w p ≠ 0 ∧ line a (z p) 0 / w p = r ∧ line a (z p) 1 / w p = s := by
    rcases h with hr|hs
    · refine ⟨false,pack (s/r) r⁻¹,?_⟩
      simp [pack_z,pack_w,line,hr]
    · refine ⟨true,pack (r/s) s⁻¹,?_⟩
      simp [pack_z,pack_w,line,hs]
  obtain ⟨a,p,hw,hr,hs⟩ := hp
  refine ⟨a,p,hw,?_,?_⟩
  · rw [pc_pt a _ hw,pt_eq]
    exact ⟨hr,hs⟩
  rw [radial_pc a _ hw,pt_eq,hr,hs]
  exact ⟨rfl,rfl⟩
end Twisted.Incidence.SumModel
end

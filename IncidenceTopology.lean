import IncidenceEquiv

/-! The homogeneous-coordinate comparison is a homeomorphism for
the quotient topologies on complex projective space and the
subspace topology on the incidence locus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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

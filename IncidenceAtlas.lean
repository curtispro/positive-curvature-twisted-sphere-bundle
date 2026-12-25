import IncidenceTopology

/-! The ordinary affine charts on the incidence locus. The chart
inverses divide by the selected nonzero homogeneous coordinates in
each factor. All four patches use the unmodified Euclidean topology. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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

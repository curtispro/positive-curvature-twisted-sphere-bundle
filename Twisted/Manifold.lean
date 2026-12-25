import Twisted.Overlap

/-!
# The smooth four-manifold defined by the transition maps

Use the quotient topology on the four copies of ℝ⁴. Each of the four
parameterizations is an open embedding. Their inverses form a smooth
atlas. Closedness of the overlap graphs controls the behavior at the
two inversion loci and gives the Hausdorff property.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
open Set Topology
open scoped ContDiff Manifold

abbrev Surface := Quotient chartEquiv

def param (c : Chart) (p : X) : Surface := Quotient.mk chartEquiv (c,p)

theorem param_eq {c d : Chart} {p q : X} :
    param c p = param d q ↔ SamePoint c p d q :=
  Quotient.eq (r := chartEquiv) (x := (c,p)) (y := (d,q))

theorem param_injective (c : Chart) : Function.Injective (param c) :=
  fun _ _ h => samePoint_in_chart.mp (param_eq.mp h)

theorem param_preimage (c d : Chart) (s : Set X) :
    param c ⁻¹' (param d '' s) =
    {p | overlap c d p} ∩ chartChange c d ⁻¹' s := by
  ext p
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨ho,ht⟩ := samePoint_iff_change.mp (param_eq.mp he.symm)
    exact ⟨ho, show chartChange c d p ∈ s from ht.symm ▸ hq⟩
  · rintro ⟨ho,hs⟩
    exact ⟨chartChange c d p, hs, (param_eq.mpr (overlap.samePoint ho)).symm⟩

theorem param_open (d : Chart) : IsOpenMap (param d) := by
  intro s hs
  apply (isOpen_coinduced (f := Quotient.mk chartEquiv)).mpr
  apply isOpen_prod_iff.mpr
  intro c p hp
  have hv : IsOpen (param c ⁻¹' (param d '' s)) := by
    rw [param_preimage]
    exact (overlapHomeomorph c d).isOpen_inter_preimage hs
  refine ⟨{c}, param c ⁻¹' (param d '' s), isOpen_discrete _, hv, rfl, hp, ?_⟩
  rintro ⟨u,q⟩ ⟨h,hq⟩
  obtain rfl : u = c := h
  exact hq

theorem param_embedding (c : Chart) : IsOpenEmbedding (param c) := by
  refine .of_continuous_injective_isOpenMap ?_ (param_injective c) (param_open c)
  exact (continuous_quotient_mk' (s := chartEquiv)).comp (Continuous.prodMk_right c)

theorem surface_compact : CompactSpace Surface := ⟨chartQuotient_compact⟩

theorem surface_secondCountable : SecondCountableTopology Surface := by
  apply TopologicalSpace.Quotient.secondCountableTopology
  exact isOpenMap_prod_of_discrete_left.mpr param_open

def patch (c : Chart) : OpenPartialHomeomorph Surface X :=
  ((param_embedding c).toOpenPartialHomeomorph (param c)).symm

theorem patch_source (c : Chart) : (patch c).source = range (param c) :=
  (param_embedding c).toOpenPartialHomeomorph_target (param c)

theorem patch_symm (c : Chart) : ⇑(patch c).symm = param c :=
  (param_embedding c).toOpenPartialHomeomorph_apply (param c)

theorem patch_param (c : Chart) (p : X) : patch c (param c p) = p :=
  (param_embedding c).toOpenPartialHomeomorph_left_inv (param c)

theorem patch_overlap (c d : Chart) (p : X) :
    param c p ∈ (patch d).source ↔ overlap c d p := by
  rw [patch_source]
  constructor
  · rintro ⟨q,h⟩
    exact (samePoint_iff_change.mp (param_eq.mp h.symm)).1
  · intro h
    exact ⟨_,(param_eq.mpr h.samePoint).symm⟩

theorem patch_change {c d : Chart} {p : X} (h : overlap c d p) :
    patch d (param c p) = chartChange c d p := by
  rw [param_eq.mpr h.samePoint, patch_param]

instance surfaceCharts : ChartedSpace X Surface where
  atlas := range patch
  chartAt x := patch x.out.1
  mem_chart_source := by
    intro x
    rw [patch_source]
    exact ⟨x.out.2, x.out_eq⟩
  chart_mem_atlas x := ⟨x.out.1, rfl⟩

theorem surface_smooth : IsManifold 𝓘(ℝ, X) ∞ Surface := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
  let s := 𝓘(ℝ, X).symm ⁻¹' ((patch c).symm.trans (patch d)).source ∩ range 𝓘(ℝ, X)
  have hs : ∀ p ∈ s, overlap c d p := by
    intro p hp
    have h : (patch c).symm p ∈ (patch d).source := hp.1.2
    rw [patch_symm] at h
    exact (patch_overlap c d p).mp h
  have hd : ContDiffOn ℝ ∞ (chartChange c d) s :=
    fun p hp => (chartChange_smooth (hs p hp)).contDiffWithinAt
  apply hd.congr
  intro p hp
  change patch d ((patch c).symm p) = chartChange c d p
  rw [patch_symm]
  exact patch_change (hs p hp)

theorem surface_finite_atlas : (atlas X Surface).Finite := finite_range patch

/-- The graph of the partial inversion relation is closed, even at zero.
On a switched chart the two coordinates have product one. -/
private theorem graph_closed {s : Set (X × X)} (hs : IsClosed s)
    (a b : Bool) {f g : X × X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsClosed {x | x ∈ s ∧ (a ≠ b → f x ≠ 0) ∧ (if a = b then f x else (f x)⁻¹) = g x} := by
  by_cases h : a = b
  · simpa [h] using hs.isClosed_eq hf hg
  · have hset : {x | x ∈ s ∧ (a ≠ b → f x ≠ 0) ∧ (if a = b then f x else (f x)⁻¹) = g x} =
        {x | x ∈ s ∧ f x * g x = 1} := by
      ext x
      simp only [mem_setOf_eq, if_neg h]
      constructor
      · rintro ⟨hx,hn,he⟩
        exact ⟨hx, by rw [← he, mul_inv_cancel₀ (hn h)]⟩
      · rintro ⟨hx,hx'⟩
        exact ⟨hx, fun _ => left_ne_zero_of_mul_eq_one hx', inv_eq_of_mul_eq_one_right hx'⟩
    rw [hset]
    exact hs.isClosed_eq (hf.mul hg) continuousOn_const

private theorem across_w (c d : Chart) (p : X) (hz : c.1 ≠ d.1 → z p ≠ 0) :
    w (acrossBase c.1 d.1 c.2 p) ≠ 0 ↔ w p ≠ 0 := by
  by_cases h : c.1 = d.1
  · simp only [acrossBase, if_pos h]
  · rw [acrossBase, if_neg h]
    exact base_preserves_fiber c.2 p (hz h)

private theorem change_z (c d : Chart) (p : X) :
    z (chartChange c d p) = if c.1 = d.1 then z p else (z p)⁻¹ := by
  unfold chartChange acrossFiber
  split <;> simp [acrossBase, apply_ite z, fiber_preserves_base, changeBase, pack_z]

private theorem change_w (c d : Chart) (p : X) :
    w (chartChange c d p) =
      if c.2 = d.2 then w (acrossBase c.1 d.1 c.2 p) else (w (acrossBase c.1 d.1 c.2 p))⁻¹ := by
  by_cases h : c.2 = d.2 <;> simp [chartChange, acrossFiber, h, changeFiber, pack_w]

theorem closed_overlap_graph (c d : Chart) :
    IsClosed {x : X × X | param c x.1 = param d x.2} := by
  let s := {x : X × X | x ∈ (univ : Set (X × X)) ∧
    (c.1 ≠ d.1 → z x.1 ≠ 0) ∧ (if c.1 = d.1 then z x.1 else (z x.1)⁻¹) = z x.2}
  have hs : IsClosed s :=
    graph_closed isClosed_univ c.1 d.1 (z_smooth.continuous.comp continuous_fst).continuousOn
      (z_smooth.continuous.comp continuous_snd).continuousOn
  let f := fun x : X × X => w (acrossBase c.1 d.1 c.2 x.1)
  have hf : ContinuousOn f s := by
    by_cases h : c.1 = d.1
    · simp only [f, acrossBase, if_pos h]
      exact (w_smooth.continuous.comp continuous_fst).continuousOn
    · simp only [f, acrossBase, if_neg h]
      intro x hx
      exact (w_smooth.continuous.continuousAt.comp
        ((changeBase_smooth c.2 (hx.2.1 h)).continuousAt.comp
          continuous_fst.continuousAt)).continuousWithinAt
  have he : {x : X × X | param c x.1 = param d x.2} =
      {x | x ∈ s ∧ (c.2 ≠ d.2 → f x ≠ 0) ∧ (if c.2 = d.2 then f x else (f x)⁻¹) = w x.2} := by
    ext x
    simp only [mem_setOf_eq, param_eq, samePoint_iff_change, s, f, ← change_z, ← change_w]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨⟨mem_univ _, h.1, congrArg z he⟩, fun hn => (across_w c d _ h.1).mpr (h.2 hn),
        congrArg w he⟩
    · rintro ⟨⟨_,hz,hz'⟩,hw,hw'⟩
      refine ⟨⟨hz, fun hn => (across_w c d _ hz).mp (hw hn)⟩, ?_⟩
      exact (unpack _).symm.trans ((congrArg₂ pack hz' hw').trans (unpack _))
  rw [he]
  exact graph_closed hs c.2 d.2 hf (w_smooth.continuous.comp continuous_snd).continuousOn

theorem surface_t2 : T2Space Surface := by
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨c,p⟩ ⟨d,q⟩ h
  obtain ⟨u,v,hu,hv,hp,hq,hdis⟩ := isOpen_prod_iff.mp
    (closed_overlap_graph c d).isOpen_compl p q h
  refine ⟨param c '' u, param d '' v, param_open c _ hu, param_open d _ hv,
    ⟨p,hp,rfl⟩, ⟨q,hq,rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨p',hp',rfl⟩ ⟨q',hq',he⟩
  exact hdis (show (p',q') ∈ u ×ˢ v from ⟨hp',hq'⟩) he.symm

theorem surface_pathConnected : PathConnectedSpace Surface := by
  let c₀ : Chart := (false, false)
  let u := pack 1 1
  have hjoin (x : Surface) : Joined x (param c₀ u) := by
    refine Quotient.inductionOn x ?_
    rintro ⟨c,p⟩
    have hu : overlap c₀ c u := by simp [overlap, u, pack_z, pack_w]
    rw [param_eq.mpr hu.samePoint]
    exact ⟨(PathConnectedSpace.joined p (chartChange c₀ c u)).somePath.map
      (param_embedding c).continuous⟩
  exact ⟨⟨param c₀ u⟩, fun x y => (hjoin x).trans (hjoin y).symm⟩

theorem surface_dimension (x : Surface) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, X) x) = 4 := by
  change Module.finrank ℝ X = 4
  simp [X, I4]

end Twisted.Atlas
end

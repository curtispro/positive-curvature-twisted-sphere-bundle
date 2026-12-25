import FamBudgetScale

/-! Smooth ambient representatives near the spin sphere give all of the
joint continuity, compact bounds and differentiability needed for the band. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule
open BandRealization Filter Topology LabelExtension

structure SmoothField where
  F : ℝ × Atlas.X → ℝ
  smooth : ∀ (n : ℕ) (t : ℝ) (q : Label), ContDiffAt ℝ n F (t,q.val)

namespace SmoothField
variable (u : SmoothField)

def value (t : ℝ) (q : Label) : ℝ := u.F (t,q.val)

def D : SmoothField where
  F := fun p => deriv (fun t => u.F (t,p.2)) p.1
  smooth := by
    intro n t q
    have hs := u.smooth (n+1) t q
    have hd : ContDiffAt ℝ n (fun p => fderiv ℝ u.F p (1,0)) (t,q.val) :=
      (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
    apply hd.congr_of_eventuallyEq
    filter_upwards [hs.eventually (by simp)] with p hp
    have hf := (hp.differentiableAt (by simp)).hasFDerivAt
    exact (hf.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem D_value (q : Label) : (fun t => u.D.value t q) = deriv (fun t => u.value t q) := rfl

theorem continuous : Continuous (fun p : ℝ × Label => u.value p.1 p.2) := by
  have hg : Continuous (fun p : ℝ × Label => (p.1,p.2.val)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun p =>
    (u.smooth 0 p.1 p.2).continuousAt.comp (f := fun x : ℝ × Label => (x.1,x.2.val)) (x := p) hg.continuousAt

theorem vertical (q : Label) : Differentiable ℝ (fun t => u.value t q) := by
  intro t
  exact ((u.smooth 1 t q).differentiableAt le_rfl).comp t
    ((differentiableAt_id).prodMk (differentiableAt_const _))

theorem slice (t : ℝ) : Continuous (u.value t) :=
  u.continuous.comp (Continuous.prodMk_right t)

theorem bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q, |u.value t q| ≤ K := by
  letI : CompactSpace Label := compact_labels
  have hc : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ (Set.univ : Set Label)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn u.continuous.continuousOn
  refine ⟨|K|,abs_nonneg _, fun t ht q => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (hK (t,q) ⟨ht,Set.mem_univ _⟩).trans (le_abs_self _)

theorem smoothOn (n : ℕ) : ContDiffOn ℝ n u.F regularLabels := by
  intro p hp
  exact (u.smooth n p.1 ⟨p.2,hp.2⟩).contDiffWithinAt

end SmoothField

theorem JetContinuity.ofSmooth {b : Cylinder} {u : Label → Angular} {g : Isotopy b u}
    (S P : SmoothField)
    (hS : ∀ t q, longitude (u (g.G t q)) = S.value t q)
    (hP : ∀ t q, rightJet (u (g.G t q)) = P.value t q) : JetContinuity g := by
  constructor
  · simp_rw [hS]
    exact S.D.continuous.continuousOn
  · simp_rw [hP]
    exact P.D.continuous.continuousOn

/-- Data from pulling the band tensor back to the cylinder. -/
structure RawBand (d : Data) where
  B : SmoothField
  xx : ∀ t q, regular t → d.b.pull d.kBand d.b.X d.b.X t q = B.value t q
  tt : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.T t q = 0
  tx : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.X t q = 0

namespace RawBand
variable {d : Data} (r : RawBand d)

def tensor : Tangential d where
  B := r.B.value
  xx := r.xx
  tt := r.tt
  tx := r.tx
  diff := r.B.vertical
  diff' := r.B.D.vertical
  continuous₂ := fun q => (r.B.D.D.vertical q).continuous

theorem jets (i : Side) : Continuous (r.tensor.jet i) := by
  cases i
  · exact r.B.D.slice 0
  · exact (r.B.D.slice Real.pi).neg

theorem regular_band {t : ℝ} (ht : regular t) (q : Label) :
    d.band t q = -(r.B.D.D.value t q) / 2 := r.tensor.lin_eq q ht

include r

theorem smooth (n : ℕ) : ContDiffOn ℝ n (onLabel d.band) regularLabels := by
  have hs : ContDiffOn ℝ n (fun p => -(r.B.D.D.F p) / 2) regularLabels :=
    (r.B.D.D.smoothOn n).neg.div_const _
  apply hs.congr
  rintro ⟨t,x⟩ hp
  let q : Label := ⟨x,hp.2⟩
  exact (onLabel_eq _ t q).trans (r.regular_band hp.1 q)

theorem bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, regular t → ∀ q, |d.band t q| ≤ K := by
  obtain ⟨K,hK,h⟩ := r.B.D.D.bounded
  refine ⟨K/2,by positivity,?_⟩
  intro t ht q
  rw [r.regular_band ht,abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h t ⟨ht.1.le,ht.2.le⟩ q) (by norm_num)

end RawBand
end Twisted.Schedule

import Twisted.JointSection
import Twisted.CompactFrames
import Twisted.CompactTaylor

/-! Compact families of sectional curvature lines in the four closed charts.
The frame vectors are fixed along each line. Their orthonormality is imposed
only at time zero for the background metric. -/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
open Filter Topology

def frameDomain (g : Tensor) : Set (Chart × Triple) :=
  {y | y.2 ∈ unitFrames g y.1}

variable {g inv h k : Tensor}

theorem isCompact_frameDomain (hg : IsMetric g inv) : IsCompact (frameDomain g) := by
  have he : frameDomain g = ⋃ c : Chart, (fun x => (c,x)) '' unitFrames g c := by
    ext ⟨c,x⟩
    simp [frameDomain]
  rw [he]
  exact isCompact_iUnion fun c => (hg.compact_unitFrames c).image (Continuous.prodMk_right c)

/-- Combine chartwise continuity statements on sets that vary with the chart.
In a neighborhood of each parameter the chart index is constant. -/
private theorem chartContinuousOn {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {chart : Y → Chart} {point : Y → E} (hc : Continuous chart) (hp : Continuous point)
    (D : Chart → Set E) (f : Chart → E → ℝ) (h : ∀ c, ContinuousOn (f c) (D c)) :
    ContinuousOn (fun y => f (chart y) (point y)) {y | point y ∈ D (chart y)} := by
  intro y hy
  let S := {x | point x ∈ D (chart x)}
  have hfix : ∀ᶠ x in 𝓝[S] y, chart x = chart y :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {chart y}).mem_nhds (Set.mem_singleton _)))
  have ht : Tendsto point (𝓝[S] y) (𝓝[D (chart y)] (point y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp.continuousAt.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [hfix, self_mem_nhdsWithin] with x hx hxs
    rw [← hx]
    exact hxs
  apply ((h (chart y) (point y) hy).tendsto.comp ht).congr'
  filter_upwards [hfix] with x hx
  simp only [Function.comp_apply, hx]

private theorem chartTimes {R : ℝ} (D : Chart → Set Triple) (f : Chart → Triple × ℝ → ℝ)
    (h : ∀ c, ContinuousOn (f c) (D c ×ˢ Set.Icc 0 R)) :
    ContinuousOn (fun z : (Chart × Triple) × ℝ => f z.1.1 (z.1.2,z.2))
      ({y : Chart × Triple | y.2 ∈ D y.1} ×ˢ Set.Icc 0 R) :=
  chartContinuousOn (continuous_fst.comp continuous_fst)
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    (fun c => D c ×ˢ Set.Icc 0 R) f h

private def chartLines {R : ℝ} (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hm : ∀ t ∈ Set.Icc 0 R, IsMetric (family g h k t) (inverseField (family g h k t)))
    (c : Chart) : Motion.CompactLines Triple R :=
  Motion.CompactLines.ofJoint (hg.compact_unitFrames c)
    (Function.uncurry (frameSection g h k c)) (by
      intro z hz
      exact frameSection_joint hg.variation hh hk c (hm z.2 hz.2)
        (unitFrames_independent hz.1) 3)

private def allLines {R : ℝ} (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hm : ∀ t ∈ Set.Icc 0 R, IsMetric (family g h k t) (inverseField (family g h k t))) :
    Motion.CompactLines (Chart × Triple) R where
  domain := frameDomain g
  compact := isCompact_frameDomain hg
  line := fun y => frameSection g h k y.1 y.2
  smooth := fun y hy => (chartLines hg hh hk hm y.1).smooth y.2 hy
  first := chartTimes (unitFrames g) (fun c z => deriv (frameSection g h k c z.1) z.2)
    (fun c => (chartLines hg hh hk hm c).first)
  third := chartTimes (unitFrames g)
    (fun c z => deriv (deriv (deriv (frameSection g h k c z.1))) z.2)
    (fun c => (chartLines hg hh hk hm c).third)

/-- One interval of regularity and a single compact parameter space for all
fixed background frames, with continuous constant and quadratic coefficients. -/
theorem IsMetric.fixedFrames (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k) :
    ∃ R : ℝ, 0 < R ∧ ∃ A : Motion.CompactLines (Chart × Triple) R,
      A.domain = frameDomain g ∧
      (∀ c x (hx : x ∈ unitFrames g c),
        A.line (c,x) = sectionalFamily g h k (unitFrame g c x hx)) ∧
      ContinuousOn (fun y => A.line y 0) A.domain ∧
      ContinuousOn (fun y => deriv (deriv (A.line y)) 0 / 2) A.domain := by
  obtain ⟨r,hr,hm⟩ := hg.open_family hh hk
  have hI (t : ℝ) (ht : t ∈ Set.Icc 0 (r/2)) :
      IsMetric (family g h k t) (inverseField (family g h k t)) :=
    hm t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (half_lt_self hr))
  refine ⟨r/2, half_pos hr, allLines hg hh hk hI, rfl, fun c x hx => rfl, ?_, ?_⟩
  · exact chartContinuousOn continuous_fst continuous_snd (unitFrames g)
      (fun c x => frameSection g h k c x 0)
      (fun c x hx => (frameSection_jet_zero hg hh hk c
        (q := x) (unitFrames_independent hx)).1.continuousWithinAt)
  · exact (chartContinuousOn continuous_fst continuous_snd (unitFrames g)
      (fun c x => deriv (deriv (frameSection g h k c x)) 0)
      (fun c x hx => (frameSection_jet_zero hg hh hk c
        (q := x) (unitFrames_independent hx)).2.2.continuousWithinAt)).div_const 2

end Twisted.Atlas
end

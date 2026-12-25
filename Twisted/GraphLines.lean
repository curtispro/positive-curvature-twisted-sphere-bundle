import Twisted.JointSection
import Twisted.CompactFrames
import Twisted.CompactTaylor

/-!
# A compact family containing the normalized graph lines

The parameters are an initial frame, two rescaled velocities, and the
fraction of the total speed due to the metric change. A positive lower
bound on the initial Gram determinant gives uniform independence for
all sufficiently short lines. The parameter space includes zero metric
speed and zero graph speed, so passage to their limits is harmless.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Motion
open Atlas Filter Topology

abbrev GraphParam := Triple × (X × X) × ℝ
abbrev GraphIndex := Chart × GraphParam

namespace GraphLines
variable {g inv h k : Tensor} {R : ℝ}

def area (g : Tensor) (c : Chart) (x : Triple) : ℝ :=
  areaSquared g c x.1 x.2.1 x.2.2

def initial (g : Tensor) (c : Chart) (M : ℝ) : Set Triple :=
  (Metric.closedBall (0 : X) 1 ×ˢ
    (Metric.closedBall (0 : X) M ×ˢ Metric.closedBall (0 : X) M)) ∩
    {x | 1 / 2 ≤ area g c x}

def domain (g : Tensor) (M : ℝ) (c : Chart) : Set GraphParam :=
  initial g c M ×ˢ ((Metric.closedBall (0 : X) M ×ˢ
    Metric.closedBall (0 : X) M) ×ˢ Set.Icc (0 : ℝ) 1)

theorem area_continuous (hg : IsMetric g inv) (c : Chart) : Continuous (area g c) := by
  have hu : Continuous (fun x : Triple => x.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun x : Triple => x.2.2) := continuous_snd.comp continuous_snd
  have hb : Continuous (fun x : Triple => coordinateForm g c x.1) :=
    (hg.coordinateForm_smooth c).continuous.comp continuous_fst
  unfold area areaSquared
  simp only [← coordinateForm_eval]
  exact (((hb.clm_apply hu).clm_apply hu).mul ((hb.clm_apply hv).clm_apply hv)).sub
    (((hb.clm_apply hu).clm_apply hv).pow 2)

theorem compact_domain (hg : IsMetric g inv) (M : ℝ) (c : Chart) :
    IsCompact (domain g M c) := by
  have hb := isCompact_closedBall (0 : X) M
  have hc := (isCompact_closedBall (0 : X) 1).prod (hb.prod hb)
  have hi : IsCompact (initial g c M) :=
    hc.inter_right (isClosed_le continuous_const (area_continuous hg c))
  exact hi.prod ((hb.prod hb).prod isCompact_Icc)

def moved (z : GraphParam × ℝ) : Triple :=
  (z.1.1.1, z.1.1.2.1 + z.2 • z.1.2.1.1, z.1.1.2.2 + z.2 • z.1.2.1.2)

def metricTime (z : GraphParam × ℝ) : ℝ := z.2 * z.1.2.2

theorem moved_smooth : ContDiff ℝ 3 moved := by
  unfold moved
  fun_prop

theorem metricTime_smooth : ContDiff ℝ 3 metricTime := by
  unfold metricTime
  fun_prop

theorem area_tube (hg : IsMetric g inv) (M : ℝ) (c : Chart) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ domain g M c, 0 < area g c (moved (y,t)) := by
  let W := {z : GraphParam × ℝ | 0 < area g c (moved z)}
  have ho : IsOpen W :=
    isOpen_lt continuous_const ((area_continuous hg c).comp moved_smooth.continuous)
  have hsub : domain g M c ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change t = 0 at ht
    subst t
    have he : moved (y,0) = y.1 := by simp [moved]
    change 0 < area g c (moved (y,0))
    rw [he]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hy.1.2
  obtain ⟨U,V,_,hV,hD,h0,h⟩ :=
    generalized_tube_lemma (compact_domain hg M c) isCompact_singleton ho hsub
  filter_upwards [hV.mem_nhds (h0 (Set.mem_singleton 0))] with t ht
  intro y hy
  exact h (show (y,t) ∈ U ×ˢ V from ⟨hD hy,ht⟩)

theorem independent_of_area {c : Chart} {x : Triple} (ha : 0 < area g c x) :
    ∃ i j : I4, x.2.1 i * x.2.2 j ≠ x.2.1 j * x.2.2 i := by
  rcases x with ⟨p,u,v⟩
  change 0 < areaSquared g c p u v at ha
  change ∃ i j : I4, u i * v j ≠ u j * v i
  by_contra! h
  have hu : ∃ i, u i ≠ 0 := by
    by_contra! h0
    have hz : u = 0 := funext h0
    simp [areaSquared,eval,hz] at ha
  obtain ⟨i,hi⟩ := hu
  have hv : v = (v i / u i) • u := by
    funext j
    change v j = v i / u i * u j
    apply mul_left_cancel₀ hi
    rw [h i j]
    field_simp
  rw [hv] at ha
  simp only [areaSquared, ← coordinateForm_eval, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at ha
  ring_nf at ha
  exact lt_irrefl _ ha


def Regular (g h k : Tensor) (M R : ℝ) : Prop :=
  ∀ (c : Chart) (z : GraphParam × ℝ), z ∈ domain g M c ×ˢ Set.Icc 0 R →
    IsMetric (family g h k (metricTime z)) (inverseField (family g h k (metricTime z))) ∧
      0 < area g c (moved z)

theorem radius (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ Regular g h k M R := by
  have ha : ∀ᶠ t : ℝ in 𝓝 0, ∀ c, ∀ y ∈ domain g M c, 0 < area g c (moved (y,t)) :=
    eventually_all.mpr (area_tube hg M)
  obtain ⟨a,ha',ha⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨r,hr,hm⟩ := hg.open_family hh hk
  refine ⟨min (a/2) (r/2), lt_min (half_pos ha') (half_pos hr), ?_⟩
  rintro c ⟨y,t⟩ ⟨hy,ht⟩
  have ht' : t ∈ Set.Icc 0 (min (a/2) (r/2)) := ht
  have hw : y.2.2 ∈ Set.Icc (0 : ℝ) 1 := hy.2.2
  constructor
  · apply hm
    change |t * y.2.2| < r
    rw [abs_of_nonneg (mul_nonneg ht'.1 hw.1)]
    exact (mul_le_of_le_one_right ht'.1 hw.2).trans_lt
      ((ht'.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr))
  · have hb : t ∈ Metric.ball (0 : ℝ) a := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact (ht'.2.trans (min_le_left _ _)).trans_lt (half_lt_self ha')
    exact ha hb c y hy

def chartLines (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    {M : ℝ} (hs : Regular g h k M R) (c : Chart) : CompactLines GraphParam R :=
  compactSectionalLines hg.variation hh hk c (compact_domain hg M c)
    metricTime (fun z => (moved z).1) (fun z => (moved z).2.1) (fun z => (moved z).2.2)
    (fun _ _ => metricTime_smooth.contDiffAt)
    (fun _ _ => moved_smooth.contDiffAt.fst)
    (fun _ _ => moved_smooth.contDiffAt.snd.fst)
    (fun _ _ => moved_smooth.contDiffAt.snd.snd)
    (fun z hz => (hs c z hz).1) (fun z hz => independent_of_area (hs c z hz).2)

section
variable {E : Type*} [TopologicalSpace E]

private theorem chart_continuous (D : Chart → Set E) (F : Chart → E × ℝ → ℝ)
    (h : ∀ c, ContinuousOn (F c) (D c ×ˢ Set.Icc 0 R)) :
    ContinuousOn (fun z : (Chart × E) × ℝ => F z.1.1 (z.1.2,z.2))
      ({y : Chart × E | y.2 ∈ D y.1} ×ˢ Set.Icc 0 R) := by
  let S := {y : Chart × E | y.2 ∈ D y.1} ×ˢ Set.Icc 0 R
  let π : (Chart × E) × ℝ → E × ℝ := fun z => (z.1.2,z.2)
  have hπ : Continuous π := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun z : (Chart × E) × ℝ => z.1.1) := continuous_fst.comp continuous_fst
  intro z hz
  have he : ∀ᶠ y in 𝓝[S] z, y.1.1 = z.1.1 :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {z.1.1}).mem_nhds (Set.mem_singleton _)))
  have ht : Tendsto π (𝓝[S] z) (𝓝[D z.1.1 ×ˢ Set.Icc 0 R] (π z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hπ.continuousAt.continuousWithinAt.tendsto,?_⟩
    filter_upwards [he, self_mem_nhdsWithin] with y hy hys
    rw [← hy]
    exact hys
  apply ((h z.1.1 (π z) hz).tendsto.comp ht).congr'
  filter_upwards [he] with y hy
  simp only [Function.comp_apply,π,hy]

/-- Combine the four compact families along the discrete chart index. -/
def overCharts (L : Chart → CompactLines E R) : CompactLines (Chart × E) R where
  domain := {y | y.2 ∈ (L y.1).domain}
  compact := by
    have he : {y : Chart × E | y.2 ∈ (L y.1).domain} =
        ⋃ c : Chart, (fun x => (c,x)) '' (L c).domain := by
      ext ⟨c,x⟩
      simp
    rw [he]
    exact isCompact_iUnion fun c => (L c).compact.image (Continuous.prodMk_right c)
  line := fun y => (L y.1).line y.2
  smooth := fun y hy => (L y.1).smooth y.2 hy
  first := chart_continuous (fun c => (L c).domain)
    (fun c z => deriv ((L c).line z.1) z.2) (fun c => (L c).first)
  third := chart_continuous (fun c => (L c).domain)
    (fun c z => deriv (deriv (deriv ((L c).line z.1))) z.2) (fun c => (L c).third)

end

variable {d : Data} {f : Frame} {s M : ℝ}

def normalized (p : GraphPath d f) (s : ℝ) : GraphParam :=
  ((f.point,(p.frame 0).u,(p.frame 0).v),
    ((p.r+s)⁻¹ • p.du, (p.r+s)⁻¹ • p.dv), s / (p.r+s))

private theorem velocity_mem {u : X} {r : ℝ} (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hs : 0 < s) (hu : ‖u‖ ≤ M * r) :
    (r+s)⁻¹ • u ∈ Metric.closedBall (0 : X) M := by
  have hp := add_pos_of_nonneg_of_pos hr hs
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div, div_le_iff₀ hp]
  exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.le) hM)

theorem normalized_mem (p : GraphPath d f) (hp : f.point ∈ Metric.closedBall (0 : X) 1)
    (hu : ‖(p.frame 0).u‖ ≤ M) (hv : ‖(p.frame 0).v‖ ≤ M)
    (hg : 1 / 2 ≤ gram g (p.frame 0)) (hdu : ‖p.du‖ ≤ M * p.r)
    (hdv : ‖p.dv‖ ≤ M * p.r) (hs : 0 < s) :
    normalized p s ∈ domain g M f.chart := by
  have hM := (norm_nonneg _).trans hu
  have hpos := add_pos_of_nonneg_of_pos p.nonneg hs
  have hu' : (p.frame 0).u ∈ Metric.closedBall (0 : X) M := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  have hv' : (p.frame 0).v ∈ Metric.closedBall (0 : X) M := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  exact ⟨⟨⟨hp,hu',hv'⟩,hg⟩, ⟨velocity_mem hM p.nonneg hs hdu,velocity_mem hM p.nonneg hs hdv⟩,
    (div_pos hs hpos).le, (div_le_one hpos).mpr (le_add_of_nonneg_left p.nonneg)⟩

private theorem displace_eq (u w : X) (r x : ℝ) :
    displace u w 0 + x • (r⁻¹ • w) = displace u w (x/r) := by
  simp only [displace,div_eq_mul_inv,smul_smul,sub_smul,zero_smul,one_smul]
  abel

theorem moved_normalized (p : GraphPath d f) (s x : ℝ) :
    moved (normalized p s,x) =
      (f.point,(p.frame (x/(p.r+s))).u,(p.frame (x/(p.r+s))).v) := by
  simp only [moved, normalized, GraphPath.frame, displace_eq]

theorem time_normalized (p : GraphPath d f) (s x : ℝ) :
    metricTime (normalized p s,x) = x / (p.r+s) * s := by
  change x * (s/(p.r+s)) = _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem graphLine_eq (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    (hs : Regular g h k M R) (p : GraphPath d f) (eg : d.g = g) (eh : d.h₁ = h)
    (s : ℝ) : graphLine p (familySectional d k) s =
      (chartLines hg hh hk hs f.chart).line (normalized p s) := by
  funext x
  let t := x/(p.r+s)
  change frameSection d.g d.h₁ k f.chart (f.point,(p.frame t).u,(p.frame t).v) (t*s) =
    frameSection g h k f.chart (moved (normalized p s,x)) (metricTime (normalized p s,x))
  rw [eg,eh,moved_normalized,time_normalized]

end GraphLines

/-- One compact family represents all normalized graph paths satisfying
the indicated initial bounds. There is no restriction on the ratio of
the positive metric speed to the nonnegative graph speed. -/
theorem graphControl {g inv h k : Tensor} (hg : IsMetric g inv)
    (hh : Variation h) (hk : Variation k) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∃ G : CompactLines GraphIndex R,
      ∀ {d : Data} {f : Frame} (p : GraphPath d f), d.g = g → d.h₁ = h →
        f.point ∈ Metric.closedBall (0 : X) 1 →
        ‖(p.frame 0).u‖ ≤ M → ‖(p.frame 0).v‖ ≤ M → 1 / 2 ≤ gram g (p.frame 0) →
        ‖p.du‖ ≤ M * p.r → ‖p.dv‖ ≤ M * p.r →
        ∀ s : ℝ, 0 < s → G.Represents (graphLine p (familySectional d k) s) := by
  obtain ⟨R,hR,hr⟩ := GraphLines.radius hg hh hk M
  refine ⟨R,hR,GraphLines.overCharts (GraphLines.chartLines hg hh hk hr),?_⟩
  intro d f p eg eh hp hu hv hgram hdu hdv s hs
  exact CompactLines.represents_of_eq (p := (f.chart,GraphLines.normalized p s))
    (GraphLines.normalized_mem p hp hu hv hgram hdu hdv hs)
    (GraphLines.graphLine_eq hg hh hk hr p eg eh s)


namespace GraphLines

/-- Move back from a metric unit frame by a pair of small displacements. -/
def back (z : Triple × (X × X)) : Triple :=
  (z.1.1, displace z.1.2.1 z.2.1 0, displace z.1.2.2 z.2.2 0)

private theorem back_tube {g inv : Tensor} (hg : IsMetric g inv) (c : Chart) :
    ∃ B : ℝ, ∀ᶠ z : X × X in 𝓝 0, ∀ x ∈ unitFrames g c,
      ‖(back (x,z)).2.1‖ ≤ B ∧ ‖(back (x,z)).2.2‖ ≤ B ∧
        1 / 2 ≤ area g c (back (x,z)) := by
  obtain ⟨B,_,hb⟩ := hg.bound_unit_vectors c
  let W := {y : Triple × (X × X) | ‖(back y).2.1‖ < B+1 ∧ ‖(back y).2.2‖ < B+1 ∧
    1 / 2 < area g c (back y)}
  have hc : Continuous back := by unfold back displace; fun_prop
  have ho : IsOpen W := by
    simp only [W,Set.setOf_and]
    exact (isOpen_lt hc.snd.fst.norm continuous_const).inter
      ((isOpen_lt hc.snd.snd.norm continuous_const).inter
        (isOpen_lt continuous_const ((area_continuous hg c).comp hc)))
  have hsub : unitFrames g c ×ˢ ({0} : Set (X × X)) ⊆ W := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change z = 0 at hz
    subst z
    have he : back (x,0) = x := by simp [back,displace]
    have hu := hb x.1 hx.1 x.2.1 hx.2.1
    have hv := hb x.1 hx.1 x.2.2 hx.2.2.1
    rw [Metric.mem_closedBall,dist_zero_right] at hu hv
    have ha : area g c x = 1 := gram_unitFrame g c x hx
    simp only [W,Set.mem_setOf_eq,he,ha]
    exact ⟨by linarith only [hu],by linarith only [hv],by norm_num⟩
  obtain ⟨U,V,_,hV,hD,h0,h⟩ :=
    generalized_tube_lemma (hg.compact_unitFrames c) isCompact_singleton ho hsub
  refine ⟨B+1,?_⟩
  filter_upwards [hV.mem_nhds (h0 (Set.mem_singleton 0))] with z hz
  intro x hx
  have hh := h (show (x,z) ∈ U ×ˢ V from ⟨hD hx,hz⟩)
  exact ⟨hh.1.le,hh.2.1.le,hh.2.2.le⟩

/-- For small graphs based at the compact unit-frame domain, the two
speed bounds alone imply the required initial bounds, with a possibly
larger common constant. -/
theorem initial_bounds {g inv : Tensor} (hg : IsMetric g inv) (M : ℝ) :
    ∃ N ρ : ℝ, M ≤ N ∧ 0 < ρ ∧ ∀ {d : Data} {c : Chart} {x : Triple}
      (hx : x ∈ unitFrames g c) (p : GraphPath d (unitFrame g c x hx)), p.r ≤ ρ →
      ‖p.du‖ ≤ M * p.r → ‖p.dv‖ ≤ M * p.r →
      ‖(p.frame 0).u‖ ≤ N ∧ ‖(p.frame 0).v‖ ≤ N ∧ 1 / 2 ≤ gram g (p.frame 0) := by
  choose B hB using back_tube hg
  obtain ⟨b,hb⟩ := (Set.finite_range B).bddAbove
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hB)
  let D := |M| + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨max M b, (r/2)/D,le_max_left _ _,div_pos (half_pos hr) hd,?_⟩
  intro d c x hx p hp hu hv
  have hs : M * p.r < r := by
    calc
      _ ≤ p.r * D := by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left ((le_abs_self M).trans
          (le_add_of_nonneg_right zero_le_one)) p.nonneg
      _ ≤ r/2 := (le_div_iff₀ hd).mp hp
      _ < r := half_lt_self hr
  have hz : (p.du,p.dv) ∈ Metric.ball (0 : X × X) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hu.trans_lt hs) (hv.trans_lt hs)
  obtain ⟨h₁,h₂,h₃⟩ := ht hz c x hx
  have hN : B c ≤ max M b := (hb (Set.mem_range_self c)).trans (le_max_right _ _)
  exact ⟨h₁.trans hN,h₂.trans hN,h₃⟩

end GraphLines
end Twisted.Motion
end

import Twisted.SmoothAverage

/-!
# Extending the cutoff source from the regular cylinder

Smoothness on the cylinder is a within-set condition. Radial projection
gives the extension near the unit sphere. Two cutoffs remove the singular
set of this projection and the ends of the cylinder.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
open Filter
open scoped Topology

namespace LabelExtension

def square (x : Atlas.X) : ℝ := ∑ i, x i ^ 2

def regularLabels : Set (ℝ × Atlas.X) := {p | regular p.1 ∧ square p.2 = 1}

def onLabel (v : FieldOnCylinder) (p : ℝ × Atlas.X) : ℝ :=
  if h : square p.2 = 1 then v p.1 ⟨p.2, h⟩ else 0

theorem onLabel_eq (v : FieldOnCylinder) (t : ℝ) (q : Label) :
    onLabel v (t,q.val) = v t q := by
  unfold onLabel
  rw [dif_pos (show square (t,q.val).2 = 1 from q.property)]

def project (p : ℝ × Atlas.X) : ℝ × Atlas.X :=
  (p.1, (Real.sqrt (square p.2))⁻¹ • p.2)

theorem project_eq (t : ℝ) (q : Label) : project (t,q.val) = (t,q.val) := by
  have hq : square q.val = 1 := q.property
  simp [project, hq]

theorem square_smooth (n : ℕ) : ContDiff ℝ n square := by
  exact ContDiff.sum (f := fun (i : Fin 4) (x : Atlas.X) => x i ^ 2)
    fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem project_smooth (n : ℕ) (p : ℝ × Atlas.X) (hp : 0 < square p.2) :
    ContDiffAt ℝ n project p := by
  have h : ContDiffAt ℝ n (fun y : ℝ × Atlas.X => square y.2) p :=
    ((square_smooth n).comp contDiff_snd).contDiffAt
  exact contDiffAt_fst.prodMk
    (((h.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul contDiffAt_snd)

theorem project_mem {p : ℝ × Atlas.X} (ht : regular p.1) (hp : 0 < square p.2) :
    project p ∈ regularLabels := by
  refine ⟨ht, ?_⟩
  change (∑ i, ((Real.sqrt (square p.2))⁻¹ • p.2 : Atlas.X) i ^ 2) = 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change (Real.sqrt (square p.2))⁻¹ ^ 2 * square p.2 = 1
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem project_nhds {p : ℝ × Atlas.X} (ht : regular p.1) (hp : 0 < square p.2) :
    project ⁻¹' regularLabels ∈ 𝓝 p := by
  have hs : Continuous (fun x : ℝ × Atlas.X => square x.2) :=
    (square_smooth 0).continuous.comp continuous_snd
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2),
    hs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with y hy hz
  exact project_mem hy hz

def shell : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

theorem shell_one : shell 1 = 1 :=
  shell.one_of_mem_closedBall (Metric.mem_closedBall_self shell.rIn_pos.le)

theorem shell_vanish {p : ℝ × Atlas.X} (hp : ¬ 0 < square p.2) :
    ∀ᶠ y : ℝ × Atlas.X in 𝓝 p, shell (square y.2) = 0 := by
  have hs : Continuous (fun x : ℝ × Atlas.X => square x.2) :=
    (square_smooth 0).continuous.comp continuous_snd
  have h : square p.2 < 1/2 := by linarith
  filter_upwards [hs.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with y hy
  change square y.2 < 1/2 at hy
  apply shell.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |square y.2 - 1|
  exact (by linarith : 1/2 ≤ -(square y.2 - 1)).trans (neg_le_abs _)

theorem cut_vanish {d : Data} (hc : CutoffData d) {p : ℝ × Atlas.X} (ht : ¬ regular p.1) :
    ∀ᶠ y : ℝ × Atlas.X in 𝓝 p, d.cut y.1 = 0 := by
  obtain ⟨a,ha,he⟩ := hc.vanish
  by_cases h : 0 < p.1
  · have hu : Real.pi-a < p.1 :=
      (sub_lt_self _ ha).trans_le (not_lt.mp (fun h' => ht ⟨h,h'⟩))
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu)] with y hy
    exact he y.1 (Or.inr hy)
  · have hl := (not_lt.mp h).trans_lt ha
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hl)] with y hy
    exact he y.1 (Or.inl hy)

end LabelExtension

open LabelExtension

/-- Only the values and smoothness on (0,π) × S³ are required. -/
def RegularSource (d : Data) : Prop :=
  ∀ n : ℕ, ContDiffOn ℝ n (onLabel d.Q₂) regularLabels

theorem RegularSource.trimmed {d : Data} (h : RegularSource d) (hc : CutoffData d) :
    SmoothTrimmed d := by
  let F (p : ℝ × Atlas.X) := d.cut p.1 * shell (square p.2) * onLabel d.Q₂ (project p)
  refine ⟨F, ?_, ?_⟩
  · intro n
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases ht : regular p.1
    · by_cases hp : 0 < square p.2
      · have hpr : ContDiffAt ℝ n (onLabel d.Q₂ ∘ project) p :=
          ((h n _ (project_mem ht hp)).comp p (project_smooth n p hp).contDiffWithinAt
            (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
        have hb : ContDiff ℝ n (fun x => shell (square x)) :=
          shell.contDiff.comp (square_smooth n)
        exact (((hc.smooth n).comp contDiff_fst).contDiffAt.mul
          (hb.comp contDiff_snd).contDiffAt).mul hpr
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [shell_vanish hp] with y hy
        simp only [F, hy, mul_zero, zero_mul]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [cut_vanish hc ht] with y hy
      simp only [F, hy, zero_mul]
  · intro t q
    have hq : square q.val = 1 := q.property
    simp only [F, project_eq, hq, shell_one, mul_one, onLabel_eq, Data.trimmed]

end Twisted
end

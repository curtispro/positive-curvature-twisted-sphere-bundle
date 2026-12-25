import FamAdaptive

/-! Radial shell extension of the signed normal shifts. This construction
is smooth at the origin and vanishes off a common compact ball. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real LabelExtension

variable {n : ℕ} {u : ℝ} {d : Data} (h : Setup n d u) (i : Side)

def ambient (t : ℝ) (x : Atlas.X) : ℝ :=
  shell (square x) * reprAngle h i (project (t+π/2,x))

theorem ambient_eq (t : ℝ) (q : Label) : ambient h i t q.val = shift h i t q := by
  rw [ambient,project_eq,show square q.val = 1 from q.property,shell_one,one_mul,
    reprAngle,onLabel_eq,add_sub_cancel_right]

theorem ambient_inv (t s : ℝ) (q : Label) :
    ambient h i t (d.b.φ s q).val = ambient h i t q.val := by
  rw [ambient_eq,ambient_eq,fixed]

theorem ambient_zero : ambient h i 0 = 0 := by
  funext x
  simp [ambient,reprAngle,project,onLabel,shift,initial]

theorem ambient_joint_at {t : ℝ} (ht : |t| < 1) (x : Atlas.X) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry (ambient h i)) (t,x) := by
  let p := (t+π/2,x)
  have hu : regular p.1 := by
    change 0 < t+π/2 ∧ t+π/2 < π
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2,Real.pi_gt_three]
  by_cases hx : 0 < square x
  · have he := ((smooth_repr h i k _ (project_mem (p := p) hu hx)).comp p
      (project_smooth k p hx).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds hu hx)
    have hf : ContDiff ℝ k (fun z : ℝ × Atlas.X => shell (square z.2)) :=
      (shell.contDiff.comp (square_smooth k)).comp contDiff_snd
    exact hf.contDiffAt.mul
      (he.comp (t,x) (f := fun z : ℝ × Atlas.X => (z.1+π/2,z.2)) (by fun_prop))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [shell_vanish (p := (t,x)) hx] with y hy
    change shell (square y.2) * reprAngle h i (project (y.1+π/2,y.2)) = 0
    rw [hy,zero_mul]

theorem ambient_joint (x : Atlas.X) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry (ambient h i)) (0,x) :=
  ambient_joint_at h i (by norm_num) x k

theorem ambient_smooth {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    ContDiff ℝ k (ambient h i t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (ambient_joint_at h i ht x k).comp x (f := fun y => (t,y))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem ambient_out (t : ℝ) (x : Atlas.X) (hx : x ∉ Metric.closedBall (0 : Atlas.X) 2) :
    ambient h i t x = 0 := by
  have hs : 4 < square x := by
    by_contra! hle
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    intro j
    rw [Real.norm_eq_abs]
    have hj : x j ^ 2 ≤ square x :=
      Finset.single_le_sum (f := fun j : Fin 4 => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j)
    nlinarith [sq_abs (x j)]
  have hz : shell (square x) = 0 := by
    apply shell.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/2 ≤ |square x - 1|
    exact (by linarith : 1/2 ≤ square x - 1).trans (le_abs_self _)
  rw [ambient,hz,zero_mul]

theorem ambient_compact (t : ℝ) : HasCompactSupport (ambient h i t) := by
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Atlas.X) 2)
    (fun x hx => ambient_out h i t x hx)

end Twisted.Schedule.Spin.Normal

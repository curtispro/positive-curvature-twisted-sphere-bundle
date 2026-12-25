import FamBudgetSmooth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Schedule
open BandRealization Filter Topology

def active (δ m : ℝ) : Prop := δ/2 ≤ |m| ∧ |m| ≤ 1-δ/2

theorem inactive {δ m : ℝ} (hd : 0 < δ) (hm : ¬active δ m) :
    cutoff δ |m| = 0 := by
  by_cases h : |m| < δ/2
  · exact cutoff_left hd h.le
  · exact cutoff_right hd (le_of_not_ge (fun hu => hm ⟨le_of_not_gt h,hu⟩))

inductive Signal where
  | left | right | transfer

namespace Signal

def formula (j : Signal) (f : Band.Frame) (ε x y : ℝ) : ℝ :=
  match j with
  | .left => Band.leftValue f x y ε
  | .right => Band.rightValue f x y ε
  | .transfer => Band.transfer f x y ε

def observe (j : Signal) (v : Angular) : ℝ := j.formula v.frame v.ε v.x v.y

def field (j : Signal) (a : Choice) (δ m X Y : ℝ) : ℝ :=
  j.formula (a.orient m) a.ε (cutoff δ |m| * X) (cutoff δ |m| * Y)

theorem zero (j : Signal) (f : Band.Frame) (ε : ℝ) : j.formula f ε 0 0 = 0 := by
  cases j <;> simp [formula,Band.leftValue,Band.rightValue,Band.transfer,
    Band.turn,Band.p,Band.q,Band.dp,Band.dq]

theorem vanish (j : Signal) (a : Choice) {δ m : ℝ} (hd : 0 < δ)
    (hm : ¬active δ m) (X Y : ℝ) : j.field a δ m X Y = 0 := by
  rw [field,inactive hd hm,zero_mul,zero_mul,zero]

theorem smooth {n : ℕ} {p : ℝ × ℝ × ℝ} {X Y : ℝ × ℝ × ℝ → ℝ}
    (j : Signal) (f : Band.Frame) (ε : ℝ)
    (hx : ContDiffAt ℝ n X p) (hy : ContDiffAt ℝ n Y p) :
    ContDiffAt ℝ n (fun z => j.formula f ε (X z) (Y z)) p := by
  cases j <;> simp only [formula,Band.leftValue,Band.rightValue,Band.transfer,
    Band.turn,Band.p,Band.q,Band.dp,Band.dq] <;> fun_prop

theorem smooth_coordinates (a : Choice) (j : Signal) {δ : ℝ} (hd : 0 < δ)
    (ω : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ × ℝ => j.observe (a.angular δ z.1 (ω*z.2.1))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  change ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ =>
    j.field a δ u.1 (Real.cos (ω*u.2.1)) (Real.sin (ω*u.2.1))) z
  by_cases hn : z.1 ≠ 0
  · have hm : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => u.1) z := contDiffAt_fst
    have ht : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => ω*u.2.1) z := by fun_prop
    have hc : ContDiffAt ℝ n (fun u : ℝ × ℝ × ℝ => cutoff δ |u.1|) z :=
      ((contDiff_infty.mp (cutoff_smooth δ) n).contDiffAt).comp z (hm.abs hn)
    apply (j.smooth (a.orient z.1) a.ε (hc.mul ht.cos) (hc.mul ht.sin)).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hn with h | h
    · filter_upwards [hm.continuousAt.eventually (gt_mem_nhds h)] with u hu
      have h' : u.1 < 0 := hu
      simp [field,Choice.orient,h,h']
    · filter_upwards [hm.continuousAt.eventually (lt_mem_nhds h)] with u hu
      have h' : 0 < u.1 := hu
      simp [field,Choice.orient,not_lt.mpr h.le,not_lt.mpr h'.le]
  · have hc : ContinuousAt (fun u : ℝ × ℝ × ℝ => |u.1|) z := continuous_fst.continuousAt.abs
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hl : |z.1| < δ/2 := by rw [not_ne_iff.mp hn,abs_zero]; exact half_pos hd
    filter_upwards [hc.eventually (gt_mem_nhds hl)] with u hu
    exact j.vanish a hd (fun h => not_lt.mpr h.1 hu) _ _

end Signal
end Twisted.Schedule

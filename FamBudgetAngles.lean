import FamBudgetUniform

/-! Smooth signed angle changes with a taper independent of the angular
amplitude. The small parameter is to be selected after the frequency. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real BandRealization

def edge (u ρ : ℝ) := (u+ρ/2)/2
def taper (u ρ a : ℝ) :=
  Real.smoothTransition ((a-edge u ρ)/(ρ/2-edge u ρ)) *
  Real.smoothTransition ((1-a-edge u ρ)/(ρ/2-edge u ρ))

theorem taper_smooth (u ρ : ℝ) (k : ℕ) : ContDiff ℝ k (taper u ρ) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))

variable {u ρ : ℝ}

theorem taper_one (h : u < ρ/2) {m : ℝ} (hm : active ρ m) :
    taper u ρ |m| = 1 := by
  have hd : 0 < ρ/2-edge u ρ := by unfold edge; linarith
  rw [taper,Real.smoothTransition.one_of_one_le
    ((one_le_div hd).mpr (by linarith [hm.1] : ρ/2-edge u ρ ≤ |m|-edge u ρ)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (by linarith [hm.2] : ρ/2-edge u ρ ≤ 1-|m|-edge u ρ)),one_mul]

def support (u ρ m : ℝ) := edge u ρ ≤ |m| ∧ |m| ≤ 1-edge u ρ

theorem taper_zero (h : u < ρ/2) {m : ℝ} (hm : ¬support u ρ m) :
    taper u ρ |m| = 0 := by
  have hd : 0 < ρ/2-edge u ρ := by unfold edge; linarith
  by_cases hl : |m| < edge u ρ
  · rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) hd.le),zero_mul]
  · have hx : 1-edge u ρ < |m| := lt_of_not_ge (fun hr => hm ⟨le_of_not_gt hl,hr⟩)
    rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : 1-|m|-edge u ρ ≤ 0) hd.le),mul_zero]

theorem support_zone (hu : 0 < u) (h : u < ρ/2) {m : ℝ} (hm : support u ρ m) :
    m ∈ zone (u^2) := by
  unfold support edge at hm
  exact ⟨by nlinarith [hm.1,sq_abs m],by linarith [hm.2]⟩

def argument (i : Side) (u ρ t m ζ : ℝ) :=
  let x := cutoff ρ |m| * Real.cos ζ
  let y := cutoff ρ |m| * Real.sin ζ
  let s := if m < 0 then -(t/8) else t/8
  let c := Real.sqrt (1-(t/8)^2)
  let k := 4*c*s
  let v := taper u ρ |m| * Real.arcsin s
  match i with
  | .minus => -(3*v) + (t/2) * (-(s-k*c)*x + (c-k*s)*y)
  | .plus => v + (t/2) * ((s+k*c)*x + (-c-k*s)*y)

theorem argument_zero (hu : 0 < u) (h : u < ρ/2) {m : ℝ} (hm : ¬support u ρ m)
    (i : Side) (t ζ : ℝ) : argument i u ρ t m ζ = 0 := by
  have hi : ¬active ρ m := fun ha => hm (by
    unfold support edge; constructor <;> linarith [ha.1,ha.2])
  cases i <;> simp [argument,taper_zero h hm,inactive (by linarith) hi]

theorem initial (i : Side) (u ρ m ζ : ℝ) : argument i u ρ 0 m ζ = 0 := by
  cases i <;> simp [argument]

theorem arg_smooth {z : ℝ × Coord} (hz : z.2.1 ≠ 0) (ht : |z.1| < 2)
    (i : Side) (u ρ ω : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun y : ℝ × Coord =>
      argument i u ρ y.1 y.2.1 (ω*y.2.2.1)) z := by
  let m : ℝ × Coord → ℝ := fun y => y.2.1
  let t : ℝ × Coord → ℝ := Prod.fst
  let s := fun y => if m y < 0 then -(t y/8) else t y/8
  let a := fun y : ℝ × Coord => ω*y.2.2.1
  have hm : ContDiffAt ℝ n m z := contDiffAt_snd.fst
  have hT : ContDiffAt ℝ n t z := contDiffAt_fst
  have hA : ContDiffAt ℝ n a z := contDiffAt_const.mul contDiffAt_snd.snd.fst
  have hs : ContDiffAt ℝ n s z := by
    rcases lt_or_gt_of_ne hz with h|h
    · apply (hT.div_const 8).neg.congr_of_eventuallyEq
      filter_upwards [hm.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact if_pos hy
    · apply (hT.div_const 8).congr_of_eventuallyEq
      filter_upwards [hm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact if_neg (not_lt.mpr (le_of_lt hy))
  have he : -1 < s z ∧ s z < 1 := by
    unfold s t
    split <;> constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hv := ((taper_smooth u ρ n).contDiffAt.comp z (hm.abs hz)).mul
    ((Real.contDiffAt_arcsin he.1.ne' he.2.ne).comp z hs)
  have hc : ContDiffAt ℝ n (fun y => Real.sqrt (1-(t y/8)^2)) z := by
    refine (contDiffAt_const.sub ((hT.div_const 8).pow 2)).sqrt ?_
    change 1-(z.1/8)^2 ≠ 0
    nlinarith [sq_abs z.1,abs_nonneg z.1]
  have hk := ((contDiffAt_const (c := (4:ℝ))).mul hc).mul hs
  have hr := ((contDiff_infty.mp (cutoff_smooth ρ) n).contDiffAt).comp z (hm.abs hz)
  have hx := hr.mul hA.cos
  have hy := hr.mul hA.sin
  cases i with
  | minus =>
    exact ((contDiffAt_const (c := (3:ℝ))).mul hv).neg.add
      ((hT.div_const 2).mul (((hs.sub (hk.mul hc)).neg.mul hx).add
        ((hc.sub (hk.mul hs)).mul hy)))
  | plus =>
    exact hv.add ((hT.div_const 2).mul
      (((hs.add (hk.mul hc)).mul hx).add ((hc.neg.sub (hk.mul hs)).mul hy)))

variable {n : ℕ} {d : Data} (h : Setup n d u)

def shift (i : Side) (t : ℝ) (q : Label) : ℝ :=
  argument i u d.δ t (d.b.clairaut q) (h.chart.phase q)

theorem shift_chart (i : Side) (t : ℝ) {z : Coord} (hz : z.1 ∈ h.chart.W) :
    shift h i t (h.chart.project z) =
      argument i u d.δ t z.1 (order n/2 * z.2.1) := by
  let c := h.chart
  have hc := c.level z hz
  have hw : d.b.clairaut (c.project z) ∈ c.W := by rw [hc]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hw
  obtain ⟨v,⟨_,hk,hs⟩,he,_⟩ := c.deck z _ hz hu hp.symm
  change argument i u d.δ t (d.b.clairaut (c.project z))
    (order n/2 * (c.pick (c.project z)).2.1) = _
  rw [hc,he]
  simp [argument,mul_add,Real.cos_add,Real.sin_add,hk,hs]

theorem fixed (i : Side) (t s : ℝ) (q : Label) :
    shift h i t (d.b.φ s q) = shift h i t q := by
  by_cases hq : d.b.clairaut q ∈ h.chart.W
  · obtain ⟨hz,he⟩ := h.chart.pick_spec hq
    have h' : (h.chart.pick q + (0,0,s) : Coord).1 ∈ h.chart.W := by simpa using hz
    conv_lhs => rw [← he,← h.chart.spin _ hz,shift_chart h i t h']
    conv_rhs => rw [← he,shift_chart h i t hz]
    simp
  · have hn : ¬support u d.δ (d.b.clairaut q) := fun hs =>
      hq (support_zone h.positive h.small hs)
    rw [shift,shift,d.b.conserved,argument_zero h.positive h.small hn,
      argument_zero h.positive h.small hn]

end Twisted.Schedule.Spin.Normal

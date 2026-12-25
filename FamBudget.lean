import Section4

/-! Smooth band cutoff, oriented angular modes and quantitative parameters for section 12. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Twisted.Schedule
open BandRealization Filter Topology
open scoped ContDiff

structure Choice where
  f : Band.Frame
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1/2

def reverse (f : Band.Frame) : Band.Frame :=
  ⟨f.c, -f.s, -f.k, by simpa using f.circle, by rw [mul_neg,f.align],
    by simpa using f.small, neg_ne_zero.mpr f.nz⟩

theorem reverse_margin (f : Band.Frame) (ε : ℝ) :
    Band.margin (reverse f) ε = Band.margin f ε := by
  simp [Band.margin, Band.gap, reverse]

def cutoff (δ m : ℝ) : ℝ :=
  Real.smoothTransition ((2*m-δ)/δ) * Real.smoothTransition ((2*(1-m)-δ)/δ)

theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) := by
  exact (Real.smoothTransition.contDiff.comp
    (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).sub contDiff_const |>.div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)).sub contDiff_const |>.div_const δ))

theorem cutoff_nonneg (δ m : ℝ) : 0 ≤ cutoff δ m :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem cutoff_le (δ m : ℝ) : cutoff δ m ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem cutoff_left {δ m : ℝ} (hd : 0 < δ) (h : m ≤ δ/2) : cutoff δ m = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 2*m-δ ≤ 0) hd.le),zero_mul]
theorem cutoff_right {δ m : ℝ} (hd : 0 < δ) (h : 1-δ/2 ≤ m) : cutoff δ m = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 2*(1-m)-δ ≤ 0) hd.le),mul_zero]
theorem cutoff_middle {δ m : ℝ} (hd : 0 < δ) (hl : δ ≤ m) (hr : m ≤ 1-δ) :
    cutoff δ m = 1 := by
  rw [cutoff,Real.smoothTransition.one_of_one_le
    ((one_le_div hd).mpr (by linarith : δ ≤ 2*m-δ)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (by linarith : δ ≤ 2*(1-m)-δ)),one_mul]

namespace Choice
variable (a : Choice)

def orient (m : ℝ) : Band.Frame := if m < 0 then reverse a.f else a.f

def angular (δ m ζ : ℝ) : Angular :=
  ⟨a.orient m,cutoff δ |m| * Real.cos ζ,cutoff δ |m| * Real.sin ζ,a.ε,0,0,
    by rw [Band.amplitude]
       nlinarith [cutoff_nonneg δ |m|, cutoff_le δ |m|],a.pos,a.small⟩

def angles (δ : ℝ) (b : Cylinder) (ζ : Label → ℝ) (q : Label) : Angular :=
  a.angular δ (b.clairaut q) (ζ q)

theorem angular_size (δ m ζ : ℝ) :
    (a.angular δ m ζ).size = (cutoff δ |m|)^2 := Band.amplitude _ _

theorem middle (d : Data) (ζ : Label → ℝ) (q : Label) (h : d.middle q) :
    (a.angles d.δ d.b ζ q).size = 1 := by
  rw [angles, angular_size, cutoff_middle d.δpos h.1 h.2, one_pow]

def gain : ℝ := Band.margin a.f a.ε / 2

theorem gain_pos : 0 < a.gain := half_pos (Band.margin_pos a.f a.pos)

theorem uniform_gain (δ : ℝ) (b : Cylinder) (ζ : Label → ℝ) (q : Label) :
    a.gain = Band.margin (a.angles δ b ζ q).frame (a.angles δ b ζ q).ε / 2 := by
  simp only [gain,angles,angular,orient]
  split <;> simp [reverse_margin]

end Choice
end Twisted.Schedule

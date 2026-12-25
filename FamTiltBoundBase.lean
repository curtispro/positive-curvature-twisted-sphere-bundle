import FamLeafCoefficients

/-! The comparison quadratic form for the tilted collars in Draft IV. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

def reference (x χ d e : ℝ) : Blocks :=
  ⟨4,3,37/16,a χ*x^2,b χ d*x^2,r χ d e*x^2,a₃ χ d*x^2⟩

theorem expansion (h : Cutoff χ d e) (hx : 0 < x) :
    Expansion χ d e 0 x (reference x χ d e) := by
  refine ⟨h,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> norm_num [reference,hx.ne']

theorem round_margin (h : Cutoff χ d e) (x : ℝ) (v : Vec) :
    1/52 * mass x (W χ d e) v ≤ (reference x χ d e).value v := by
  have hp : 1/52 * ((v 1)^2+1*(v 0)^2) ≤ form 4 3 (37/16) (v 1) (v 0) :=
    form_lower zero_le_one (by norm_num) (by norm_num [det]) _ _
  have ha : a χ ≤ 5/4 := by unfold a; linarith only [h.upper]
  have hr : r χ d e ≤ 12/32 * W χ d e := by
    unfold r W
    linarith only [h.increasing,le_abs_self e,abs_nonneg e]
  have hd : 1/52 * (a χ * W χ d e + r χ d e) ≤ det (a χ) (b χ d) (r χ d e) := by
    refine le_trans ?_ (h.lower_weight.trans h.leading_det)
    linarith only [hr,mul_le_mul_of_nonneg_right ha h.weight_nonneg]
  have hm := form_lower h.weight_nonneg (by unfold a; linarith only [h.nonneg] : 1/52 < a χ)
    hd (v 2) (v 4)
  have ht : 1/52 ≤ a₃ χ d := by unfold a₃; linarith only [h.upper,h.increasing]
  unfold reference Blocks.value mass
  simp only [form] at hp hm ⊢
  linarith only [hp,mul_le_mul_of_nonneg_left hm (sq_nonneg x),
    mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg x) (sq_nonneg (v 3)))]

/-- U and V are the derivatives of the base curvature. k and l are
the first two derivatives of the direction angle in physical azimuth. -/
structure Near (η K U V k l : ℝ) : Prop where
  small : η ≤ 1
  base : |K - 4| ≤ η
  du : |U| ≤ η
  dv : |V| ≤ η
  speed : |k - 2| ≤ η
  acc : |l| ≤ η

theorem coupling (h : Cutoff χ d e) (hw : 0 < W χ d e) :
    |(3*χ+d)/Real.sqrt (W χ d e)| ≤ 6 := by
  have hs := Real.sqrt_pos.mpr hw
  rw [abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg (by norm_num)
    h.nonneg) h.increasing) hs.le),div_le_iff₀ hs]
  have hs' : Real.sqrt (W χ d e) ≤ 2 := by
    nlinarith only [Real.sq_sqrt hw.le,h.bounded]
  have H : 3*χ+d ≤ 3*W χ d e := by unfold W; linarith only [h.increasing,abs_nonneg e]
  nlinarith only [H,hs,hs',Real.sq_sqrt hw.le]

theorem square_shift {a b : ℝ} (hb : 0 ≤ b) (he : η ≤ 1) (h : |a-b| ≤ η) :
    |a^2-b^2| ≤ (2*b+1)*η := by
  rw [sq_sub_sq,abs_mul]
  have hh : |a+b| ≤ 2*b+1 := by
    rw [abs_le]; constructor <;> linarith only [hb,he,(abs_le.mp h).1,(abs_le.mp h).2]
  exact mul_le_mul hh h (abs_nonneg _) (by positivity)

end Twisted.TiltBound
end

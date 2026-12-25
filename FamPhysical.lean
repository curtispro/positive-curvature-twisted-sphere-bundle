import FamTurning
import FamTiltNormal
import FamTiltSmall
import FamTiltInverse
import FamTiltFamily

/-! Smooth global invertibility for the two actual signed angular changes.
The quantifier in the smallness condition is inside the frequency choice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Schedule.Spin.Normal
open Filter Topology Glide Turning
open scoped ContDiff
variable {n : ℕ} {u ρ : ℝ} {d : Data}

theorem angular_change (h : Setup n d u) (i : Side) :
    ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (TiltFamily (ambient h i t)) := by
  let f := ambient h i
  have hd := Tilt.derivative_small (action f) (Turning.initial f (ambient_zero h i))
    (Turning.joint f (ambient_joint h i)) compact (outside f (ambient_out h i))
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), |t| < 1 :=
    (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hd,hp] with t ht h₁
  have hs := ambient_smooth h i h₁
  obtain ⟨G,hG,hG',hg⟩ := tilt_inverse (Turning.smooth f hs) ht
  exact ⟨TiltFamily.ofInverse (l := f t) (c := cut)
    (fun _ => (contDiff_infty.mpr hs).contDiffAt) cut_smooth cut_eq G hG hG' hg⟩

def Both (h : Setup n d u) (t : ℝ) : Prop :=
  ∀ i, Nonempty (TiltFamily (ambient h i t))

theorem changes (h : Setup n d u) : ∀ᶠ t in 𝓝 (0:ℝ), Both h t := by
  filter_upwards [angular_change h .minus,angular_change h .plus] with t hm hp i
  cases i
  · exact hm
  · exact hp

end Twisted.Schedule.Spin.Normal
end

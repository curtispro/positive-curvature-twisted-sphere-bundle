import FamMixTensor

/-! A joint angular family and first variation. No curvature or moment
hypothesis is used for its smoothness, kernel equation or end germs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Schedule.Spin
open Glide Weighted Filter Topology Hopf LabelExtension

variable {u ρ B : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P}

namespace Adaptive.Active
variable (e : Y.Active) (n : ℕ)

def rot (i : Side) : TiltFamily ((Y.x n).normShift i (Y.τ n)) :=
  Classical.choice (e n i)

theorem bound (Y : Adaptive u ρ B P) (n : ℕ) : |Y.τ n| < 1 :=
  by rw [abs_of_pos (Y.pos n)]; exact (lt_min_iff.mp (Y.small n).1).1

def A := (Y.x n).tiltAtlas (e.rot n .minus) (e.rot n .plus)

theorem diffeo : AngularCharts.SmoothForward (e.A n) ∧ AngularCharts.SmoothInverse (e.A n) :=
  (Y.x n).tiltAtlas_smooth (e.rot n .minus) (e.rot n .plus)

def chart : Cylinder := (Y.x n).tiltCylinder (e.rot n .minus) (e.rot n .plus)

def first : Atlas.Tensor :=
  (Y.x n).tiltFirst (bound Y n) (e.rot n .minus) (e.rot n .plus) +
    Mix.extra (u^2) (amplitude n) (e.A n)

theorem variation : Atlas.Variation (e.first n) := by
  have h := (Y.x n).tilt_variation (bound Y n) (e.rot n .minus) (e.rot n .plus)
  have k := Mix.extra_variation (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).2
  exact ⟨fun c i j l => (h.smooth c i j l).add (k.smooth c i j l),
    fun c x i j => congrArg₂ (· + ·) (h.symmetry c x i j) (k.symmetry c x i j),
    Kernel9.compatible_add h.transition k.transition⟩

theorem kernel (t : ℝ) (q : Label) (ht : regular t) :
    (e.chart n).lin (e.first n) t q = 0 := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
  exact (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).kernel t q ht

theorem core (c : Atlas.Chart) (w : Atlas.X) (hw : Atlas.w w = 0) :
    ∀ᶠ y in 𝓝 w, ∀ i j, e.first n c y i j =
      Glide.Lift.tangential (u^2) (amplitude n) c y i j := by
  filter_upwards [(Y.x n).tilt_core (bound Y n) (e.rot n .minus) (e.rot n .plus) c w hw,
    Mix.core_zero (e.A n) (Mix.supported (u^2) (amplitude n)) c w hw] with y h k i j
  simp only [first,Pi.add_apply,Mix.extra,h i j,k i j,add_zero]

end Adaptive.Active

theorem chosen :
    ∃ ρ u : ℝ, EndMargin Geo.base ρ ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < u ∧ u < ρ/2 ∧
      ∀ B : ℝ, ∃ (Y : Adaptive u ρ B (fun _ _ => True)) (e : Y.Active),
        ∀ n, Atlas.Variation (e.first n) ∧
          (∀ t q, regular t → (e.chart n).lin (e.first n) t q = 0) ∧
          ∀ c w, Atlas.w w = 0 → ∀ᶠ y in 𝓝 w, ∀ i j, e.first n c y i j =
            Glide.Lift.tangential (u^2) (amplitude n) c y i j := by
  obtain ⟨ρ,u,hm,hρ,hs,hu,hd,h⟩ := physical_selection
  refine ⟨ρ,u,hm,hρ,hs,hu,hd,fun B => ?_⟩
  obtain ⟨Y,e⟩ := h B (fun _ _ => True) (fun _ => Eventually.of_forall fun _ _ => trivial)
  exact ⟨Y,e,fun n => ⟨e.variation n,e.kernel n,e.core n⟩⟩

end Twisted.Schedule.Spin
end

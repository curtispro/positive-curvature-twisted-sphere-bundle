import FamCollarBlocks

/-! The scaled estimate on the entire punctured reference collar, uniformly
in the width and with the cutoff extended smoothly to the singular core.
The connection and horizontal perturbation estimate is stated separately. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.FamCollar
open Filter Topology PolarCalculation ScaledBlocks
open scoped ContDiff
open Twisted.Profile (dot)
open RadialBlock (collar)

def χ (ε r : ℝ) := Profile.extend Profile.psi ε r
def weight (ε r x : ℝ) :=
  W (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x)
def blocks (ε r : ℝ) := actual (χ ε r)

variable {x ε r : ℝ}

theorem χ_smooth (hε : 0 < ε) (hr : 0 < r) : ContDiff ℝ ∞ (χ ε r) :=
  Profile.psi_admissible.extend_smooth hε hr

theorem χ_pos (ε r : ℝ) (hx : 0 < x) : 0 < χ ε r x := by
  rw [χ,Profile.extend_pos _ _ _ hx]
  exact Real.exp_pos _

theorem dot_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    dot f =ᶠ[𝓝 x] dot g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y he
  change f =ᶠ[𝓝 y] g at he
  rw [dot,dot,he.deriv_eq]

theorem χ_cutoff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r x, 0 < r → 0 < x →
      Cutoff (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x) := by
  obtain ⟨ε₀,h₀,h⟩ := Profile.cutoff
  refine ⟨ε₀,h₀,?_⟩
  intro ε hε hε' r x hr hx
  have he : χ ε r =ᶠ[𝓝 x] Background.flatten Profile.psi ε r := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using Profile.extend_pos _ _ _ hy
  rw [he.eq_of_nhds,(dot_congr he).eq_of_nhds,(dot_congr (dot_congr he)).eq_of_nhds]
  exact h ε hε hε' r x hr hx

theorem χ_one (hε : 0 < ε) (hr : 0 < r) (hx : r ≤ x) : χ ε r x = 1 :=
  (Profile.extend_pos _ _ _ (hr.trans_le hx)).trans
    (Profile.psi_admissible.flatten_one hε.le hr hx)

theorem f_matches (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r ≤ x) :
    f (χ ε r) x = f₂ x := by
  rw [f,collar,χ_one hε hr hrx,mul_one,RadialBlock.deficit,← f₂_orbit hx,
    Real.sqrt_sq (f₂_pos hx).le]

/-- The changed noncollapsing orbit length is one at the core. -/
theorem f_core (ε r : ℝ) : f (χ ε r) 0 = 1 := by simp [f,collar,RadialBlock.deficit]

theorem uniform_expansion :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ ρ →
        Expansion (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x)
          (1/256) x (blocks ε r x) := by
  obtain ⟨ε₀,h₀,hc⟩ := χ_cutoff
  obtain ⟨η,hη,hp⟩ := ScaledBlocks.Profile.uniform_profile
  obtain ⟨ρ,hρ,hv⟩ := variables_uniform hη
  refine ⟨ε₀,min ρ 1,h₀,by positivity,min_le_right _ _,?_⟩
  intro ε hε hε' r hr x hx hx'
  obtain ⟨hxρ,hx₁⟩ := le_min_iff.mp hx'
  have h := hc ε hε hε' r x hr hx
  have hu : 0 < collar (χ ε r) x :=
    lt_of_lt_of_le (by norm_num) (RadialBlock.collar_lower hx.le hx₁ h.upper)
  have hreg : regular x := ⟨hx, hx₁.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hs := χ_smooth hε hr
  have hd : ∀ y, 0 < y → DifferentiableAt ℝ (χ ε r) y :=
    fun y _ => hs.differentiable (by simp) y
  have hdot : DifferentiableAt ℝ (dot (χ ε r)) x :=
    differentiableAt_id.mul ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) x)
  rw [blocks,actual_eq hreg hu hd hdot (h.weight_pos (χ_pos ε r hx))]
  exact hp hx (χ_pos ε r hx) h (hv x hx hxρ _ h.nonneg h.upper)

/-- Uniform in both parameters. The nonzero-vector assertion is for the
five-dimensional complement in the adjusted reference curvature formula. -/
theorem reference_collar :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r, 0 < r → ∀ x, 0 < x → x ≤ ρ →
      let β := blocks ε r x
      let w := weight ε r x
      0 < w ∧ x^4 * w / 64 ≤ det β.A₂ β.B₂ β.R₂ ∧
      (∀ ξ, 1 / 256 * mass x w ξ ≤ β.value ξ) ∧
      (∀ ξ, ξ ≠ 0 → 0 < β.value ξ) ∧
      ∀ P H : Mat, Errors x w P H →
        (∀ ξ, 1 / 512 * mass x w ξ ≤ β.value ξ + perturbation (P + H) ξ) ∧
        ∀ ξ, ξ ≠ 0 → 0 < β.value ξ + perturbation (P + H) ξ := by
  obtain ⟨ε₀,ρ,h₀,hρ,h₁,he⟩ := uniform_expansion
  refine ⟨ε₀,ρ,h₀,hρ,?_⟩
  intro ε hε hε' r hr x hx hx'
  have h := he ε hε hε' r hr x hx hx'
  have hw := h.cutoff.weight_pos (χ_pos ε r hx)
  have hl := h.coercive hx le_rfl
  refine ⟨hw,h.det_lower hx le_rfl,hl,fun ξ hξ =>
    lt_of_lt_of_le (mul_pos (by norm_num) (mass_pos hx hw hξ)) (hl ξ),?_⟩
  intro P H hE
  have hb := h.stable_split hx (hx'.trans h₁) le_rfl hw hE
  exact ⟨hb,fun ξ hξ =>
    lt_of_lt_of_le (mul_pos (by norm_num) (mass_pos hx hw hξ)) (hb ξ)⟩

end Twisted.FamCollar
end



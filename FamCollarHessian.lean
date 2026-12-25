import FamCollarGraph

/-! Sectional curvature has a positive second derivative along every
nonzero tilt through the unique flat regular plane of the reference. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation Filter Topology
variable {t ε r : ℝ} (ht : regular t) (q : Label)

theorem ratio_analytic (ε r t : ℝ) (w : Tilt) (s : ℝ) :
    AnalyticAt ℝ (normalRatio ε r t w) s := by
  have h : 0 ≤ tiltSq w := by unfold tiltSq; positivity
  unfold normalRatio
  fun_prop (disch := positivity)

private theorem square_jet {g : ℝ → ℝ} (hg : ∀ s, AnalyticAt ℝ g s) :
    deriv (fun s : ℝ => s^2 * g s) 0 = 0 ∧
    deriv (deriv (fun s : ℝ => s^2 * g s)) 0 = 2*g 0 := by
  have he : deriv (fun s : ℝ => s^2 * g s) =
      fun s => 2*s*g s+s^2*deriv g s := by
    funext s
    simpa using (((hasDerivAt_id' s).fun_pow 2).fun_mul (hg s).differentiableAt.hasDerivAt).deriv
  rw [he]
  constructor
  · ring
  · have hi := hasDerivAt_id' (0:ℝ)
    have hd := ((hi.const_mul 2).fun_mul (hg 0).differentiableAt.hasDerivAt).add
      ((hi.fun_pow 2).fun_mul (hg 0).deriv.differentiableAt.hasDerivAt)
    erw [hd.deriv]
    norm_num

theorem graph_jet (hε : 0 < ε) (hr : 0 < r) (w : Tilt) :
    deriv (graphSec ht q hε hr w) 0 = 0 ∧
    deriv (deriv (graphSec ht q hε hr w)) 0 = 2 * tiltForm ε r t w := by
  rw [show graphSec ht q hε hr w = fun s => s^2 * normalRatio ε r t w s
    from funext (graph_identity ht q hε hr w)]
  simpa [normalRatio] using square_jet (ratio_analytic ε r t w)

theorem positive_graph_hessian :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < Real.pi/2 ∧
      ∀ ε, ∀ hε : 0 < ε, ε ≤ ε₀ → ∀ r, ∀ hr : 0 < r, r ≤ ρ →
      ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ w : Tilt, w ≠ 0 →
        deriv (graphSec ht q hε hr w) 0 = 0 ∧
        0 < deriv (deriv (graphSec ht q hε hr w)) 0 := by
  obtain ⟨ε₀,ρ,h₀,hρ,hπ,h⟩ := global_reference
  refine ⟨ε₀,ρ,h₀,hρ,hπ,?_⟩
  intro ε hε hε' r hr hr' t ht q w hw
  obtain ⟨hd,hdd⟩ := graph_jet ht q hε hr w
  refine ⟨hd,?_⟩
  rw [hdd]
  exact mul_pos (by norm_num) ((h ε hε hε' r hr hr' t ht).2.2.2.2 _ (tilt_ne hw))

theorem scaled_graph_hessian :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < Real.pi/2 ∧
      ∀ ε, ∀ hε : 0 < ε, ε ≤ ε₀ → ∀ r, ∀ hr : 0 < r, r ≤ ρ →
      ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ w : Tilt,
        let H := deriv (deriv (graphSec ht q hε hr w)) 0
        (t ≤ ρ → 1/128 * ScaledBlocks.mass t (weight ε r t) (tiltVec w) ≤ H) ∧
        (reflected t ≤ ρ → 1/128 * ScaledBlocks.mass (reflected t) (weight ε r (reflected t))
          (flip (tiltVec w)) ≤ H) := by
  obtain ⟨ε₀,ρ,h₀,hρ,h₁,h⟩ := uniform_expansion
  have hπ : ρ < Real.pi/2 := by linarith [Real.pi_gt_three]
  refine ⟨ε₀,ρ,h₀,hρ,hπ,?_⟩
  intro ε hε hε' r hr hr' t ht q w
  have hb (x : ℝ) (hx : regular x) (hxr : x ≤ ρ) (ξ : ScaledBlocks.Vec) :
      1/128 * ScaledBlocks.mass x (weight ε r x) ξ ≤ 2 * (full ε r x).value ξ := by
    rw [full_left hε hr hx (by unfold reflected; linarith)]
    unfold weight
    linarith only [(h ε hε hε' r hr x hx.1 hxr).coercive hx.1 le_rfl ξ]
  dsimp only
  rw [(graph_jet ht q hε hr w).2,tiltForm]
  refine ⟨fun hx => hb _ ht hx _,?_⟩
  intro hx
  rw [full_reflection]
  exact hb _ (reflected_regular ht) hx _

end Twisted.FamCollar
end




import FamCollarFrame
import FamCollarHessian

/-! One choice of positive constants for the three regions. The
curvature quadratic is identified for all pairs in the regular frame,
before restriction to unit frames. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation PureTrace
variable {t ε r : ℝ}

/-- The exact part of Weighted.Coframe depending on the background
alone, on the regular cylinder. -/
structure BackgroundAt (ht : regular t) (q : Label) (g : Form) (κ : ℝ) where
  basis : V →ₗ[ℝ] V
  metric : ∀ x y, dot (basis x) (basis y) = graphPair ht q g x y
  x : ℝ
  W₀ : ℝ
  radius : 0 ≤ x ∧ x ≤ 1
  weight : 0 ≤ W₀ ∧ W₀ ≤ 2
  B : ScaledBlocks.Vec → ℝ
  blocks : Weighted.Model κ x W₀ B
  curvature : ∀ u v, wedgeSquare u v (riemann ht q g) = B (projected basis u v)

theorem BackgroundAt.lower {ht : regular t} {q : Label} {g : Form} {κ : ℝ}
    (A : BackgroundAt ht q g κ) (u v : V) :
    min κ (1/512) * ScaledBlocks.mass A.x A.W₀ (projected A.basis u v) ≤
      wedgeSquare u v (riemann ht q g) := by
  rw [A.curvature,projected,Weighted.mass_eq A.weight.1]
  exact A.blocks.lower A.weight.1 _

theorem uniform_regular_frames :
    ∃ ε₀ ρ κ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < κ ∧
      ∀ ε, ∀ hε : 0 < ε, ε ≤ ε₀ → ∀ r, ∀ hr : 0 < r, r ≤ ρ →
      ∀ t, ∀ ht : regular t, ∀ q : Label,
      ∃ A : BackgroundAt ht q (diagonal hε hr) κ,
        (t ≤ ρ → A.x = t ∧ A.W₀ = weight ε r t) ∧
        (reflected t ≤ ρ → A.x = reflected t ∧ A.W₀ = weight ε r (reflected t)) ∧
        (ρ < t → ρ < reflected t → A.x = 1 ∧ A.W₀ = 1) := by
  obtain ⟨ε₀,ρ,h₀,hρ,h₁,h⟩ := uniform_expansion
  obtain ⟨κ,hκ,hc⟩ := compact_band hρ
  have hπ : ρ < Real.pi/2 := by linarith [Real.pi_gt_three]
  refine ⟨ε₀,ρ,κ,h₀,hρ,h₁,hκ,?_⟩
  intro ε hε hε' r hr hr' t ht q
  have hl := left_pair ht q (leftRadius hε hr) (rightRadius hε hr)
  have hv := right_pair ht q (leftRadius hε hr) (rightRadius hε hr)
  rcases le_or_gt t ρ with hx | hx
  · have hy : ρ < reflected t := by unfold reflected; linarith
    have hb := h ε hε hε' r hr t ht.1 hx
    refine ⟨⟨leftFrame (left ε r t) (right ε r t),hl,t,weight ε r t,⟨ht.1.le,hx.trans h₁⟩,
      ⟨hb.cutoff.weight_nonneg,hb.cutoff.bounded⟩,(blocks ε r t).value,end_model κ ht.1 hb,
      left_curvature ht q hε hr (hr'.trans_lt hy)⟩,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
    · exact fun hz => (hy.not_ge hz).elim
    · exact fun hz => (hx.not_gt hz).elim
  rcases le_or_gt (reflected t) ρ with hy | hy
  · have hy₀ := (reflected_regular ht).1
    have hb := h ε hε hε' r hr _ hy₀ hy
    refine ⟨⟨rightFrame (left ε r t) (right ε r t),hv,reflected t,weight ε r (reflected t),
      ⟨hy₀.le,hy.trans h₁⟩,⟨hb.cutoff.weight_nonneg,hb.cutoff.bounded⟩,
      (blocks ε r (reflected t)).value,end_model κ hy₀ hb,right_curvature ht q hε hr
        (hr'.trans_lt hx)⟩,?_,fun _ => ⟨rfl,rfl⟩,?_⟩
    · exact fun hz => (hx.not_ge hz).elim
    · exact fun _ hz => (hy.not_gt hz).elim
  · have hm : Weighted.Model κ 1 1 (blocks ε r t).value := by
      rw [interior_eq hε hr ht (hr'.trans_lt hx)]
      exact .interior rfl rfl (hc t hx.le hy.le)
    exact ⟨⟨leftFrame (left ε r t) (right ε r t),hl,1,1,⟨zero_le_one,le_rfl⟩,
      ⟨zero_le_one,by norm_num⟩,(blocks ε r t).value,hm,
      left_curvature ht q hε hr (hr'.trans_lt hy)⟩,fun hz => (hx.not_ge hz).elim,
      fun hz => (hy.not_ge hz).elim,fun _ _ => ⟨rfl,rfl⟩⟩

end Twisted.FamCollar
end




import FamCollarLimit
import FamMetricReference

/-! Joint reference theorem. All widths here control the same atlas
metric and the same cylinder representatives, also after adding h₁.
The assertion about the limit of minima is on the open band r<t<π−r. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation Filter Topology RoundAtlas

theorem atlas_reference :
    ∃ ε₀ ρ κ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < κ ∧
      ∀ ε, ∀ hε : 0 < ε, ε ≤ ε₀ → ∀ r, ∀ hr : 0 < r, r ≤ ρ →
      let g := flattened ε r
      let G := diagonal hε hr
      Atlas.IsMetric g (Atlas.inverseField g) ∧ Represents g G ∧
      (∀ t, ∀ ht : regular t, ∀ q : Label,
        IsLeast (sectionalValues ht q G) 0 ∧
        (∀ x y, minors x y ≠ 0 →
          (sec ht q G x y = 0 ↔ x 2 = 0 ∧ x 3 = 0 ∧ y 2 = 0 ∧ y 3 = 0)) ∧
        (∀ w : Tilt, w ≠ 0 → deriv (graphSec ht q hε hr w) 0 = 0 ∧
          0 < deriv (deriv (graphSec ht q hε hr w)) 0) ∧
        ∃ A : BackgroundAt ht q G κ,
          (t ≤ ρ → A.x = t ∧ A.W₀ = weight ε r t) ∧
          (reflected t ≤ ρ → A.x = reflected t ∧ A.W₀ = weight ε r (reflected t))) ∧
      ∀ δ : ℝ, (∃ σ : ℝ, 0 < σ ∧ ∀ s : ℝ, |s| < σ →
        let gs := Atlas.family g (First9.h₁ δ) 0 s
        Atlas.IsMetric gs (Atlas.inverseField gs) ∧ Represents gs (line hε hr δ s)) ∧
        ∀ t, ∀ ht : regular t, r < t → r < reflected t → ∀ q : Label,
          Tendsto (fun s => sInf (sectionalValues ht q (line hε hr δ s)) / s^2)
            (𝓝[≠] 0) (𝓝 (geometricQ δ t q)) := by
  obtain ⟨ε₁,ρ₁,h₁,k₁,_,flat⟩ := flat_locus
  obtain ⟨ε₂,ρ₂,h₂,k₂,_,hess⟩ := positive_graph_hessian
  obtain ⟨ε₃,ρ₃,κ,h₃,k₃,kr,hκ,frames⟩ := uniform_regular_frames
  refine ⟨min ε₁ (min ε₂ ε₃),min ρ₁ (min ρ₂ ρ₃),κ,by positivity,by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans kr),hκ,?_⟩
  intro ε hε hε' r hr hr'
  obtain ⟨e₁,e₂,e₃⟩ := (show ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ by simpa [le_min_iff] using hε')
  obtain ⟨r₁,r₂,r₃⟩ := (show r ≤ ρ₁ ∧ r ≤ ρ₂ ∧ r ≤ ρ₃ by simpa [le_min_iff] using hr')
  have hr₁ := r₃.trans kr
  have hg := flattened_represents hε hr hr₁
  refine ⟨flattened_metric hε hr hr₁,hg,?_,?_⟩
  · intro t ht q
    obtain ⟨_,_,hm,hz⟩ := flat ε hε e₁ r hr r₁ t ht q
    obtain ⟨A,hx,hy,_⟩ := frames ε hε e₃ r hr r₃ t ht q
    have hρ : min ρ₁ (min ρ₂ ρ₃) ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hm,hz,hess ε hε e₂ r hr r₂ t ht q,A,fun h => hx (h.trans hρ),fun h => hy (h.trans hρ)⟩
  · intro δ
    obtain ⟨σ,hσ,hs⟩ := flattened_metric_family hε hr hr₁ (First9.h₁_variation δ) Atlas.zero_variation
    exact ⟨⟨σ,hσ,fun s h => ⟨hs s h,line_represents hε hr hg δ s⟩⟩,
      fun _ ht hx hy q => line_limit hε hr ht q hx hy δ⟩

end Twisted.FamCollar
end



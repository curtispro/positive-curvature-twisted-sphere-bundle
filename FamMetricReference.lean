import FamMetricProfiles
import FamCollarSection
/-! The atlas metric and the Levi-Civita calculation refer to the same
diagonal field, all along the regular cylinder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open Geo Geo.Koszul
variable {ε a : ℝ}

theorem flattened_represents (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1) :
    Geo.Represents (flattened ε a) (FamCollar.diagonal hε ha) := by
  intro t ht q
  rw [atlasMatrix_flattened hε ha ha' ht q]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem read_flattened (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1) :
    Geo.readMetric (flattened ε a) (flattened_represents hε ha ha').regularEntry =
      FamCollar.diagonal hε ha :=
  funext fun i => funext fun j => (flattened_represents hε ha ha').entry i j

theorem reference :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ a, 0 < a → a ≤ ρ →
        let g := flattened ε a
        Atlas.IsMetric g (Atlas.inverseField g) ∧
        ∃ G : Form, Geo.Represents g G ∧
        ∀ t, ∀ ht : regular t, ∀ q : Label,
          (atMat ht q G).PosDef ∧
          (∀ C, IsLeviCivita ht q G C ↔ C = raised ht q G) ∧
          IsLeast (sectionalValues ht q G) 0 ∧
          ∀ x y, minors x y ≠ 0 →
            (FamCollar.sec ht q G x y = 0 ↔ x 2 = 0 ∧ x 3 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
  obtain ⟨ε₀,ρ,h₀,hρ,_,hh⟩ := FamCollar.flat_locus
  refine ⟨ε₀,min ρ 1,h₀,by positivity,min_le_right _ _,?_⟩
  intro ε hε he a ha hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  exact ⟨flattened_metric hε ha h₂,FamCollar.diagonal hε ha,flattened_represents hε ha h₂,
    hh ε hε he a ha h₁⟩

end Twisted.RoundAtlas
end








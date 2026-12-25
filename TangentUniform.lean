import TangentRange

/-! The positive minimum and finite maximum of sectional curvature are
    attained on genuine tangent planes of the quotient. The bounds
    apply also at both distinguished sections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted
open Atlas
open scoped Manifold ContDiff
attribute [local instance] surface_smooth

/-- The positivity theorem admits a uniform lower bound on the complete
    tangent two-plane bundle. The two endpoints are actual sectional values. -/
theorem positiveSectionalCurvature_uniform :
    ∃ (G : SmoothMetric) (m M : ℝ), 0 < m ∧ m ≤ M ∧
      IsLeast (tangentValues G) m ∧ IsGreatest (tangentValues G) M ∧
      ∀ (x : Surface) (u v : TangentSpace 𝓘(ℝ,X) x), LinearIndependent ℝ ![u,v] →
        0 < tangentGram G x u v ∧
        m ≤ tangentSectional G x u v ∧ tangentSectional G x u v ≤ M ∧
        m * tangentGram G x u v ≤ tangentCurvature G x u v u v ∧
        tangentCurvature G x u v u v ≤ M * tangentGram G x u v := by
  obtain ⟨G,hg,h⟩ := positiveSectionalCurvature.tangent
  have hc := tangentValues_compact G hg
  have hn := tangentValues_nonempty G hg
  obtain ⟨m,hm⟩ := hc.exists_isLeast hn
  obtain ⟨M,hM⟩ := hc.exists_isGreatest hn
  have hp : 0 < m := by
    obtain ⟨x,u,v,hi,he⟩ := hm.1
    exact (h x u v hi).2.2.trans_eq he
  refine ⟨G,m,M,hp,hm.2 hM.1,hm,hM,?_⟩
  intro x u v hi
  have h₀ := (h x u v hi).1
  have hv : tangentSectional G x u v ∈ tangentValues G := ⟨x,u,v,hi,rfl⟩
  exact ⟨h₀,hm.2 hv,hM.2 hv,(le_div_iff₀ h₀).mp (hm.2 hv),(div_le_iff₀ h₀).mp (hM.2 hv)⟩

end Twisted
end

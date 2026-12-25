import SumPositive
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReleaseSanity
open Twisted Twisted.Atlas Twisted.Incidence Twisted.Incidence.SumModel
open scoped Manifold ContDiff
attribute [local instance] blowUp_smooth sum_smooth surface_smooth

theorem occupied : Nonempty ConnectedSum := ⟨pieceParam (false,false) 0⟩

theorem allTangentPairs (x : ConnectedSum) : ∃ u v : STang x, LinearIndependent ℝ ![u, v] := by
  let y := twistedDiffeomorph x
  let L := ((differential x).trans (tangentCoordinates (x:=y) (c:=y.out.1) (mem_chart_source X y))).symm
  have hi : LinearIndependent ℝ ![e 0,e 1] := independent_of_minor ⟨0,1,by simp [e]⟩
  refine ⟨L (e 0), L (e 1), ?_⟩
  have he : L.toLinearEquiv.toLinearMap ∘ ![e 0,e 1] = ![L (e 0),L (e 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hi.map' _ (LinearMap.ker_eq_bot.mpr L.injective)

theorem dimensions (x : ConnectedSum) : Module.finrank ℝ (STang x) = 4 := by
  let y := twistedDiffeomorph x
  let L := ((differential x).trans (tangentCoordinates (x:=y) (c:=y.out.1) (mem_chart_source X y)))
  rw [L.toLinearEquiv.finrank_eq]
  simp [X, I4]

theorem sanity : ∃ G : SumMetric, ∀ x : ConnectedSum, ∃ u v : STang x,
  LinearIndependent ℝ ![u,v] ∧ 0 < G.inner x u (sumRiemann G x u v v) := by
  obtain ⟨G,m,_,_,_,hk⟩ := Twisted.Incidence.SumModel.positiveSectionalCurvature
  refine ⟨G, fun x => ?_⟩
  obtain ⟨u,v,h⟩ := allTangentPairs x
  exact ⟨u,v,h,(hk x u v h).2.1⟩
#print axioms occupied
#print axioms allTangentPairs
#print axioms dimensions
#print axioms sanity
end ReleaseSanity

import FamEndFrameMoving

/-! The remaining two derivatives in the Reeb direction follow from
the connection curvature evaluated on (A,U) and (V,U). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace Twisted.EndFrame.Polar
open Atlas Atlas.Moving Filter Topology Glide
open scoped ContDiff
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}
    (R : Polar a p L P F x)
local notation "Q₀" => (spin P)
local notation "H₀" => (H a p (Q₀ x))
local notation "k₀" => (k L (Q₀ x))
local notation "m₀" => (m a p L (Q₀ x))
local notation "W" => (omega a p (Q₀ x))
local notation "U" => (dir F 3 Q₀)
local notation "S" => (dir F 1 Q₀)
local notation "T" => (dir F 2 Q₀)

include R
theorem comm_AU : comm F 1 3 x = (-k₀) • F 2 x := by
  rw [comm,R.brackets]
  simp [I4,Fin.sum_univ_succ,structureTable,Inward.Point.bracket]

theorem comm_VU : comm F 2 3 x = H₀ • F 1 x + m₀ • F 2 x := by
  rw [comm,R.brackets]
  simp [I4,Fin.sum_univ_succ,structureTable,Inward.Point.bracket]

theorem omega_d (i j : I4) :
    dOmega a p (Q₀ x) (dir F i Q₀ x) (dir F j Q₀ x) =
      -gauss a p (Q₀ x) * (Atlas.e i 3 * Atlas.e j 2 - Atlas.e j 3 * Atlas.e i 2) := by
  obtain ⟨q,hq⟩ := R.near_unit.self_of_nhds
  have ht (r : I4) : q.val ⬝ᵥ dir F r Q₀ x = 0 := by rw [← hq];exact R.tangent _
  have hα (r : I4) := (R.values.self_of_nhds r).2.2.2
  have hβ (r : I4) := (R.values.self_of_nhds r).2.2.1
  simp only [hq] at hα hβ ⊢
  rw [cartan_omega R.ha _ _ _ _ (ht i) (ht j),hα,hα,hβ,hβ]

theorem velocity_formula (i : I4) :
    -dir F 3 (fun y => omega a p (Q₀ y) (dir F i Q₀ y)) x =
      dOmega a p (Q₀ x) (dir F i Q₀ x) (U x) +
      W (fderiv ℝ Q₀ x (comm F i 3 x)) := by
  have hz : dir F i (fun z => omega a p (Q₀ z) (U z)) x = 0 :=
    dir_const (a:=0) (R.speed.mono fun _ h => h 3) i
  have h := (connection R.ha p).formula (Q:=Q₀) R.smoothF R.smoothP.snd i 3
  rw [← zero_sub,← hz]
  exact h

theorem dUk : dir F 3 (fun y => k L (Q₀ y)) x = -k₀*m₀ := by
  have he : (fun y => omega a p (Q₀ y) (S y)) =ᶠ[𝓝 x] -(fun y => k L (Q₀ y)) :=
    R.speed.mono fun _ h => h 1
  have hv := R.velocity_formula 1
  rw [R.omega_d,R.comm_AU,map_smul] at hv
  have hw : W ((-k₀) • T x) = -k₀ * W (T x) := (connection R.ha p).mul _ _ _
  have hs : W (T x) = m₀ := R.speed.self_of_nhds 2
  have hq : -dir F 3 (fun y => omega a p (Q₀ y) (S y)) x = dir F 3 (fun y => k L (Q₀ y)) x := by
    unfold dir at he ⊢
    rw [he.fderiv_eq,fderiv_neg,ContinuousLinearMap.neg_apply,neg_neg]
  rw [← hq,hv]
  change _ + W ((-k₀) • T x) = _
  rw [hw,hs]
  simp [Atlas.e]

theorem dUm : dir F 3 (fun y => m a p L (Q₀ y)) x = H₀*(k₀-2)-m₀^2 := by
  have he : (fun y => omega a p (Q₀ y) (T y)) =ᶠ[𝓝 x] fun y => m a p L (Q₀ y) :=
    R.speed.mono fun _ h => h 2
  have hv := R.velocity_formula 2
  rw [R.omega_d,R.comm_VU,map_add,map_smul,map_smul] at hv
  have hw : W (H₀ • S x + m₀ • T x) = H₀ * W (S x) + m₀ * W (T x) := by
    let w := connection R.ha p
    exact (w.add _ _ _).trans (congrArg₂ (· + ·) (w.mul _ _ _) (w.mul _ _ _))
  have hs : W (T x) = m₀ := R.speed.self_of_nhds 2
  have ht : W (S x) = -k₀ := R.speed.self_of_nhds 1
  have hq : dir F 3 (fun y => omega a p (Q₀ y) (T y)) x = dir F 3 (fun y => m a p L (Q₀ y)) x := by
    unfold dir at he ⊢
    rw [he.fderiv_eq]
  rw [hq] at hv
  change _ = _ + W (H₀ • S x + m₀ • T x) at hv
  rw [hw,hs,ht] at hv
  simp [Atlas.e] at hv
  unfold H at hv ⊢
  linear_combination -hv

end Twisted.EndFrame.Polar
end

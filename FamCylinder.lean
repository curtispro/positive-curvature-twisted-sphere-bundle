import FamCharts
import FamVelocity
import FamResonance
import GeoRadius

/-! An actual cylinder and atlas for every smooth angular gluing.
All chart vectors are derivatives of the prescribed paths. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Hopf AngularCharts Atlas Filter Topology

variable {A : ℝ → Label ≃ Label} {a : ℝ}
    (ha : 0 < a) (p : ℝ) (hf : SmoothForward A) (hi : SmoothInverse A)

def cylinder : Cylinder where
  φ := flow a p
  chart t q := chart (A t q)
  point t q := point (Real.tan (t/2)) (A t q)
  T t q := push A t q (1,0)
  X t q := push A t q (0,field a p q.val)
  clairaut := roundClairaut
  start := start _ _
  flow := flow_add ha p
  conserved := conserved _ _
  continuousFlow := fixed_continuous ha p
  smoothFlow := fixed_smooth ha p
  independent := by
    intro t q ht
    exact minor _ _ _ (pull A t q)
      (along_path hf hi (τ:=id) (σ:=fun _ => q)
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)) ht rfl rfl).2
      (along_path hf hi (τ:=fun _ => t) (σ:=fun s => flow a p s q)
        ((hasDerivAt_const (0:ℝ) t).prodMk (flow_deriv ha p q)) ht rfl (start _ _ _)).2
      (field_ne_zero _ _ _)

theorem angular : AngularCharts (cylinder ha p hf hi) A :=
  ⟨fun _ _ _ => .refl _ _⟩

theorem velocities : ChosenVelocities (cylinder ha p hf hi) A := by
  intro t q ht
  exact ⟨(along_path hf hi (τ:=id) (σ:=fun _ => q)
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)) ht rfl rfl).1,
    (along_path hf hi (τ:=fun _ => t) (σ:=fun s => flow a p s q)
      ((hasDerivAt_const (0:ℝ) t).prodMk (flow_deriv ha p q)) ht rfl (start _ _ _)).1⟩

theorem regular_atlas : (OrbitCoordinates.of_injective (angular ha p hf hi).injective).RegularCharts :=
  (angular ha p hf hi).regular_of_chosen hf hi (velocities ha p hf hi)

end Twisted.Glide
end

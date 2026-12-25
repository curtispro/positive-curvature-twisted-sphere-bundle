import FamRightReduction
/-! Remove the complementary entry by the Plücker relation. The
six-by-six array need not be symmetric, even in the intermediate steps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
abbrev Mat6 := Six → Six → ℝ

def pair (R : Mat6) (x y : Vec) :=
  (∑ i : Fin 5, ∑ j : Fin 5, R i.castSucc j.castSucc * x i * y j) -
  (R 5 3 + R 3 5) * (x 0*y 1 + x 4*y 2)

theorem pair_smul (R : Mat6) (x y : Vec) (s : ℝ) :
    pair R (s • x) y = s * pair R x y ∧ pair R x (s • y) = s * pair R x y := by
  have h (a b c : ℝ) : a*(s*b)*c = s*(a*b*c) := by ring
  have k (a b c : ℝ) : a*b*(s*c) = s*(a*b*c) := by ring
  simp only [pair,Pi.smul_apply,smul_eq_mul,h,k,← Finset.mul_sum]
  constructor <;> ring

def adjusted (R : Mat6) : Quadratic where
  toFun x := {
    toFun := fun y => (pair R x y + pair R y x)/2
    map_add' := by
      intro y z
      simp only [pair,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro r y
      simp only [RingHom.id_apply,smul_eq_mul,(pair_smul R x y r).2,(pair_smul R y x r).1]
      ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (pair R (x+y) z + pair R z (x+y))/2 =
      (pair R x z + pair R z x)/2 + (pair R y z + pair R z y)/2
    simp only [pair,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    change (pair R (r • x) z + pair R z (r • x))/2 = r * ((pair R x z + pair R z x)/2)
    rw [(pair_smul R x z r).1,(pair_smul R z x r).2]
    ring

theorem adjusted_apply (R : Mat6) (x y : Vec) :
    adjusted R x y = (pair R x y + pair R y x)/2 := rfl

theorem adjusted_symm (R : Mat6) (x y : Vec) : adjusted R x y = adjusted R y x := by
  rw [adjusted_apply,adjusted_apply,add_comm]

def Kills (R : Mat6) : Prop :=
  R 5 5 = 0 ∧ ∀ i : Fin 5, i ≠ 3 → R 5 i.castSucc + R i.castSucc 5 = 0

theorem adjusted_wedge {R : Mat6} (h : Kills R) (u v : PureTrace.V) :
    form R (wedge u v) = adjusted R (transverse (wedge u v)) (transverse (wedge u v)) := by
  let z := wedge u v
  have hL : mixedRow R (transverse z) = (R 5 3 + R 3 5)/2 * z 3 := by
    rw [mixedRow_apply,Finset.sum_eq_single (3:Fin 5)]
    · rfl
    · intro i _ hi
      rw [h.2 _ hi,zero_div,zero_mul]
    · simp
  change form R z = adjusted R (transverse z) (transverse z)
  rw [split_identity,h.1,hL,adjusted_apply,pair]
  have hz : z 0*z 1 + z 4*z 2 + z 5*z 3 = 0 := plucker u v
  change _ = ((_ - _ * (z 0*z 1 + z 4*z 2)) + (_ - _ * (z 0*z 1 + z 4*z 2))) / 2
  linear_combination (R 5 3 + R 3 5)*hz

end Twisted.Actual
end

import FamEndFrameCartan

/-! The actual polar coframe and its directional components in a
punctured affine chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
open scoped ContDiff

def radius (P : X → Params) (x : X) := (P x).1
def spin (P : X → Params) (x : X) := (P x).2

structure Polar (a p : ℝ) (L : X → ℝ) (P : X → Params) (F : Fields) (x : X) : Prop where
  ha : 0 < a
  smoothL : ContDiff ℝ ∞ L
  smoothP : ContDiffAt ℝ 2 P x
  smoothF : ∀ i, DifferentiableAt ℝ (F i) x
  near_unit : ∀ᶠ y in 𝓝 x, ∃ q : Label, spin P y = q.val
  tangent : ∀ v : X, spin P x ⬝ᵥ fderiv ℝ (spin P) x v = 0
  dual : ∀ᶠ y in 𝓝 x, ∀ i, coframe a p L P y (F i y) = Atlas.e i
  directions : ∀ᶠ y in 𝓝 x, ∀ i, fderiv ℝ P y (F i y) = dirs a p L (spin P y) i
  injective : Function.Injective (coframe a p L P x)

variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}

theorem read_diff (a p : ℝ) (L : X → ℝ) (hp : DifferentiableAt ℝ P x) (v : X) :
    coframe a p L P x v =
      ![fderiv ℝ (radius P) x v,
        -vert a p L (spin P x) (fderiv ℝ (spin P) x v),
        beta a p (spin P x) (fderiv ℝ (spin P) x v),
        alpha a p (spin P x) (fderiv ℝ (spin P) x v)] := by
  simp only [coframe,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,read_apply]
  unfold radius spin
  rw [hp.hasFDerivAt.fst.fderiv,hp.hasFDerivAt.snd.fderiv]
  rfl

namespace Polar
variable (R : Polar a p L P F x)
include R
theorem values : ∀ᶠ y in 𝓝 x, ∀ i,
    dir F i (radius P) y = Atlas.e i 0 ∧
    vert a p L (spin P y) (dir F i (spin P) y) = -Atlas.e i 1 ∧
    beta a p (spin P y) (dir F i (spin P) y) = Atlas.e i 2 ∧
    alpha a p (spin P y) (dir F i (spin P) y) = Atlas.e i 3 := by
  filter_upwards [R.dual,R.smoothP.eventually (by norm_num)] with y hy hp i
  have h := hy i
  rw [read_diff a p L (hp.differentiableAt (by norm_num))] at h
  exact ⟨congrFun h 0,neg_eq_iff_eq_neg.mp (congrFun h 1),congrFun h 2,congrFun h 3⟩

theorem dir_spin (i : I4) :
    dir F i (spin P) x = (dirs a p L (spin P x) i).2 := by
  unfold dir spin
  rw [(R.smoothP.differentiableAt (by norm_num)).hasFDerivAt.snd.fderiv]
  exact congrArg Prod.snd (R.directions.self_of_nhds i)

theorem speed : ∀ᶠ y in 𝓝 x, ∀ i,
    omega a p (spin P y) (dir F i (spin P) y) =
      ![0,-k L (spin P y),m a p L (spin P y),0] i := by
  filter_upwards [R.directions,R.smoothP.eventually (by norm_num),R.near_unit] with y hy hp hq i
  obtain ⟨q,hq⟩ := hq
  have hh : dir F i (spin P) y = (dirs a p L (spin P y) i).2 := by
    unfold dir spin
    rw [(hp.differentiableAt (by norm_num)).hasFDerivAt.snd.fderiv]
    exact congrArg Prod.snd (hy i)
  rw [hh,hq]
  fin_cases i
  · simp [dirs,omega,Coframe.i,Coframe.j,Coframe.k]
  · exact neg_eq_iff_eq_neg.mp (k_eq q a p L).symm
  · exact (m_eq q a p L).symm
  · exact omega_field _ _ _

end Polar
end Twisted.EndFrame
end

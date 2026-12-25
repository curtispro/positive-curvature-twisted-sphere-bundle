import FamReturnForms
import StepCore

/-! Transport of tangent components by the positive square root on
    the pole. This 2 × 2 formula is equivariant in the spin frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Glide
open End8 Pole Filter Topology
open scoped ContDiff

def axisPair (x : Atlas.X) : Pair := ![y x, -m x]

def warp (a p : ℝ) (x : Atlas.X) (v : Pair) : Pair :=
  v + (p^2 * quotient a (1-z x^2) * (axisPair x ⬝ᵥ v)) • axisPair x

theorem z_I (s : ℝ) (x : Atlas.X) : z (rotateI s x) = z x := by
  calc
    _ = (Real.sin s^2+Real.cos s^2)*z x := by
      simp [z,rotateI,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem axis_I (s : ℝ) (x : Atlas.X) :
    axisPair (rotateI s x) = Pole.rotate (-(2*s)) (axisPair x) := by
  funext i
  fin_cases i <;> simp [axisPair,y,m,rotateI,Pole.rotate,Real.cos_two_mul',Real.sin_two_mul] <;> ring

theorem rot_inner (u : ℝ) (x y : Pair) :
    Pole.rotate u x ⬝ᵥ Pole.rotate u y = x ⬝ᵥ y := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*(x ⬝ᵥ y) := by
      simp [Pole.rotate,dotProduct,Fin.sum_univ_succ,-Real.sin_sq_add_cos_sq,
        -Real.cos_sq_add_sin_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem warp_frame (a p s : ℝ) (x : Atlas.X) (v : Pair) :
    warp a p (rotateI s x) (Pole.rotate (-(2*s)) v) =
      Pole.rotate (-(2*s)) (warp a p x v) := by
  rw [warp,z_I,axis_I,rot_inner,warp]
  funext i
  fin_cases i <;> simp [Pole.rotate] <;> ring

theorem warp_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ContDiff ℝ ∞ (fun r : Atlas.X × Pair => warp a p r.1 r.2) := by
  have hz : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => quotient a (1-z r.1^2)) :=
    (contDiff_infty.mpr (quotient_smooth ha)).comp
      (f:=fun r : Atlas.X × Pair => 1-z r.1^2) (by unfold z; fun_prop)
  have hu : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => axisPair r.1) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [axisPair,m,y] <;> fun_prop
  have hd : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => axisPair r.1 ⬝ᵥ r.2) := by
    simp [dotProduct,Fin.sum_univ_succ,axisPair,m,y]
    fun_prop
  exact contDiff_snd.add (((contDiff_const.mul hz).mul hd).smul hu)

theorem warp_tangent (a p : ℝ) (q : Label) (v : Atlas.X) (hv : q.val ⬝ᵥ v = 0) :
    warp a p q.val (Core.tangent q.val v) = ![alpha a p q.val v,beta a p q.val v] := by
  have he : Core.tangent q.val v = ![Coframe.k q.val v,Coframe.j q.val v] := by
    funext i
    fin_cases i <;> simp [Core.tangent,Hopf.σ₃,Hopf.σ₂,Coframe.k,Coframe.j,
      dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ] <;> ring
  rw [he]
  have hd : axisPair q.val ⬝ᵥ ![Coframe.k q.val v,Coframe.j q.val v] = radialZ q.val v := by
    rw [Coframe.Z q v hv]
    simp [axisPair,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg]
  rw [warp,hd]
  funext i
  fin_cases i <;> simp [axisPair,alpha,beta,Coframe.k,Coframe.j] <;> ring

theorem warp_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    warp a p q.val (Core.tangent q.val (field a p q.val)) = axis := by
  rw [warp_tangent _ _ _ _ ((dotProduct_comm _ _).trans (field_tangent _ _ _)),
    alpha_field ha,beta_field]
  rfl

theorem tangent_rotateI (s : ℝ) (x v : Atlas.X) :
    Core.tangent (rotateI s x) (rotateI s v) =
      Pole.rotate (-(2*s)) (Core.tangent x v) := by
  funext i
  fin_cases i <;> simp [Core.tangent,rotateI,Pole.rotate,Real.cos_two_mul',Real.sin_two_mul,
    Hopf.σ₃,Hopf.σ₂] <;> ring

theorem rotateI_deriv {f : ℝ → Atlas.X} {x : Atlas.X} {t : ℝ}
    (hf : HasDerivAt f x t) (s : ℝ) :
    HasDerivAt (fun r => rotateI s (f r)) (rotateI s x) t := by
  have hh := hasDerivAt_pi.mp hf
  have hg : HasDerivAt (fun r => generatorI (f r)) (generatorI x) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hh 1).neg
    · exact hh 0
    · exact hh 3
    · exact (hh 2).neg
  exact (hf.const_smul (Real.cos s)).fun_add (hg.const_smul (Real.sin s))

end Twisted.Glide

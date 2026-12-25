import FamEndFrameAtlas

/-! Exterior differentiation after pullback by a smooth map from the
affine chart. The second derivatives of the map cancel by symmetry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology

def comm (F : Fields) (i j : I4) (x : X) := dir F i (F j) x - dir F j (F i) x

theorem comm_map {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Fields} {x : X} {Q : X → Y} (hf : ∀ i, DifferentiableAt ℝ (F i) x)
    (hQ : ContDiffAt ℝ 2 Q x) (i j : I4) :
    dir F i (dir F j Q) x - dir F j (dir F i Q) x = fderiv ℝ Q x (comm F i j x) := by
  have h := (hQ.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hd (a b : I4) :
      dir F a (dir F b Q) x =
        fderiv ℝ (fderiv ℝ Q) x (F a x) (F b x) + fderiv ℝ Q x (dir F a (F b) x) := by
    unfold dir
    rw [fderiv_clm_apply h (hf b)]
    simp [add_comm]
  rw [hd,hd,hQ.isSymmSndFDerivAt (by norm_num) (F i x) (F j x),
    add_sub_add_left_eq_sub,comm,map_sub]

structure One where
  f : X → X → ℝ
  add : ∀ x y v, f x (y+v) = f x y + f x v
  mul : ∀ x y (t : ℝ), f x (t • y) = t * f x y
  diff : Differentiable ℝ (Function.uncurry f)

namespace One
variable (w : One)
def exterior (x u v : X) :=
  deriv (fun s : ℝ => w.f (x + s • u) v) 0 - deriv (fun s : ℝ => w.f (x + s • v) u) 0

theorem sub (x u v : X) : w.f x (u-v) = w.f x u - w.f x v := by
  rw [eq_sub_iff_add_eq,← w.add,sub_add_cancel]

theorem position (x y u : X) :
    fderiv ℝ (Function.uncurry w.f) (x,y) (u,0) =
      deriv (fun s : ℝ => w.f (x + s • u) y) 0 := by
  have h : HasDerivAt (fun s : ℝ => (x+s • u,y)) (u,0) 0 := by
    exact (((hasDerivAt_id' _).smul_const u).const_add x |>.prodMk (hasDerivAt_const _ y)).congr_deriv
      (by simp)
  have h' := (w.diff ((x + (0:ℝ) • u),y)).hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def,zero_smul,add_zero] using h'.deriv.symm

theorem velocity (x y v : X) : fderiv ℝ (Function.uncurry w.f) (x,y) (0,v) = w.f x v := by
  have h : HasDerivAt (fun s : ℝ => (x,y+s • v)) (0,v) 0 := by
    exact ((hasDerivAt_const _ x).prodMk (((hasDerivAt_id' _).smul_const v).const_add y)).congr_deriv
      (by simp)
  have h' := (w.diff (x,(y + (0:ℝ) • v))).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Function.comp_def,zero_smul,add_zero,Function.uncurry_apply_pair,w.add,w.mul] at h'
  exact h'.unique (((hasDerivAt_id' _).mul_const (w.f x v)).const_add (w.f x y) |>.congr_deriv
    (by simp))

theorem both (x y u v : X) :
    fderiv ℝ (Function.uncurry w.f) (x,y) (u,v) =
      deriv (fun s : ℝ => w.f (x + s • u) y) 0 + w.f x v := by
  rw [show (u,v) = ((u,0) : X × X)+(0,v) by simp,map_add,position,velocity]

variable {F : Fields} {Q : X → X} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (F i) x) (hQ : ContDiffAt ℝ 2 Q x)

include hf hQ in
theorem transport (i j : I4) :
    dir F i (fun z => w.f (Q z) (dir F j Q z)) x =
      deriv (fun s : ℝ => w.f (Q x + s • dir F i Q x) (dir F j Q x)) 0 +
      w.f (Q x) (dir F i (dir F j Q) x) := by
  have hv : DifferentiableAt ℝ (dir F j Q) x :=
    ((hQ.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply (hf j)
  have h := (hQ.differentiableAt (by norm_num)).hasFDerivAt.prodMk hv.hasFDerivAt
  have he := (w.diff (Q x,dir F j Q x)).hasFDerivAt.comp x h
  exact (DFunLike.congr_fun he.fderiv (F i x)).trans (w.both _ _ _ _)

include hf hQ in
theorem formula (i j : I4) :
    dir F i (fun z => w.f (Q z) (dir F j Q z)) x -
    dir F j (fun z => w.f (Q z) (dir F i Q z)) x =
    w.exterior (Q x) (dir F i Q x) (dir F j Q x) +
      w.f (Q x) (fderiv ℝ Q x (comm F i j x)) := by
  rw [w.transport hf hQ,w.transport hf hQ,← comm_map hf hQ,w.sub,exterior]
  ring

end One
end Twisted.EndFrame
end

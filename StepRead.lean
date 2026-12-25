import StepTensor

/-!
# Reading the two transverse entries of an atlas tensor

On the regular locus we invert the four Hopf coordinate forms and then
undo the rotation and shear of the relabelled cylinder. The resulting
velocities depend only on the coordinates. The tensor is used exclusively
through ordinary bilinear evaluation at the selected point.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.First9
open Atlas Kernel9 Relabel

/-- The original round coframe, ordered T,K,I,J. -/
def roundMap (c : Chart) (p : X) : X →ₗ[ℝ] X :=
  LinearMap.pi ![form .radial c p,form .angular c p,form .first c p,form .second c p]

theorem roundMap_bijective (c : Chart) {p : X} (hw : w p ≠ 0) :
    Function.Bijective (roundMap c p) := by
  have hinj : Function.Injective (roundMap c p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have hs := (Hopf.chartComponent_separated (c:=c) hw h).1
    have ht : (Hopf.chartComponent c p v).dt = 0 := congrFun hv 0
    have hk : (Hopf.chartComponent c p v).α = 0 := congrFun hv 1
    have hi : -(Hopf.chartComponent c p v).γL = 0 := congrFun hv 2
    have hj : (Hopf.chartComponent c p v).βL = 0 := congrFun hv 3
    simp only [ht,hk,hj,neg_eq_zero.mp hi,ne_eq,not_true_eq_false,or_self] at hs
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

/-- The coordinates before the inverse change of frame. -/
def undoFrame (t : ℝ) (p : Label) (v : Relabel.Frame) : X :=
  ![v.dt,v.k + rate t p * v.dt,C t p * v.i + S t p * v.j,C t p * v.j - S t p * v.i]

def asFrame (u : X) : Relabel.Frame := ⟨u 0,u 1,u 2,u 3⟩

theorem undoFrame_correct (t : ℝ) (p : Label) (v : Relabel.Frame) :
    transform t p (asFrame (undoFrame t p v)) = v := by
  have h : S t p ^ 2 + C t p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  cases v with
  | mk dt k i j =>
    change (⟨dt,k+rate t p*dt-rate t p*dt,
      C t p*(C t p*i+S t p*j)-S t p*(C t p*j-S t p*i),
      S t p*(C t p*i+S t p*j)+C t p*(C t p*j-S t p*i)⟩ : Relabel.Frame) = _
    rw [Relabel.Frame.mk.injEq]
    exact ⟨rfl,by ring,by linear_combination i*h,by linear_combination j*h⟩

def readVector (t : ℝ) (q : Label) (v : Relabel.Frame) : X :=
  Function.invFun (roundMap (cylinder.chart t q) (cylinder.point t q))
    (undoFrame t (shift t q) v)

def readFrame (t : ℝ) (q : Label) (u : X) : Relabel.Frame :=
  transform t (shift t q) (asFrame (roundMap (cylinder.chart t q) (cylinder.point t q) u))

theorem readVector_correct (t : ℝ) (q : Label) (ht : regular t) (v : Relabel.Frame) :
    readFrame t q (readVector t q v) = v := by
  have hw : w (cylinder.point t q) ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have he := (roundMap_bijective (cylinder.chart t q) hw).2
  rw [readFrame,readVector,Function.rightInverse_invFun he _,undoFrame_correct]

theorem roundMap_frame (c : Chart) {p : X} (hw : w p ≠ 0) (u : X) :
    asFrame (roundMap c p u) =
      frame (Hopf.label c p hw) (fderiv ℝ (Hopf.ambientCoords c) p u) := by
  change (⟨(Hopf.chartComponent c p u).dt,(Hopf.chartComponent c p u).α,
    -(Hopf.chartComponent c p u).γL,(Hopf.chartComponent c p u).βL⟩ : Relabel.Frame) = _
  simp only [Hopf.chartComponent,Hopf.coframe,neg_neg,frame]
  rfl

theorem readFrame_derivative (t : ℝ) (q : Label) (ht : regular t) (u : X) :
    readFrame t q u = frame q
      (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords (cylinder.chart t q)) (cylinder.point t q) u) := by
  let c := cylinder.chart t q
  let x := cylinder.point t q
  have hw : w x ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have hh : SamePoint (Hopf.chart (shift t q)) (Hopf.point (Hopf.ρ t) (shift t q)) c x :=
    SamePoint.refl _ _
  have hf : DifferentiableAt ℝ Relabel.inverse (Hopf.ambientCoords c x) :=
    unshift_smooth.differentiable (by simp) _
  have hg : DifferentiableAt ℝ (Hopf.ambientCoords c) x :=
    (Hopf.coord_smooth c hw).differentiableAt (by simp)
  change transform t (shift t q) (asFrame (roundMap c x u)) =
    frame q (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords c) x u)
  rw [roundMap_frame c hw,(Hopf.recover ht hw hh).2,fderiv_comp x hf hg,
    ContinuousLinearMap.comp_apply,Hopf.ambient_recover ht hh,← inverse_frame,unshift_shift]

theorem eval_relabel (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) (u v : X) :
    eval (pullback a).tensor (cylinder.chart t q) (cylinder.point t q) u v =
      bilinear a t q (readFrame t q u) (readFrame t q v) := by
  have hw : w (cylinder.point t q) ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have hh : SamePoint (Hopf.chart (shift t q)) (Hopf.point (Hopf.ρ t) (shift t q))
      (cylinder.chart t q) (cylinder.point t q) := SamePoint.refl _ _
  obtain ⟨he,hq⟩ := Hopf.recover ht hw hh
  rw [eval_pullback _ _ hw,readFrame_derivative t q ht u,readFrame_derivative t q ht v]
  simp only [he,hq,unshift_shift]

theorem readFrame_X (t : ℝ) (q : Label) (ht : regular t) :
    readFrame t q (cylinder.X t q) = ⟨0,1,0,0⟩ := by
  have h : asFrame (roundMap (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q)) =
      ⟨0,1,0,0⟩ := by
    rw [asFrame,Relabel.Frame.mk.injEq]
    exact ⟨form_X .radial ht (shift t q),form_X .angular ht (shift t q),
      form_X .first ht (shift t q),form_X .second ht (shift t q)⟩
  rw [readFrame,h]
  simp [transform]

/-- Read the KI coefficient from a tensor in the selected atlas chart. -/
def readKI (k : Atlas.Tensor) (t : ℝ) (q : Label) : ℝ :=
  eval k (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q) (readVector t q ⟨0,0,1,0⟩)

/-- Read the KJ coefficient from a tensor in the selected atlas chart. -/
def readKJ (k : Atlas.Tensor) (t : ℝ) (q : Label) : ℝ :=
  eval k (cylinder.chart t q) (cylinder.point t q) (cylinder.X t q) (readVector t q ⟨0,0,0,1⟩)

theorem readKI_pullback (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    readKI (pullback a).tensor t q = a.ki t q := by
  rw [readKI,eval_relabel a t q ht,readFrame_X t q ht,readVector_correct t q ht]
  simp [bilinear]

theorem readKJ_pullback (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    readKJ (pullback a).tensor t q = a.kj t q := by
  rw [readKJ,eval_relabel a t q ht,readFrame_X t q ht,readVector_correct t q ht]
  simp [bilinear]

theorem readKI_h₁ (δ t : ℝ) (q : Label) (ht : regular t) :
    readKI (h₁ δ) t q = ki δ t q :=
  readKI_pullback (coeffs δ) t q ht

theorem readKJ_h₁ (δ t : ℝ) (q : Label) (ht : regular t) :
    readKJ (h₁ δ) t q = kj δ t q :=
  readKJ_pullback (coeffs δ) t q ht

end Twisted.First9
end

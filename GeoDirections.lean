import GeoTensor
import GeoBrackets

/-! The four cylinder derivations are the directional derivatives in the
actual chart frame, including the radial shear in the relabelling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Geo
open Kernel9 Filter Topology
open scoped ContDiff

/-- The four trajectories through a regular point, expressed in the ambient
space of the cylinder. -/
def framePath (t : ℝ) (q : Label) (i : Koszul.Idx) (s : ℝ) : ℝ × Atlas.X :=
  ![(t+s,q.val),(t,(Hopf.spin s q).val),(t,(End8.spinI s q).val),
    (t,(Gauge9.spinJ s q).val)] i

def frameVelocity (q : Label) (i : Koszul.Idx) : ℝ × Atlas.X :=
  ![(1,0),(0,Hopf.generator q.val),(0,End8.generatorI q.val),
    (0,Gauge9.generatorJ q.val)] i

private theorem spinJ_start (q : Label) : Gauge9.spinJ 0 q = q := by
  apply Subtype.ext
  simp [Gauge9.spinJ,Gauge9.rotateJ]

@[simp] theorem framePath_zero (t : ℝ) (q : Label) (i : Koszul.Idx) :
    framePath t q i 0 = (t,q.val) := by
  fin_cases i <;> simp [framePath,Hopf.spin_zero,End8.spinI_zero,spinJ_start]

theorem framePath_hasDerivAt (t : ℝ) (q : Label) (i : Koszul.Idx) :
    HasDerivAt (framePath t q i) (frameVelocity q i) 0 := by
  have h (v : Atlas.X) : HasDerivAt (fun s => Real.cos s • q.val + Real.sin s • v) v 0 := by
    have hd := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
      ((Real.hasDerivAt_sin 0).smul_const v)
    simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using hd
  have hk := Hopf.spin_hasDerivAt q 0
  rw [Hopf.spin_zero] at hk
  fin_cases i
  · exact ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk (hasDerivAt_const (0:ℝ) q.val)
  · exact (hasDerivAt_const (0:ℝ) t).prodMk hk
  · exact (hasDerivAt_const (0:ℝ) t).prodMk (h (End8.generatorI q.val))
  · exact (hasDerivAt_const (0:ℝ) t).prodMk (h (Gauge9.generatorJ q.val))

theorem frameVelocity_frame (q : Label) (i : Koszul.Idx) :
    Relabel.frame q (frameVelocity q i) = unitFrame i := by
  have h := Hopf.σ₀_unit q
  unfold Hopf.σ₀ at h
  fin_cases i <;> simp [Relabel.frame,Relabel.Frame.mk.injEq,unitFrame,frameVelocity,
    Hopf.σ₁,Hopf.σ₂,Hopf.σ₃,Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;>
    (repeat' apply And.intro) <;> first | ring1 | linear_combination h

theorem frameVelocity_tangent (q : Label) (i : Koszul.Idx) :
    Hopf.σ₀ q.val (frameVelocity q i).2 = 0 := by
  fin_cases i <;> simp [frameVelocity,Hopf.σ₀,Hopf.generator,End8.generatorI,
    Gauge9.generatorJ] <;> ring

private theorem frame_unique {q : Label} {u v : ℝ × Atlas.X}
    (hu : Hopf.σ₀ q.val u.2 = 0) (hv : Hopf.σ₀ q.val v.2 = 0)
    (e : Relabel.frame q u = Relabel.frame q v) : u = v := by
  rw [Relabel.frame,Relabel.frame,Relabel.Frame.mk.injEq] at e
  obtain ⟨h,h₃,h₁,h₂⟩ := e
  refine Prod.ext h (sub_eq_zero.mp (Hopf.σ_separate q (u.2-v.2) ?_ ?_ ?_ ?_))
  · simp only [Hopf.σ₀,Pi.sub_apply] at hu hv ⊢
    linear_combination hu - hv
  · simp only [Hopf.σ₁,Pi.sub_apply] at h₁ ⊢
    linear_combination h₁
  · simp only [Hopf.σ₂,Pi.sub_apply] at h₂ ⊢
    linear_combination h₂
  · simp only [Hopf.σ₃,Pi.sub_apply] at h₃ ⊢
    linear_combination h₃

section
open Atlas Relabel

theorem relabel_differentiable (c : Chart) {p : Atlas.X} (hw : w p ≠ 0) :
    DifferentiableAt ℝ (Relabel.inverse ∘ Hopf.ambientCoords c) p :=
  (unshift_smooth.differentiable (by simp) _).comp p
    ((Hopf.coord_smooth c hw).differentiableAt (by simp))

theorem relabel_tangent (c : Chart) {p : Atlas.X} (hw : w p ≠ 0) (v : Atlas.X) :
    Hopf.σ₀ ((Relabel.inverse ∘ Hopf.ambientCoords c) p).2
      (fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords c) p v).2 = 0 := by
  let γ : ℝ → Atlas.X := fun s => p + s • v
  let C := Relabel.inverse ∘ Hopf.ambientCoords c
  have hg : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hd := (relabel_differentiable c hn).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs := (ContinuousLinearMap.snd ℝ ℝ Atlas.X).hasFDerivAt.comp_hasDerivAt 0 hd
  have ht : Hopf.σ₀ (C (γ 0)).2 (fderiv ℝ C (γ 0) v).2 = 0 := by
    apply Hopf.σ₀_tangent (f := fun s => (C (γ s)).2) hs
    filter_upwards [hg.continuousAt.eventually
      (w_smooth.continuous.continuousAt.eventually_ne hn)] with s h
    exact Hopf.σ₀_unit (unshift (Hopf.time c (γ s)) (Hopf.label c (γ s) h))
  rw [h0] at ht
  exact ht

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

theorem relabel_recover :
    (Relabel.inverse ∘ Hopf.ambientCoords (cylinder.chart t q)) (cylinder.point t q) =
      (t,q.val) := by
  have hh : SamePoint (Hopf.chart (shift t q)) (Hopf.point (Hopf.ρ t) (shift t q))
      (cylinder.chart t q) (cylinder.point t q) := SamePoint.refl _ _
  rw [Function.comp_apply,Hopf.ambient_recover ht hh]
  exact congrArg (fun p : Label => (t,p.val)) (unshift_shift t q)

theorem frameVec_velocity (i : Koszul.Idx) :
    fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords (cylinder.chart t q))
      (cylinder.point t q) (frameVec t q i) = frameVelocity q i := by
  have hw : w (cylinder.point t q) ≠ 0 := Hopf.point_nonzero (Hopf.ρ_pos ht) (shift t q)
  have h := relabel_tangent (cylinder.chart t q) hw (frameVec t q i)
  rw [relabel_recover ht q] at h
  exact frame_unique h (frameVelocity_tangent q i)
    ((frameVec_derivative ht q i).trans (frameVelocity_frame q i).symm)

end


variable {t : ℝ} (ht : regular t) (q : Label)
include ht

/-- The image of each chart frame vector is the velocity of the indicated
trajectory in the regular cylinder, as an ambient vector. -/
theorem frameVec_path (i : Koszul.Idx) :
    fderiv ℝ (Relabel.inverse ∘ Hopf.ambientCoords (Relabel.cylinder.chart t q))
      (Relabel.cylinder.point t q) (frameVec t q i) = deriv (framePath t q i) 0 :=
  (frameVec_velocity ht q i).trans (framePath_hasDerivAt t q i).deriv.symm

theorem frameVelocity_dir (i : Koszul.Idx) {f : FieldOnCylinder} (hf : RegularField f)
    {F : ℝ × Atlas.X → ℝ} (hF : DifferentiableAt ℝ F (t,q.val))
    (he : ∀ r (p : Label), regular r → F (r,p.val) = f r p) :
    fderiv ℝ F (t,q.val) (frameVelocity q i) = atR ht q (Koszul.dir i (liftR hf)) := by
  have hs : DifferentiableAt ℝ F (framePath t q i 0) := by rw [framePath_zero]; exact hF
  have hd := (hs.hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt t q i)).deriv
  rw [framePath_zero] at hd
  fin_cases i
  · have hs := hF.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
    have hu : (fun r => F (r,q.val)) =ᶠ[𝓝 t] (fun r => f r q) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using he r q hr
    change fderiv ℝ F (t,q.val) (1,0) = atR ht q (D (liftR hf))
    rw [D_lift]
    exact hs.deriv.symm.trans hu.deriv_eq
  · change _ = atR ht q (U (liftR hf))
    rw [U_lift,← hd]
    change deriv (fun s => F (t,(Hopf.spin s q).val)) 0 = _
    simp only [he t _ ht]
    rfl
  · change _ = atR ht q (L (liftR hf))
    rw [L_lift,← hd]
    change deriv (fun s => F (t,(End8.spinI s q).val)) 0 = _
    simp only [he t _ ht]
    rfl
  · change _ = atR ht q (M (liftR hf))
    rw [M_lift,← hd]
    change deriv (fun s => F (t,(Gauge9.spinJ s q).val)) 0 = _
    simp only [he t _ ht]
    rfl

/-- Any differentiable ambient representative gives the same directional
derivative in the actual chart. -/
theorem frameVec_dir_local (i : Koszul.Idx) {f : FieldOnCylinder} (hf : RegularField f)
    {F : ℝ × Atlas.X → ℝ} (hF : DifferentiableAt ℝ F (t,q.val))
    (he : ∀ r (p : Label), regular r → F (r,p.val) = f r p) :
    fderiv ℝ (F ∘ Relabel.inverse ∘ Hopf.ambientCoords (Relabel.cylinder.chart t q))
      (Relabel.cylinder.point t q) (frameVec t q i) = atR ht q (Koszul.dir i (liftR hf)) := by
  have hw : Atlas.w (Relabel.cylinder.point t q) ≠ 0 :=
    Hopf.point_nonzero (Hopf.ρ_pos ht) (Relabel.shift t q)
  have h : DifferentiableAt ℝ F ((Relabel.inverse ∘
      Hopf.ambientCoords (Relabel.cylinder.chart t q)) (Relabel.cylinder.point t q)) := by
    rw [relabel_recover ht q]
    exact hF
  rw [fderiv_comp _ h (relabel_differentiable _ hw),ContinuousLinearMap.comp_apply,
    frameVec_velocity ht q i,relabel_recover ht q]
  exact frameVelocity_dir ht q i hf hF he

theorem frameVec_dir (i : Koszul.Idx) {f : FieldOnCylinder} (hf : RegularField f)
    {F : ℝ × Atlas.X → ℝ} (hF : ∀ p, regular p.1 → ContDiffAt ℝ ∞ F p)
    (he : ∀ r (p : Label), regular r → F (r,p.val) = f r p) :
    fderiv ℝ (F ∘ Relabel.inverse ∘ Hopf.ambientCoords (Relabel.cylinder.chart t q))
      (Relabel.cylinder.point t q) (frameVec t q i) = atR ht q (Koszul.dir i (liftR hf)) :=
  frameVec_dir_local ht q i hf ((hF _ ht).differentiableAt (by simp)) he

end Twisted.Geo
end


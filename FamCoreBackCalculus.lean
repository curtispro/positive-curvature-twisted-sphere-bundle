import FamCoreBackMatrix
/- Partial derivative rules for the affine coordinates used at each pole. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

variable {f g : X → ℝ}

lemma pd_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I4) (x : X) :
    partialD i (fun y => f y*g y) x = partialD i f x*g x+f x*partialD i g x := by
  have h := (along hf x (Atlas.e i)).fun_mul (along hg x (Atlas.e i))
  simpa [partialD] using (along (hf.mul hg) x (Atlas.e i)).unique h

lemma pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I4) (x : X) :
    partialD i (fun y => f y+g y) x = partialD i f x+partialD i g x := by
  exact (along (hf.add hg) x (Atlas.e i)).unique
    ((along hf x (Atlas.e i)).fun_add (along hg x (Atlas.e i)))

lemma pd_const (i : I4) (t : ℝ) : partialD i (fun _ => t) = fun _ => 0 := by
  ext; simp [partialD]

lemma pd_coord (i j : I4) (x : X) : partialD i (fun y => y j) x = Atlas.e i j :=
  (along (contDiff_apply ℝ ℝ j) x (Atlas.e i)).unique (hasDerivAt_pi.mp (line x (Atlas.e i)) j)

lemma pd_inner (v : X) (i : I4) :
    partialD i (fun x => innerF x v) = fun _ => innerF (Atlas.e i) v := by
  ext x
  unfold innerF
  simp (disch := fun_prop) only [pd_add,pd_mul,
    pd_coord,pd_const,mul_zero,add_zero]

lemma pd_area (v : X) (i : I4) :
    partialD i (fun x => areaF x v) = fun _ => areaF (Atlas.e i) v := by
  ext x
  have hh : (fun y => areaF y v) = fun y : X => y 2*v 3+y 3*(-v 2) := by
    ext; unfold areaF;ring
  rw [hh]
  simp (disch := fun_prop) only [pd_add,pd_mul,
    pd_coord,pd_const,mul_zero,add_zero,areaF]
  ring

lemma pd_norm2 (i : I4) :
    partialD i norm2 = fun y => 2*innerF y (Atlas.e i) := by
  ext x
  unfold norm2
  simp (disch := fun_prop) only [sq,pd_add,pd_mul,
    pd_coord,innerF]
  ring

lemma pd_scale (c : Chart) (i : I4) :
    partialD i (scale c) = fun x => 2*P c i x := by
  ext x
  have h := lam_smooth c
  have hh := lam_pos c x
  unfold P radial slope
  have he : scale c = fun x => 4*(lam c x*lam c x) := by ext; rw [scale,sq]
  rw [he,pd_mul contDiff_const (h.mul h),pd_mul h h,pd_const]
  unfold partialD
  field_simp
  ring

lemma pd_swap (hf : ContDiff ℝ ∞ f) (x : X) (i j : I4) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have hd := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold partialD
  rw [(hd.clm_apply (hasFDerivAt_const (Atlas.e j) x)).fderiv,
    (hd.clm_apply (hasFDerivAt_const (Atlas.e i) x)).fderiv]
  simpa using ((contDiff_infty.mp hf 2).contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) (Atlas.e i) (Atlas.e j)

lemma pd2_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : I4) (x : X) :
    partialD j (partialD i (fun y => f y+g y)) x =
      partialD j (partialD i f) x+partialD j (partialD i g) x := by
  rw [funext (pd_add hf hg i),pd_add (CoreRow.pd_cont hf i) (CoreRow.pd_cont hg i)]

lemma pd2_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : I4) (x : X) :
    partialD j (partialD i (fun y => f y*g y)) x =
    partialD j (partialD i f) x*g x+partialD i f x * partialD j g x+
      (partialD j f x * partialD i g x + f x*partialD j (partialD i g) x) := by
  have h₁ := CoreRow.pd_cont hf i
  have h₂ := CoreRow.pd_cont hg i
  rw [funext (pd_mul hf hg i),pd_add (h₁.mul hg) (hf.mul h₂),pd_mul h₁ hg,pd_mul hf h₂]

end Twisted.Metric10.CoreBack
end

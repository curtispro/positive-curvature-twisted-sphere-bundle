import FamRealMetricFamily

/-! Equality of coordinate two-jets and its behavior under polarizing
    quadratic expressions, perturbing the metric and taking curvature. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Metric10
open Atlas Filter Topology
open scoped ContDiff

structure JetEq (x : X) (f g : X → ℝ) : Prop where
  left : ContDiff ℝ ∞ f
  right : ContDiff ℝ ∞ g
  eq : f x = g x
  d : ∀ i, partialD i f x = partialD i g x
  dd : ∀ i j, partialD j (partialD i f) x = partialD j (partialD i g) x

namespace JetEq
variable {x : X} {f g h k : X → ℝ}

private theorem pd_diff (h : ContDiff ℝ ∞ f) (i : I4) :
    Differentiable ℝ (partialD i f) :=
  ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const _)

private theorem pd_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : X) :
    partialD i (fun y => f y * g y) p =
      f p * partialD i g p + g p * partialD i f p := by
  unfold partialD
  rw [fderiv_fun_mul (hf p) (hg p)]
  rfl

private theorem pd_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : X) :
    partialD i (fun y => f y + g y) p = partialD i f p + partialD i g p := by
  unfold partialD
  rw [fderiv_fun_add (hf p) (hg p)]
  rfl

private theorem pd2_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : I4) (p : X) :
    partialD j (partialD i (fun y => f y * g y)) p =
      f p * partialD j (partialD i g) p + partialD i g p * partialD j f p +
      (g p * partialD j (partialD i f) p + partialD i f p * partialD j g p) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  rw [funext (pd_mul df dg i),pd_add (df.fun_mul (pd_diff hg i)) (dg.fun_mul (pd_diff hf i)),
    pd_mul df (pd_diff hg i),pd_mul dg (pd_diff hf i)]

theorem refl (x : X) (hf : ContDiff ℝ ∞ f) : JetEq x f f :=
  ⟨hf,hf,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem add (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y + h y) (fun y => g y + k y) := by
  have df := a.left.differentiable (by simp)
  have dg := a.right.differentiable (by simp)
  have dh := b.left.differentiable (by simp)
  have dk := b.right.differentiable (by simp)
  refine ⟨a.left.add b.left,a.right.add b.right,by rw [a.eq,b.eq],?_,?_⟩
  · intro i
    rw [pd_add df dh,pd_add dg dk,a.d,b.d]
  · intro i j
    rw [funext (pd_add df dh i),funext (pd_add dg dk i),
      pd_add (pd_diff a.left i) (pd_diff b.left i),
      pd_add (pd_diff a.right i) (pd_diff b.right i),a.dd,b.dd]

theorem mul (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y * h y) (fun y => g y * k y) := by
  refine ⟨a.left.mul b.left,a.right.mul b.right,by rw [a.eq,b.eq],?_,?_⟩
  · intro i
    rw [pd_mul (a.left.differentiable (by simp)) (b.left.differentiable (by simp)),
      pd_mul (a.right.differentiable (by simp)) (b.right.differentiable (by simp)),
      a.eq,b.eq,a.d,b.d]
  · intro i j
    rw [pd2_mul a.left b.left,pd2_mul a.right b.right]
    simp only [a.eq,b.eq,a.d,b.d,a.dd,b.dd]

theorem sub (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y - h y) (fun y => g y - k y) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using
    a.add ((refl x (contDiff_const (c := (-1 : ℝ)))).mul b)

theorem congr (a : JetEq x f g) (hh : ContDiff ℝ ∞ h) (ha : h =ᶠ[𝓝 x] f) :
    JetEq x h g := by
  refine ⟨hh,a.right,ha.eq_of_nhds.trans a.eq,?_,?_⟩
  · intro i
    rw [← a.d,partialD,partialD,ha.fderiv_eq]
  · intro i j
    have hd : partialD i h =ᶠ[𝓝 x] partialD i f := by
      filter_upwards [ha.fderiv (𝕜 := ℝ)] with z hz
      rw [partialD,partialD,hz]
    rw [← a.dd]
    exact congrArg (fun d : X →L[ℝ] ℝ => d (Atlas.e j)) (hd.fderiv_eq (𝕜 := ℝ))

theorem triple (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hf₀ : f x = 0) (hg₀ : g x = 0) (hh₀ : h x = 0) :
    JetEq x (fun y => f y * g y * h y) (fun _ => 0) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have dh := hh.differentiable (by simp)
  have dz (i : I4) : partialD i (fun _ => 0) = 0 := by
    funext u
    simp [partialD]
  refine ⟨(hf.mul hg).mul hh,contDiff_const,by rw [hf₀,zero_mul,zero_mul],?_,?_⟩
  · intro i
    rw [pd_mul (df.fun_mul dg) dh,dz]
    simp [hf₀,hh₀]
  · intro i j
    rw [pd2_mul (hf.mul hg) hh,dz]
    simp [pd_mul df dg,hf₀,hg₀,hh₀,Pi.zero_def,dz]
end JetEq

def Jets (g k : Atlas.Tensor) (c : Chart) (x : X) : Prop :=
  ∀ i j, JetEq x (fun y => g c y i j) (fun y => k c y i j)

namespace Jets
variable {g k : Atlas.Tensor} {c : Chart} {x : X}

theorem matrices (he : Jets g k c x) :
    g c x = k c x ∧ dg g c x = dg k c x ∧ ddg g c x = ddg k c x :=
  ⟨funext fun i => funext fun j => (he i j).eq,
    funext fun i => funext fun j => funext fun l => (he i j).d l,
    funext fun i => funext fun j => funext fun l => funext fun m => (he i j).dd l m⟩

theorem deform (he : Jets g k c x) {h r : Atlas.Tensor}
    (hh : Variation h) (hr : Variation r) (s : ℝ) :
    Jets (family g h r s) (family k h r s) c x := by
  intro i j
  exact ((he i j).add (JetEq.refl x (contDiff_const.mul
    (contDiff_infty.mpr (hh.smooth c i j))))).add (JetEq.refl x (contDiff_const.mul
    (contDiff_infty.mpr (hr.smooth c i j))))

theorem curvature_eq (he : Jets g k c x) :
    curvature g (inverseField g) c x = curvature k (inverseField k) c x := by
  obtain ⟨h,h₁,h₂⟩ := he.matrices
  have hi : inverseField g c x = inverseField k c x := by
    unfold inverseField matrixAt
    rw [h]
  funext i j l m
  simp only [curvature,contract,christoffel,h₂,h₁,hi]

theorem sectional_eq (he : Jets g k c x) (u v : X) :
    sectionalAt g (inverseField g) c x u v = sectionalAt k (inverseField k) c x u v := by
  simp only [sectionalAt,he.curvature_eq,areaSquared,eval,he.matrices.1]

theorem section_eq (he : Jets g k c x) {h r : Atlas.Tensor}
    (hh : Variation h) (hr : Variation r) (u v : X) :
    frameSection g h r c (x,u,v) = frameSection k h r c (x,u,v) :=
  funext fun s => (he.deform hh hr s).sectional_eq u v

end Jets
end Twisted.Metric10
end

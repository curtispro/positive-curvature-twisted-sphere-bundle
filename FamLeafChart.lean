import FamLeafParallel
import FamRealMetricField
import FamStrictShift

/-! A full-rank local parametrization whose first two axes are the
radial and deformed geodesic fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
open scoped ContDiff
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

def label (a p : ℝ) (q : Label) (x : X) : Label :=
  flow a p (x 1) (End8.spinI (x 2) (Gauge9.spinJ (x 3) q))

def coord (a p t : ℝ) (q : Label) (x : X) : Params := (t+x 0,(label a p q x).val)

def mapAt (A : ℝ → Label ≃ Label) (c : Chart) (a p t : ℝ) (q : Label) :=
  fixedMap A c ∘ coord a p t q

@[simp] theorem j0 (q : Label) : Gauge9.spinJ 0 q = q := by
  apply Subtype.ext
  simp [Gauge9.spinJ,Gauge9.rotateJ]

@[simp] theorem label_zero (a p : ℝ) (q : Label) : label a p q 0 = q := by
  simp [label,End8.spinI_zero,start]

@[simp] theorem coord_zero (a p t : ℝ) (q : Label) : coord a p t q 0 = (t,q.val) := by
  simp [coord]

@[simp] theorem label_sheet (a p r s : ℝ) (q : Label) :
    label a p q (sheet r s) = flow a p s q := by
  simp [label,sheet,e,End8.spinI_zero]

theorem smooth (ha : 0 < a) (p t : ℝ) (q : Label) :
    ContDiff ℝ ∞ (coord a p t q) := by
  have hj : ContDiff ℝ ∞ (fun x : X => (Gauge9.spinJ (x 3) q).val) := by
    change ContDiff ℝ ∞ (fun x : X => Gauge9.rotateJ (x 3) q.val)
    unfold Gauge9.rotateJ
    fun_prop
  have hi := End8.rotateI_smooth.comp (f:=fun x : X =>
    (x 2,(Gauge9.spinJ (x 3) q).val)) ((contDiff_apply ℝ ℝ 2).prodMk hj)
  have hu := (contDiff_infty.mpr (Schedule.Spin.F_smooth ha p)).comp (f:=fun x : X =>
    (x 1,(End8.spinI (x 2) (Gauge9.spinJ (x 3) q)).val)) ((contDiff_apply ℝ ℝ 1).prodMk hi)
  exact (show ContDiff ℝ ∞ (fun x : X => t+x 0) by fun_prop).prodMk hu

def Valid (A : ℝ → Label ≃ Label) (c : Chart) (a p t : ℝ) (q : Label) (x : X) :=
  regular (t+x 0) ∧ Hopf.primary c.1 (A (t+x 0) (label a p q x)).val ≠ 0

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "z" => (coord a p t q)

include ha hf in
theorem Valid.near {x : X} (hx : Valid A c a p t q x) : ∀ᶠ y in 𝓝 x, Valid A c a p t q y := by
  have h := (smooth ha p t q).continuous.continuousAt (x:=x)
  have he := (forwardExt_smooth hf hx.1 (label a p q x)).continuousAt.comp (f:=z) h
  have hn := (Hopf.primary_smooth c.1).continuous.continuousAt.comp he
  simp only [Function.comp_def,coord,forwardExt_eq] at hn
  exact (h.fst.eventually (Ioo_mem_nhds hx.1.1 hx.1.2)).and (hn.eventually_ne hx.2)

include ha hf hi in
theorem Valid.point {x : X} (hx : Valid A c a p t q x) :
    SamePoint ((Cyl).chart (t+x 0) (label a p q x)) ((Cyl).point (t+x 0) (label a p q x)) c (F x) := by
  rw [mapAt,Function.comp_apply,coord,fixedMap_eq]
  exact parameter_rep (q:=A (t+x 0) (label a p q x)) hx.1 hx.2

include ha hf hi in
theorem Valid.smooth {x : X} (hx : Valid A c a p t q x) : ContDiffAt ℝ ∞ F x := by
  have h : z x ∈ frameDomain Cyl c :=
    ⟨label a p q x,rfl,hx.1,(samePoint_iff_change.mp (hx.point ha hf hi)).1⟩
  exact ((angular ha p hf hi).fixedMap_smooth hf h).comp x (LeafChart.smooth ha p t q).contDiffAt

include ha hf hi in
theorem Valid.recover {x : X} (hx : Valid A c a p t q x) :
    inverseMap A c (F x) = z x :=
  (angular ha p hf hi).inverseMap_recover hx.1 (hx.point ha hf hi)

include ha hf hi in
theorem Valid.nonzero {x : X} (hx : Valid A c a p t q x) : Atlas.w (F x) ≠ 0 :=
  (angular ha p hf hi).nonzero hx.1 (hx.point ha hf hi)

include ha hf hi in
theorem Valid.velocity {x : X} (hx : Valid A c a p t q x) (v : X) :
    fderiv ℝ (inverseMap A c) (F x) (transD F x v) = fderiv ℝ z x v := by
  have he : inverseMap A c ∘ F =ᶠ[𝓝 x] z :=
    (hx.near ha hf).mono fun _ hy => hy.recover ha hf hi
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((inverseMap_smooth hi c (hx.nonzero ha hf hi)).differentiableAt (by simp))
    ((hx.smooth ha hf hi).differentiableAt (by simp))] at hd
  exact congrArg (fun L : X →L[ℝ] Params => L v) hd

end Twisted.LeafChart
end

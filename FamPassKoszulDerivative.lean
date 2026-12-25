import FamPassKoszulBase

/-! Differentiate the metric and the lowered connection in an arbitrary
moving frame in one chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology
open scoped ContDiff

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart} {M : Entries}

structure Scalar (E : Fields) (i : I4) (x : X) (f : X → ℝ) (r : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : dir E i f x = r

namespace Scalar
variable {i : I4} {f k : X → ℝ} {a b : ℝ}

theorem add (hf : Scalar E i x f a) (hg : Scalar E i x k b) :
    Scalar E i x (fun y => f y + k y) (a+b) := by
  refine ⟨hf.diff.fun_add hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold dir
  rw [fderiv_fun_add hf.diff hg.diff]
  rfl

theorem sub (hf : Scalar E i x f a) (hg : Scalar E i x k b) :
    Scalar E i x (fun y => f y - k y) (a-b) := by
  refine ⟨hf.diff.fun_sub hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold dir
  rw [fderiv_fun_sub hf.diff hg.diff]
  rfl

theorem half (hf : Scalar E i x f a) : Scalar E i x (fun y => f y / 2) (a/2) := by
  simp only [div_eq_mul_inv]
  refine ⟨hf.diff.mul_const _,?_⟩
  rw [← hf.eq]
  unfold dir
  rw [fderiv_fun_mul hf.diff (differentiableAt_const _)]
  simp [mul_comm]

end Scalar

section Derivs
variable {U V W : X → X} (hg : IsMetric g h) (c : Chart) (E : Fields) (i : I4)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)

include hg hU hV in
theorem Dmetric :
    Scalar E i x (fun y => coordinateForm g c y (U y) (V y))
      (firstD g c x (U x) (V x) (E i x) +
        coordinateForm g c x (dir E i U x) (V x) +
        coordinateForm g c x (U x) (dir E i V x)) := by
  have hd := (((hg.coordinateForm_smooth c).differentiable (by simp) x).hasFDerivAt.clm_apply
    hU.hasFDerivAt).clm_apply hV.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  unfold dir
  rw [hd.fderiv]
  simp [firstD]
  ring

include hg hU hV hW in
theorem Dfirst :
    Scalar E i x (fun y => firstD g c y (U y) (V y) (W y))
      (secondD g c x (U x) (V x) (W x) (E i x) +
       firstD g c x (U x) (V x) (dir E i W x) +
       firstD g c x (dir E i U x) (V x) (W x) +
       firstD g c x (U x) (dir E i V x) (W x)) := by
  have hh := ((hg.coordinateForm_smooth c).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have hd := ((((hh x).hasFDerivAt).clm_apply hW.hasFDerivAt).clm_apply
    hU.hasFDerivAt).clm_apply hV.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  unfold dir firstD
  rw [hd.fderiv]
  simp [secondD]
  ring

include hg hU hV hW in
theorem Dgamma :
    Scalar E i x (fun y => mixedGamma g c y (U y) (V y) (W y))
      (PacketChart.dChrist g c x (U x) (V x) (W x) (E i x) +
       mixedGamma g c x (dir E i U x) (V x) (W x) +
       mixedGamma g c x (U x) (dir E i V x) (W x) +
       mixedGamma g c x (U x) (V x) (dir E i W x)) := by
  have h₁ := Dfirst hg c E i hV hW hU
  have h₂ := Dfirst hg c E i hU hW hV
  have h₃ := Dfirst hg c E i hU hV hW
  convert ((h₁.add h₂).sub h₃).half using 1
  unfold mixedGamma PacketChart.dChrist
  ring

end Derivs

variable (hg : IsMetric g h) (H : LocalFrame E B x) (hm : Reads g c E M x)

include hg H hm in
theorem entry (i j k : I4) :
    dir E i (M j k) x =
      firstD g c x (E j x) (E k x) (E i x) +
        coordinateForm g c x (dir E i (E j) x) (E k x) +
        coordinateForm g c x (E j x) (dir E i (E k) x) := by
  have he : M j k =ᶠ[𝓝 x] fun y => coordinateForm g c y (E j y) (E k y) := by
    filter_upwards [hm] with y hy
    rw [coordinateForm_eval,hy]
  refine Eq.trans ?_ (Dmetric hg c E i (H.diff j) (H.diff k)).eq
  unfold dir
  rw [he.fderiv_eq]

include H hm in
theorem bracket (i j k : I4) :
    (∑ r, B j k r x * M i r x) =
      coordinateForm g c x (E i x) (dir E j (E k) x) -
      coordinateForm g c x (E i x) (dir E k (E j) x) := by
  rw [← map_sub,H.bracket.self_of_nhds j k,map_sum]
  simp only [map_smul,smul_eq_mul,coordinateForm_eval,hm.self_of_nhds]

include hg H hm in
theorem lower_eq (i j k : I4) : lower E B M i j k x = symb g c E i j k x := by
  simp only [lower,entry hg H hm,bracket H hm,symb,mixedGamma,form_symm hg c x]
  ring

include hg H hm in
theorem lower_dir (i j l k : I4) :
    dir E i (lower E B M j l k) x =
      PacketChart.dChrist g c x (E j x) (E l x) (E k x) (E i x) +
      mixedGamma g c x (dir E i (E j) x) (E l x) (E k x) +
      mixedGamma g c x (E j x) (dir E i (E l) x) (E k x) +
      mixedGamma g c x (E j x) (E l x) (dir E i (E k) x) +
      (firstD g c x (dir E j (E l) x) (E k x) (E i x) +
        coordinateForm g c x (dir E i (dir E j (E l)) x) (E k x) +
        coordinateForm g c x (dir E j (E l) x) (dir E i (E k) x)) := by
  have he : lower E B M j l k =ᶠ[𝓝 x] symb g c E j l k := by
    filter_upwards [H.near,Filter.Eventually.eventually_nhds hm] with y hy hm'
    exact lower_eq hg hy hm' j l k
  refine Eq.trans ?_ ((Dgamma hg c E i (H.diff j) (H.diff l) (H.diff k)).add
    (Dmetric hg c E i (H.dir_diff j l) (H.diff k))).eq
  unfold dir
  rw [he.fderiv_eq]
  rfl

end Twisted.Atlas.Moving
end


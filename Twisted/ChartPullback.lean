import Twisted.ChartTensors

/-! Directional chain rules for the first and second derivatives of the
metric evaluated in the charts of the ruled surface. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Filter Topology
open scoped ContDiff

variable {g h : Tensor} {c d : Chart} {p : X} {F : X → X}

def transD (F : X → X) (p a : X) : X := fderiv ℝ F p a
def transH (F : X → X) (p a b : X) : X := fderiv ℝ (fderiv ℝ F) p a b
def transT (F : X → X) (p a b t : X) : X := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) p a b t

private theorem dF_diff (hf : ContDiffAt ℝ 3 F p) : DifferentiableAt ℝ (fderiv ℝ F) p :=
  (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)

private theorem ddF_diff (hf : ContDiffAt ℝ 3 F p) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) p :=
  ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    le_rfl

private theorem diff_transD (hf : ContDiffAt ℝ 3 F p) (a : X) :
    DifferentiableAt ℝ (fun y => transD F y a) p :=
  (dF_diff hf).clm_apply (differentiableAt_const _)

private theorem diff_transH (hf : ContDiffAt ℝ 3 F p) (a b : X) :
    DifferentiableAt ℝ (fun y => transH F y a b) p :=
  ((ddF_diff hf).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)

theorem transD_deriv (hf : ContDiffAt ℝ 3 F p) (a w : X) :
    fderiv ℝ (fun y => transD F y a) p w = transH F p w a := by
  unfold transD transH
  rw [((dF_diff hf).hasFDerivAt.clm_apply (hasFDerivAt_const a p)).fderiv]
  simp

theorem transH_deriv (hf : ContDiffAt ℝ 3 F p) (a b w : X) :
    fderiv ℝ (fun y => transH F y a b) p w = transT F p w a b := by
  unfold transH transT
  rw [(((ddF_diff hf).hasFDerivAt.clm_apply (hasFDerivAt_const a p)).clm_apply
    (hasFDerivAt_const b p)).fderiv]
  simp

theorem transH_swap (hf : ContDiffAt ℝ 3 F p) (a b : X) :
    transH F p a b = transH F p b a :=
  hf.isSymmSndFDerivAt (by norm_num) a b

theorem transT_swap12 (hf : ContDiffAt ℝ 3 F p) (a b t : X) :
    transT F p a b t = transT F p b a t :=
  congrArg (fun L : X →L[ℝ] X => L t)
    ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) a b)

theorem transT_swap23 (hf : ContDiffAt ℝ 3 F p) (a b t : X) :
    transT F p a b t = transT F p a t b := by
  have he : (fun y => transH F y b t) =ᶠ[𝓝 p] (fun y => transH F y t b) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact transH_swap hy b t
  rw [← transH_deriv hf, ← transH_deriv hf, he.fderiv_eq]

theorem form_symm (hg : IsMetric g h) (c : Chart) (p a b : X) :
    coordinateForm g c p a b = coordinateForm g c p b a := by
  rw [coordinateForm_eval, coordinateForm_eval, hg.eval_symm]

private theorem form_diff (hg : IsMetric g h) (c : Chart) (p : X) :
    DifferentiableAt ℝ (coordinateForm g c) p :=
  (hg.coordinateForm_smooth c).differentiable (by simp) p

private theorem formD_diff (hg : IsMetric g h) (c : Chart) (p : X) :
    DifferentiableAt ℝ (fderiv ℝ (coordinateForm g c)) p :=
  ((contDiff_infty.mp (hg.coordinateForm_smooth c) 2).fderiv_right (m := 1) (by norm_num)).differentiable le_rfl p

private theorem form_dir (hg : IsMetric g h) (c : Chart) (p a b w : X) :
    fderiv ℝ (fun y => coordinateForm g c y a b) p w = firstD g c p a b w := by
  rw [(((form_diff hg c p).hasFDerivAt.clm_apply (hasFDerivAt_const a p)).clm_apply
    (hasFDerivAt_const b p)).fderiv]
  simp [firstD]

theorem firstD_swap (hg : IsMetric g h) (c : Chart) (p a b w : X) :
    firstD g c p a b w = firstD g c p b a w := by
  rw [← form_dir hg, ← form_dir hg,
    show (fun y => coordinateForm g c y a b) = (fun y => coordinateForm g c y b a)
      from funext (fun y => form_symm hg c y a b)]

private theorem firstD_dir (hg : IsMetric g h) (c : Chart) (p a b w z : X) :
    fderiv ℝ (fun y => firstD g c y a b w) p z = secondD g c p a b w z := by
  unfold firstD
  rw [((((formD_diff hg c p).hasFDerivAt.clm_apply (hasFDerivAt_const w p)).clm_apply
    (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv]
  simp [secondD]

private theorem form_pull_diff (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun y => coordinateForm g d (F y) (A y) (B y)) p :=
  (((form_diff hg d (F p)).comp p hf).clm_apply ha).clm_apply hb

private theorem form_pull_dir (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) (w : X) :
    fderiv ℝ (fun y => coordinateForm g d (F y) (A y) (B y)) p w =
      firstD g d (F p) (A p) (B p) (transD F p w) +
      coordinateForm g d (F p) (fderiv ℝ A p w) (B p) +
      coordinateForm g d (F p) (A p) (fderiv ℝ B p w) := by
  have hs := ((((form_diff hg d (F p)).hasFDerivAt.comp p hf.hasFDerivAt).clm_apply
    ha.hasFDerivAt).clm_apply hb.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hs
  rw [hs]
  simp [firstD, transD]
  ring

private theorem firstD_pull_diff (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B W : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p)
    (hw : DifferentiableAt ℝ W p) :
    DifferentiableAt ℝ (fun y => firstD g d (F y) (A y) (B y) (W y)) p :=
  ((((formD_diff hg d (F p)).comp p hf).clm_apply hw).clm_apply ha).clm_apply hb

private theorem firstD_pull_dir (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B W : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p)
    (hw : DifferentiableAt ℝ W p) (z : X) :
    fderiv ℝ (fun y => firstD g d (F y) (A y) (B y) (W y)) p z =
      secondD g d (F p) (A p) (B p) (W p) (transD F p z) +
      firstD g d (F p) (A p) (B p) (fderiv ℝ W p z) +
      firstD g d (F p) (fderiv ℝ A p z) (B p) (W p) +
      firstD g d (F p) (A p) (fderiv ℝ B p z) (W p) := by
  have hs := (((((formD_diff hg d (F p)).hasFDerivAt.comp p hf.hasFDerivAt).clm_apply
    hw.hasFDerivAt).clm_apply ha.hasFDerivAt).clm_apply hb.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hs
  unfold firstD
  rw [hs]
  simp [secondD, transD]
  ring

def PreservesForm (g : Tensor) (c d : Chart) (F : X → X) (p : X) : Prop :=
  ∀ᶠ y in 𝓝 p, ∀ a b : X, coordinateForm g c y a b =
    coordinateForm g d (F y) (transD F y a) (transD F y b)

theorem Compatible.preservesForm (hg : Compatible g) (ho : overlap c d p) :
    PreservesForm g c d (chartChange c d) p := by
  filter_upwards [(overlap_isOpen c d).mem_nhds ho] with y hy a b
  rw [coordinateForm_eval, coordinateForm_eval]
  exact hg.on_overlap hy a b

theorem firstD_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (a b w : X) :
    firstD g c p a b w =
      firstD g d (F p) (transD F p a) (transD F p b) (transD F p w) +
      coordinateForm g d (F p) (transH F p w a) (transD F p b) +
      coordinateForm g d (F p) (transD F p a) (transH F p w b) := by
  have heq : (fun y => coordinateForm g c y a b) =ᶠ[𝓝 p]
      (fun y => coordinateForm g d (F y) (transD F y a) (transD F y b)) :=
    he.mono fun y hy => hy a b
  rw [← form_dir hg, heq.fderiv_eq, form_pull_dir hg d (hf.differentiableAt (by norm_num))
    (diff_transD hf a) (diff_transD hf b), transD_deriv hf, transD_deriv hf]

theorem secondD_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (a b w z : X) :
    let L := transD F p
    let H := transH F p
    let T := transT F p
    let G := coordinateForm g d (F p)
    let D := firstD g d (F p)
    secondD g c p a b w z =
      secondD g d (F p) (L a) (L b) (L w) (L z) +
      D (L a) (L b) (H z w) + D (H z a) (L b) (L w) + D (L a) (H z b) (L w) +
      (D (H w a) (L b) (L z) + G (T z w a) (L b) + G (H w a) (H z b)) +
      (D (L a) (H w b) (L z) + G (H z a) (H w b) + G (L a) (T z w b)) := by
  have hd := hf.differentiableAt (by norm_num)
  have ha := diff_transD hf a
  have hb := diff_transD hf b
  have hw := diff_transD hf w
  have hwa := diff_transH hf w a
  have hwb := diff_transH hf w b
  have hsum := (((firstD_pull_diff hg d hd ha hb hw).hasFDerivAt.fun_add
    (form_pull_diff hg d hd hwa hb).hasFDerivAt).fun_add
    (form_pull_diff hg d hd ha hwb).hasFDerivAt).fderiv
  have heq : (fun y => firstD g c y a b w) =ᶠ[𝓝 p]
      (fun y => firstD g d (F y) (transD F y a) (transD F y b) (transD F y w) +
        coordinateForm g d (F y) (transH F y w a) (transD F y b) +
        coordinateForm g d (F y) (transD F y a) (transH F y w b)) := by
    unfold PreservesForm at he
    filter_upwards [he.eventually_nhds, hf.eventually (by simp)] with y hy hy'
    exact firstD_change hg hy' hy a b w
  dsimp only
  rw [← firstD_dir hg, heq.fderiv_eq, hsum]
  simp only [ContinuousLinearMap.add_apply, firstD_pull_dir hg d hd ha hb hw,
    form_pull_dir hg d hd hwa hb, form_pull_dir hg d hd ha hwb, transD_deriv hf, transH_deriv hf]

theorem mixedGamma_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (a b w : X) :
    mixedGamma g c p a b w =
      mixedGamma g d (F p) (transD F p a) (transD F p b) (transD F p w) +
        coordinateForm g d (F p) (transD F p w) (transH F p a b) := by
  simp only [mixedGamma, firstD_change hg hf he]
  rw [transH_swap hf b a, transH_swap hf w a, transH_swap hf w b,
    form_symm hg d (F p) (transH F p a b) (transD F p w),
    form_symm hg d (F p) (transH F p a w) (transD F p b)]
  ring

end Twisted.Atlas
end

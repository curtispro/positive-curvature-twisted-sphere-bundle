import Twisted.ChartCurvature

/-! First and second derivatives of the induced metric on a parameterized
surface. The map can have rank two. No extension to a change of chart
or inverse map is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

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


def coeff (g : Tensor) (d : Chart) (F : X → X) (a b y : X) :=
  coordinateForm g d (F y) (transD F y a) (transD F y b)

def D₁ (g : Tensor) (d : Chart) (F : X → X) (p a b w : X) : ℝ :=
  fderiv ℝ (coeff g d F a b) p w

def D₂ (g : Tensor) (d : Chart) (F : X → X) (p a b w z : X) : ℝ :=
  fderiv ℝ (fun y => D₁ g d F y a b w) p z

theorem pull_first (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (a b w : X) :
    D₁ g d F p a b w =
      firstD g d (F p) (transD F p a) (transD F p b) (transD F p w) +
      coordinateForm g d (F p) (transH F p w a) (transD F p b) +
      coordinateForm g d (F p) (transD F p a) (transH F p w b) := by
  unfold D₁ coeff
  rw [form_pull_dir hg d (hf.differentiableAt (by norm_num))
    (diff_transD hf a) (diff_transD hf b), transD_deriv hf, transD_deriv hf]

theorem pull_second (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (a b w z : X) :
    let L := transD F p
    let H := transH F p
    let T := transT F p
    let G := coordinateForm g d (F p)
    let D := firstD g d (F p)
    D₂ g d F p a b w z =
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
  have heq : (fun y => D₁ g d F y a b w) =ᶠ[𝓝 p]
      (fun y => firstD g d (F y) (transD F y a) (transD F y b) (transD F y w) +
        coordinateForm g d (F y) (transH F y w a) (transD F y b) +
        coordinateForm g d (F y) (transD F y a) (transH F y w b)) := by
    filter_upwards [hf.eventually (by simp)] with y hy'
    exact pull_first hg hy' a b w
  dsimp only
  rw [D₂, heq.fderiv_eq, hsum]
  simp only [ContinuousLinearMap.add_apply, firstD_pull_dir hg d hd ha hb hw,
    form_pull_dir hg d hd hwa hb, form_pull_dir hg d hd ha hwb, transD_deriv hf, transH_deriv hf]


def accel (g h : Tensor) (d : Chart) (F : X → X) (p a b : X) :=
  gammaVec g h d (F p) (transD F p a) (transD F p b) + transH F p a b

theorem accel_pair (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (a b w : X) :
    coordinateForm g d (F p) (transD F p w) (accel g h d F p a b) =
    (D₁ g d F p b w a + D₁ g d F p a w b - D₁ g d F p a b w) / 2 := by
  simp only [accel, map_add, gammaVec_pair hg, mixedGamma, pull_first hg hf]
  rw [transH_swap hf b a, transH_swap hf w a, transH_swap hf w b,
    form_symm hg d (F p) (transH F p a b) (transD F p w),
    form_symm hg d (F p) (transH F p a w) (transD F p b)]
  ring

def pair (g h : Tensor) (d : Chart) (F : X → X) (p a b i j : X) :=
  coordinateForm g d (F p) (accel g h d F p i j) (accel g h d F p a b)

theorem pair_expand (hg : IsMetric g h) (a b i j : X) :
    let L := transD F p
    let H := transH F p
    pair g h d F p a b i j =
      gammaPair g h d (F p) (L a) (L b) (L i) (L j) +
      mixedGamma g d (F p) (L a) (L b) (H i j) +
      mixedGamma g d (F p) (L i) (L j) (H a b) +
      coordinateForm g d (F p) (H i j) (H a b) := by
  simp only [pair, accel, map_add, ContinuousLinearMap.add_apply, gammaVec_pair hg, gammaPair]
  rw [form_symm hg d _ (gammaVec _ _ _ _ _ _) (transH _ _ _ _),gammaVec_pair hg]
  ring

def intrinsic (g : Tensor) (d : Chart) (F : X → X) (p i j : X) :=
  (D₂ g d F p j i i j + D₂ g d F p i j j i -
   D₂ g d F p j j i i - D₂ g d F p i i j j) / 2

theorem gauss (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p) (i j : X) :
    let L := transD F p
    curvLin g d (F p) (L i) (L j) (L i) (L j) +
      curvQuad g h d (F p) (L i) (L j) (L i) (L j) =
    intrinsic g d F p i j + pair g h d F p i j j i - pair g h d F p i i j j := by
  simp only [curvLin,curvQuad,intrinsic,pull_second hg hf,pair_expand hg]
  simp only [mixedGamma,transH_swap hf, transT_swap12 hf, transT_swap23 hf,
    form_symm hg d (F p),firstD_swap hg d (F p)]
  ring

end Twisted.Atlas.Leaf
end

import Twisted.EndTransfer
import Twisted.JointSection

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Coordinate expansions of the first and second derivatives of a metric.
The four-slot expansion uses multilinearity before taking the diagonal
sectional contraction. -/
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

namespace Twisted.Atlas
variable {g h : Tensor}

theorem sum_basis (u : X) : (∑ i : I4, u i • e i) = u := by
  funext j
  simp [Finset.sum_apply, e]

private theorem fderiv_fixed_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → X →L[ℝ] E} {p : X} (hf : DifferentiableAt ℝ F p) (a w : X) :
    fderiv ℝ (fun y => F y a) p w = fderiv ℝ F p w a := by
  rw [fderiv_clm_apply hf (differentiableAt_const a)]
  simp

private theorem fixed_apply_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → X →L[ℝ] E} {p : X} (hf : DifferentiableAt ℝ F p) (a : X) :
    DifferentiableAt ℝ (fun y => F y a) p :=
  hf.clm_apply (differentiableAt_const _)

theorem firstD_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j a : I4) :
    firstD g c p (e i) (e j) (e a) = dg g c p i j a := by
  have hf := (hg.coordinateForm_smooth c).differentiable (by simp) p
  have he : (fun y => g c y i j) = fun y => coordinateForm g c y (e i) (e j) := by
    funext y
    simp [coordinateForm_eval, eval, e]
  unfold firstD dg partialD
  rw [he, fderiv_fixed_apply (fixed_apply_diff hf (e i)), fderiv_fixed_apply hf]

theorem expand_four (f : X → X → X → X → ℝ)
    (h₁ : ∀ a b c d, f a b c d = ∑ i : I4, f (e i) b c d * a i)
    (h₂ : ∀ a b c d, f a b c d = ∑ j : I4, f a (e j) c d * b j)
    (h₃ : ∀ a b c d, f a b c d = ∑ k : I4, f a b (e k) d * c k)
    (h₄ : ∀ a b c d, f a b c d = ∑ l : I4, f a b c (e l) * d l)
    (a b c d : X) :
    f a b c d = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      f (e i) (e j) (e k) (e l) * a i * b j * c k * d l := by
  rw [h₁ a b c d]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [h₃, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [h₄, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem secondD_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j a b : I4) :
    secondD g c p (e i) (e j) (e a) (e b) = ddg g c p i j a b := by
  have hf := ((hg.coordinateForm_smooth c).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p
  have h₁ := fixed_apply_diff hf (e a)
  have h₂ := fixed_apply_diff h₁ (e i)
  simp only [ddg, partialD, ← firstD_basis hg, firstD, secondD]
  rw [fderiv_fixed_apply h₂, fderiv_fixed_apply h₁, fderiv_fixed_apply hf]

private theorem curvLin_expand (g : Tensor) (c : Chart) (p u v w z : X) :
    curvLin g c p u v w z = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      curvLin g c p (e i) (e j) (e k) (e l) * u i * v j * w k * z l := by
  refine expand_four (curvLin g c p) ?_ ?_ ?_ ?_ u v w z
  · intro a b d r
    conv => lhs; rw [← sum_basis a]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    poly_close
  · intro a b d r
    conv => lhs; rw [← sum_basis b]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    poly_close
  · intro a b d r
    conv => lhs; rw [← sum_basis d]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    poly_close
  · intro a b d r
    conv => lhs; rw [← sum_basis r]
    simp only [curvLin, secondD, map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    poly_close

theorem curvLin_sum (hg : IsMetric g h) (c : Chart) (p u v : X) :
    curvLin g c p u v u v = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      ((ddg g c p j k i l + ddg g c p i l j k - ddg g c p j l i k -
        ddg g c p i k j l) / 2) * u i * v j * u k * v l := by
  rw [curvLin_expand]
  simp only [curvLin, secondD_basis hg]

end Twisted.Atlas

/-!
# Raising Christoffel symbols and expanding the quadratic curvature term

The inverse matrix raises the last slot of a Christoffel symbol. First
check this against the metric on every vector, then evaluate the two
quadratic contractions on the coordinate basis.
-/

namespace Twisted.Atlas

variable {g h : Tensor}

theorem mixedGamma_last (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, a k * mixedGamma g c p i j (e k) := by
  calc
    _ = mixedGamma g c p i j (∑ k : I4, a k • e k) := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      poly_close

theorem raiseVec_pair (hg : IsMetric g h) (c : Chart) (p a : X) (F : X → ℝ) :
    coordinateForm g c p a (raiseVec h c p F) = ∑ k : I4, a k * F (e k) := by
  rw [coordinateForm_eval, eval]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ j : I4, ∑ l : I4, g c p k j * h c p j l * (a k * F (e l)) := by
      unfold raiseVec
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      poly_close
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hg.inverse]
      simp

theorem gammaVec_pair (hg : IsMetric g h) (c : Chart) (p i j a : X) :
    coordinateForm g c p a (gammaVec g h c p i j) = mixedGamma g c p i j a := by
  rw [gammaVec,raiseVec_pair hg,← mixedGamma_last]

theorem mixedGamma_first (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, mixedGamma g c p (e k) j a * i k := by
  calc
    _ = mixedGamma g c p (∑ k : I4, i k • e k) j a := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      poly_close

theorem mixedGamma_second (g : Tensor) (c : Chart) (p i j a : X) :
    mixedGamma g c p i j a = ∑ k : I4, mixedGamma g c p i (e k) a * j k := by
  calc
    _ = mixedGamma g c p i (∑ k : I4, j k • e k) a := by rw [sum_basis]
    _ = _ := by
      simp only [mixedGamma,firstD,map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      poly_close

theorem gammaPair_flip (hg : IsMetric g h) (c : Chart) (p i j k l : X) :
    gammaPair g h c p i j k l = gammaPair g h c p k l i j := by
  unfold gammaPair
  rw [← gammaVec_pair hg, ← gammaVec_pair hg, coordinateForm_eval,
    coordinateForm_eval, hg.eval_symm]

private theorem pair_first (g h : Tensor) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p (e i) b d f * a i :=
  mixedGamma_first g c p a b (gammaVec g h c p d f)

private theorem pair_second (g h : Tensor) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a (e i) d f * b i :=
  mixedGamma_second g c p a b (gammaVec g h c p d f)

private theorem pair_third (hg : IsMetric g h) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a b (e i) f * d i := by
  rw [gammaPair_flip hg,pair_first]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaPair_flip hg]

private theorem pair_fourth (hg : IsMetric g h) (c : Chart) (p a b d f : X) :
    gammaPair g h c p a b d f =
      ∑ i : I4, gammaPair g h c p a b d (e i) * f i := by
  rw [gammaPair_flip hg,pair_second]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaPair_flip hg]

theorem mixedGamma_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j k : I4) :
    mixedGamma g c p (e i) (e j) (e k) = christoffel g c p i j k := by
  simp only [mixedGamma,firstD_basis hg,christoffel]

theorem gammaPair_basis (hg : IsMetric g h) (c : Chart) (p : X) (i j k l : I4) :
    gammaPair g h c p (e i) (e j) (e k) (e l) = contract g h c p i j k l := by
  rw [gammaPair,mixedGamma_last,contract]
  simp only [gammaVec,raiseVec,mixedGamma_basis hg,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem curvQuad_expand (hg : IsMetric g h) (c : Chart) (p w x y z : X) :
    curvQuad g h c p w x y z = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      (contract g h c p i l j k - contract g h c p i k j l) * w i * x j * y k * z l := by
  calc
    _ = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
        curvQuad g h c p (e i) (e j) (e k) (e l) * w i * x j * y k * z l := by
      apply expand_four (curvQuad g h c p)
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_first g h c p a f b d, pair_first g h c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_third hg c p a f b d, pair_third hg c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_fourth hg c p a f b d, pair_second g h c p a d b f]
      · intro a b d f
        simp only [curvQuad,sub_mul,Finset.sum_sub_distrib]
        rw [pair_second g h c p a f b d, pair_fourth hg c p a d b f]
    _ = _ := by simp only [curvQuad,gammaPair_basis hg]

theorem curvQuad_sum (hg : IsMetric g h) (c : Chart) (p u v : X) :
    curvQuad g h c p u v u v = ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      (contract g h c p i l j k - contract g h c p i k j l) * u i * v j * u k * v l :=
  curvQuad_expand hg c p u v u v

end Twisted.Atlas

/-! Directional chain rules for the first and second derivatives of the
metric evaluated in the charts of the ruled surface. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas
open Filter Topology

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

theorem diff_transD (hf : ContDiffAt ℝ 3 F p) (a : X) :
    DifferentiableAt ℝ (fun y => transD F y a) p :=
  (dF_diff hf).clm_apply (differentiableAt_const _)

theorem diff_transH (hf : ContDiffAt ℝ 3 F p) (a b : X) :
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

theorem form_pull_diff (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun y => coordinateForm g d (F y) (A y) (B y)) p :=
  (((form_diff hg d (F p)).comp p hf).clm_apply ha).clm_apply hb

theorem form_pull_dir (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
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
  poly_close

theorem firstD_pull_diff (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
    {A B W : X → X} (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p)
    (hw : DifferentiableAt ℝ W p) :
    DifferentiableAt ℝ (fun y => firstD g d (F y) (A y) (B y) (W y)) p :=
  ((((formD_diff hg d (F p)).comp p hf).clm_apply hw).clm_apply ha).clm_apply hb

theorem firstD_pull_dir (hg : IsMetric g h) (d : Chart) (hf : DifferentiableAt ℝ F p)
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
  poly_close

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
  poly_close

end Twisted.Atlas

/-!
# Curvature under a change of chart

Nondegeneracy identifies the vector corresponding to each first-kind
Christoffel form. The second derivatives of a chart change contribute
to that vector. These contributions cancel those in the second derivatives
of the pulled-back metric. The third derivatives cancel by symmetry.
-/

set_option synthInstance.maxSize 2048

namespace Twisted.Atlas
open Filter Topology

variable {g h : Tensor} {c d : Chart} {p q : X} {F : X → X}

theorem IsMetric.eq_of_pairings (hg : IsMetric g h) (c : Chart) (p : X) {u v : X}
    (he : ∀ w, coordinateForm g c p w u = coordinateForm g c p w v) : u = v := by
  by_contra hn
  have ht := hg.definite c p (u - v) (sub_ne_zero.mpr hn)
  rw [← coordinateForm_eval, map_sub, he, sub_self] at ht
  exact (lt_irrefl (0 : ℝ)) ht

theorem gammaVec_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (a b : X) :
    transD F p (gammaVec g h c p a b) =
      gammaVec g h d (F p) (transD F p a) (transD F p b) + transH F p a b := by
  apply hg.eq_of_pairings d (F p)
  intro y
  obtain ⟨w,rfl⟩ := hs y
  have hm := mixedGamma_change hg hf he a b w
  unfold PreservesForm at he
  change coordinateForm g d (F p) (transD F p w) _ = coordinateForm g d (F p) (transD F p w) _
  rw [← he.self_of_nhds w, gammaVec_pair hg, map_add, gammaVec_pair hg]
  exact hm

theorem gammaPair_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (a b r t : X) :
    let L := transD F p
    let H := transH F p
    gammaPair g h c p a b r t =
      gammaPair g h d (F p) (L a) (L b) (L r) (L t) +
      mixedGamma g d (F p) (L a) (L b) (H r t) +
      mixedGamma g d (F p) (L r) (L t) (H a b) +
      coordinateForm g d (F p) (H r t) (H a b) := by
  dsimp only [gammaPair]
  rw [mixedGamma_change hg hf he, gammaVec_change hg hf he hs, ← gammaVec_pair hg d,
    map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    form_symm hg d (F p) (gammaVec g h d (F p) (transD F p r) (transD F p t))
      (transH F p a b)]
  simp only [gammaVec_pair hg]
  poly_close

set_option maxHeartbeats 2800000 in
theorem curvature_directional_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (i j k l : X) :
    let L := transD F p
    curvLin g c p i j k l + curvQuad g h c p i j k l =
      curvLin g d (F p) (L i) (L j) (L k) (L l) +
      curvQuad g h d (F p) (L i) (L j) (L k) (L l) := by
  simp only [curvLin, curvQuad, secondD_change hg hf he, gammaPair_change hg hf he hs]
  simp only [mixedGamma, transH_swap hf, transT_swap12 hf, transT_swap23 hf,
    form_symm hg d (F p), firstD_swap hg d (F p)]
  poly_close

theorem sectionalAt_directional (hg : IsMetric g h) (c : Chart) (p u v : X) :
    sectionalAt g h c p u v =
      (curvLin g c p u v u v + curvQuad g h c p u v u v) / areaSquared g c p u v := by
  unfold sectionalAt
  rw [curvLin_sum hg, curvQuad_sum hg]
  simp only [← Finset.sum_add_distrib, ← add_mul, curvature, add_sub_assoc]

theorem sectionalAt_change (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p)
    (he : PreservesForm g c d F p) (hs : Function.Surjective (fderiv ℝ F p)) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d (F p) (transD F p u) (transD F p v) := by
  rw [sectionalAt_directional hg, sectionalAt_directional hg,
    curvature_directional_change hg hf he hs]
  unfold PreservesForm at he
  simp only [areaSquared, ← coordinateForm_eval, he.self_of_nhds]

theorem IsMetric.sectionalAt_on_overlap (hg : IsMetric g h) (ho : overlap c d p) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d (chartChange c d p)
        (fderiv ℝ (chartChange c d) p u) (fderiv ℝ (chartChange c d) p v) :=
  sectionalAt_change hg (by simpa using contDiffAt_infty.mp (chartChange_smooth ho) 3)
    (hg.transition.preservesForm ho) (chartChange_derivative_bijective ho).2 u v

theorem IsMetric.sectionalAt_samePoint (hg : IsMetric g h)
    (he : SamePoint c p d q) (u v : X) :
    sectionalAt g h c p u v =
      sectionalAt g h d q (fderiv ℝ (chartChange c d) p u)
        (fderiv ℝ (chartChange c d) p v) := by
  obtain ⟨ho, rfl⟩ := samePoint_iff_change.mp he
  exact hg.sectionalAt_on_overlap ho u v

theorem Frame.independent_map (f : Frame) (L : X →L[ℝ] X) (hinj : Function.Injective L) :
    ∃ i j : I4, L f.u i * L f.v j ≠ L f.u j * L f.v i := by
  obtain ⟨a,b,hab⟩ := f.independent
  by_contra! hn
  have hz : L f.u = 0 := by
    funext i
    have he : L f.u i • f.v = L f.v i • f.u := by
      apply hinj
      rw [map_smul, map_smul]
      funext j
      change L f.u i * L f.v j = L f.v i * L f.u j
      rw [hn i j, mul_comm]
    have hmul : ∀ j, L f.u i * f.v j = L f.v i * f.u j := congrFun he
    have hd : L f.u i * (f.u a * f.v b - f.u b * f.v a) = 0 := by
      linear_combination f.u a * hmul b - f.u b * hmul a
    exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hab)
  have hu := hinj (hz.trans (map_zero L).symm)
  exact hab (by simp [hu])

def Frame.push (f : Frame) {d : Chart} {q : X} (he : SamePoint f.chart f.point d q) : Frame :=
  let L := fderiv ℝ (chartChange f.chart d) f.point
  ⟨d, q, L f.u, L f.v, f.independent_map L
    (chartChange_derivative_bijective (samePoint_iff_change.mp he).1).1⟩

theorem IsMetric.sec_push (hg : IsMetric g h) (f : Frame) (he : SamePoint f.chart f.point d q) :
    sec g h (f.push he) = sec g h f :=
  (hg.sectionalAt_samePoint he f.u f.v).symm

end Twisted.Atlas

namespace Twisted.Motion
open Atlas

/-- The bounded-chart transfer in the uniform remainder estimate is a
theorem of the atlas and requires no extra geometric input. -/
theorem chartCovariance : ChartCovariance := by
  intro g h hg f
  obtain ⟨d,q,he,hq⟩ := bounded_representative f.chart f.point
  exact ⟨f.push he, hq, he.symm, hg.sec_push f he⟩

end Twisted.Motion

/-!
# Assembly from local curvature formulas

The three radial functions, including the conformal constant, the
averaging time and the filling are chosen here. Neither the completed
variation nor uniform Taylor remainders are input data.
-/
namespace Twisted
open Atlas Hopf Motion LabelExtension BandRealization

theorem standard_of_quadratic {g h k : Tensor} (he : QuadraticEstimate g h k) :
    StandardTarget := by
  obtain ⟨_, ρ, _, hρ, h⟩ := he
  obtain ⟨inv, hpos, _⟩ := h (ρ/2) (half_pos hρ) (half_lt_self hρ)
  exact standard_of_atlas ⟨_,inv,hpos⟩

/-!
# The gauge contribution to both radial moments

The flow and radial integrals are interchanged on the open rectangle.
The gauge primitive extends twice differentiably through both endpoints.
Only its endpoint values and first derivatives enter the resulting moment.
-/

open MeasureTheory

variable {d₀ : Data} {C : ℝ} {A : FieldOnCylinder} {D : ℝ → ℝ}

private theorem gauge_deriv {x : ℝ} (h : ContDiffAt ℝ 2 D x) :
    ContDiffAt ℝ 1 (deriv D) x :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

private theorem gauge_integrable (hD : ∀ x ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D x)
    (i : Side) :
    IntervalIntegrable (fun t => weight i t * deriv (deriv D) t / 4) volume 0 Real.pi := by
  have hc : ContinuousOn (deriv (deriv D)) (Set.Icc 0 Real.pi) := by
    intro x hx
    have h : ContDiffAt ℝ 0 (deriv (deriv D)) x :=
      ((gauge_deriv (hD x hx)).fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const
    exact h.continuousAt.continuousWithinAt
  exact (((radial_weight_continuous i).continuousOn.mul hc).div_const 4).intervalIntegrable_of_Icc
    Real.pi_pos.le

/-- Integration by parts for arbitrary boundary data. Both signs use
the same primitive, since the derivative of the weight is constant. -/
theorem gauge_boundary (hD : ∀ x ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D x) (i : Side) :
    (∫ t in (0:ℝ)..Real.pi, weight i t * deriv (deriv D) t / 4) =
      (weight i Real.pi * deriv D Real.pi - weight i 0 * deriv D 0 -
        weightSlope i * (D Real.pi - D 0)) / 4 := by
  let G := fun t => (weight i t * deriv D t - weightSlope i * D t) / 4
  have hG (t : ℝ) (ht : t ∈ Set.uIcc 0 Real.pi) :
      HasDerivAt G (weight i t * deriv (deriv D) t / 4) t := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hd := hD t ht
    have h₁ := (hd.differentiableAt (by norm_num)).hasDerivAt
    have h₂ := ((gauge_deriv hd).differentiableAt le_rfl).hasDerivAt
    have he := (((weight_deriv i t).fun_mul h₂).fun_sub
      (h₁.const_mul (weightSlope i))).div_const 4
    exact he.congr_deriv (by poly_close)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (gauge_integrable hD i)]
  unfold G
  poly_close

end Twisted

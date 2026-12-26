import FamRealMetricLink

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 15000000

/-! A moving frame on an open subset of one affine chart. Only its
two derivatives at the point and local bracket and metric identities
are needed. The frame need not come from a coordinate chart. -/
set_option synthInstance.maxSize 2048

namespace Twisted.Atlas.Moving
open Filter Topology

abbrev Fields := I4 → X → X
abbrev Brackets := I4 → I4 → I4 → X → ℝ
abbrev Entries := I4 → I4 → X → ℝ
abbrev Lengths := I4 → X → ℝ

def dir {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : Fields) (i : I4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (E i x)

def HasBrackets (E : Fields) (B : Brackets) (x : X) : Prop :=
  ∀ i j, dir E i (E j) x - dir E j (E i) x = ∑ r, B i j r x • E r x

structure LocalFrame (E : Fields) (B : Brackets) (x : X) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 2 (E i) x
  bracket : ∀ᶠ y in 𝓝 x, HasBrackets E B y

def Reads (g : Tensor) (c : Chart) (E : Fields) (M : Entries) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ i j, eval g c y (E i y) (E j y) = M i j y

def diag (G : Lengths) : Entries := fun i j y => if i = j then G i y else 0

def lower (E : Fields) (B : Brackets) (M : Entries) (i j k : I4) (y : X) :=
  (dir E i (M j k) y + dir E j (M i k) y - dir E k (M i j) y -
    (∑ r, B j k r y * M i r y) + (∑ r, B k i r y * M j r y) +
    (∑ r, B i j r y * M k r y)) / 2

def gamma (E : Fields) (B : Brackets) (G : Lengths) (i j k : I4) (y : X) :=
  (dir E i (diag G j k) y + dir E j (diag G i k) y - dir E k (diag G i j) y -
    B j k i y * G i y + B k i j y * G j y + B i j k y * G k y) / 2

theorem lower_diag (E : Fields) (B : Brackets) (G : Lengths) :
    lower E B (diag G) = gamma E B G := by
  funext i j k y
  simp [lower,gamma,diag,mul_ite]

def matrix (M : Entries) (x : X) : Matrix I4 I4 ℝ := Matrix.of fun i j => M i j x

def pair (E : Fields) (B : Brackets) (M : Entries) (i j k l : I4) (x : X) :=
  ∑ r, ∑ s, (matrix M x)⁻¹ r s * lower E B M i j s x * lower E B M k l r x

def fullFormula (E : Fields) (B : Brackets) (M : Entries) (i j k l : I4) (x : X) :=
  dir E i (lower E B M j l k) x - dir E j (lower E B M i l k) x -
    (∑ r, B i j r x * lower E B M r l k x) -
    pair E B M j l i k x + pair E B M i l j k x

def formula (E : Fields) (B : Brackets) (G : Lengths) (i j k l : I4) (x : X) :=
  dir E i (gamma E B G j l k) x - dir E j (gamma E B G i l k) x -
    (∑ r, B i j r x * gamma E B G r l k x) -
    (∑ r, gamma E B G j l r x * gamma E B G i k r x / G r x) +
    (∑ r, gamma E B G i l r x * gamma E B G j k r x / G r x)

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart} {M : Entries}

theorem LocalFrame.near (H : LocalFrame E B x) : ∀ᶠ y in 𝓝 x, LocalFrame E B y :=
  ((eventually_all.mpr (fun i => (H.smooth i).eventually (by norm_num))).and
    H.bracket.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

theorem LocalFrame.diff (H : LocalFrame E B x) (i : I4) : DifferentiableAt ℝ (E i) x :=
  (H.smooth i).differentiableAt (by norm_num)

theorem LocalFrame.dir_diff (H : LocalFrame E B x) (i j : I4) :
    DifferentiableAt ℝ (dir E i (E j)) x :=
  (((H.smooth j).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply (H.diff i)

theorem LocalFrame.lie (H : LocalFrame E B x) (i j k : I4) :
    dir E i (dir E j (E k)) x - dir E j (dir E i (E k)) x =
      ∑ r, B i j r x • dir E r (E k) x := by
  have h := ((H.smooth k).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hd (a b : I4) :
      dir E a (dir E b (E k)) x =
        fderiv ℝ (fderiv ℝ (E k)) x (E a x) (E b x) + fderiv ℝ (E k) x (dir E a (E b) x) := by
    unfold dir
    rw [fderiv_clm_apply h (H.diff b)]
    simp [add_comm]
  rw [hd,hd,(H.smooth k).isSymmSndFDerivAt (by norm_num) (E i x) (E j x),
    add_sub_add_left_eq_sub,← map_sub,H.bracket.self_of_nhds i j,map_sum]
  simp [dir]

def symb (g : Tensor) (c : Chart) (E : Fields) (i j k : I4) (x : X) :=
  mixedGamma g c x (E i x) (E j x) (E k x) +
    coordinateForm g c x (dir E i (E j) x) (E k x)

def cov (g h : Tensor) (c : Chart) (E : Fields) (i j : I4) (x : X) :=
  gammaVec g h c x (E i x) (E j x) + dir E i (E j) x

theorem cov_pair (hg : IsMetric g h) (c : Chart) (E : Fields) (x : X) (i j k : I4) :
    coordinateForm g c x (E k x) (cov g h c E i j x) = symb g c E i j k x := by
  rw [cov,map_add,gammaVec_pair hg,form_symm hg _ _ (E k x),symb]

end Twisted.Atlas.Moving

/-! Differentiate the metric and the lowered connection in an arbitrary
moving frame in one chart. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology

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
  poly_close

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
  poly_close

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
  poly_close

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
  poly_close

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

/-! Contractions in a general (possibly nonorthogonal) moving frame.
The determinant hypothesis concerns just the point of evaluation. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart} {M : Entries}
    (hg : IsMetric g h) (H : LocalFrame E B x) (hm : Reads g c E M x)
    (hd : (matrix M x).det ≠ 0)

def expand (E : Fields) (x : X) : X →ₗ[ℝ] X where
  toFun v := ∑ i, v i • E i x
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' s v := by simp [Finset.smul_sum,mul_smul]

theorem expand_eq (E : Fields) (x v : X) : expand E x v = ∑ i, v i • E i x := rfl

include hm in
theorem metric_expand (r : I4) (v : X) :
    coordinateForm g c x (E r x) (expand E x v) = (matrix M x).mulVec v r := by
  simp only [expand_eq,map_sum,map_smul,smul_eq_mul,coordinateForm_eval,hm.self_of_nhds,
    Matrix.mulVec,matrix,Matrix.of_apply,dotProduct,mul_comm]

include hm hd in
theorem expand_bijective : Function.Bijective (expand E x) := by
  have hi : Function.Injective (expand E x) := by
    intro u v he
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    funext i
    rw [← metric_expand hm,← metric_expand hm,he]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def raised (E : Fields) (B : Brackets) (M : Entries) (i j : I4) (x : X) :=
  ((matrix M x)⁻¹).mulVec (fun r => lower E B M i j r x)

include hg H hm hd in
theorem raised_eq (i j : I4) :
    expand E x (raised E B M i j x) = cov g h c E i j x := by
  apply hg.eq_of_pairings c x
  intro u
  obtain ⟨v,rfl⟩ := (expand_bijective hm hd).2 u
  conv_lhs => lhs; rw [expand_eq]
  conv_rhs => lhs; rw [expand_eq]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [metric_expand hm,cov_pair hg,← lower_eq hg H hm,raised,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]

include hg H hm hd in
theorem pair_cov (i j k l : I4) :
    pair E B M i j k l x = coordinateForm g c x (cov g h c E i j x) (cov g h c E k l x) := by
  rw [← raised_eq hg H hm hd i j,expand_eq]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,cov_pair hg,← lower_eq hg H hm,pair,raised,Matrix.mulVec,dotProduct,Finset.sum_mul]

include hg H hm hd in
theorem pair_eq (i j k l : I4) :
    pair E B M i j k l x =
      gammaPair g h c x (E i x) (E j x) (E k x) (E l x) +
      mixedGamma g c x (E i x) (E j x) (dir E k (E l) x) +
      mixedGamma g c x (E k x) (E l x) (dir E i (E j) x) +
      coordinateForm g c x (dir E i (E j) x) (dir E k (E l) x) := by
  rw [pair_cov hg H hm hd]
  simp only [cov,map_add,ContinuousLinearMap.add_apply,gammaVec_pair hg,
    gammaPair]
  rw [form_symm hg c x (gammaVec _ _ _ _ _ _) (dir E k (E l) x),gammaVec_pair hg]
  have hflip := gammaPair_flip hg c x (E i x) (E j x) (E k x) (E l x)
  unfold gammaPair at hflip
  rw [hflip]
  poly_close

end Twisted.Atlas.Moving

/-! Curvature in a moving frame. The formula with a general inverse matrix
applies to a pencil of perturbed metrics. Its diagonal specialization uses
only the reciprocal squared lengths. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart}
    {M : Entries} {G : Lengths}
    (hg : IsMetric g h) (H : LocalFrame E B x) (hm : Reads g c E M x)
    (hd : (matrix M x).det ≠ 0)

include hg H hm in
theorem lower_bracket (i j k l : I4) :
    (∑ r, B i j r x * lower E B M r l k x) =
      mixedGamma g c x (dir E i (E j) x) (E l x) (E k x) -
      mixedGamma g c x (dir E j (E i) x) (E l x) (E k x) +
      (coordinateForm g c x (dir E i (dir E j (E l)) x) (E k x) -
        coordinateForm g c x (dir E j (dir E i (E l)) x) (E k x)) := by
  have hu (a b : X) : mixedGamma g c x a (E l x) (E k x) -
      mixedGamma g c x b (E l x) (E k x) =
      mixedGamma g c x (a-b) (E l x) (E k x) := by
    simp only [mixedGamma,firstD,map_sub,ContinuousLinearMap.sub_apply]
    poly_close
  rw [hu,H.bracket.self_of_nhds i j]
  have hh (a b : X) : coordinateForm g c x a (E k x) -
      coordinateForm g c x b (E k x) = coordinateForm g c x (a-b) (E k x) := by
    rw [map_sub];rfl
  rw [hh,H.lie]
  simp only [lower_eq hg H hm,symb,mixedGamma,firstD,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  poly_close

include hg H hm hd in
theorem full_curvature (i j k l : I4) :
    PacketChart.R4 g h c x (E i x) (E j x) (E k x) (E l x) = fullFormula E B M i j k l x := by
  symm
  rw [PacketChart.R4,fullFormula,lower_dir hg H hm,lower_dir hg H hm,
    lower_bracket hg H hm,pair_eq hg H hm hd,pair_eq hg H hm hd,
    curvQuad,← PacketChart.dChrist_diff hg]
  have h₁ := PacketChart.gamma_metric hg c x (E i x) (dir E j (E l) x) (E k x)
  have h₂ := PacketChart.gamma_metric hg c x (E j x) (dir E i (E l) x) (E k x)
  have h₃ := gammaPair_flip hg c x (E j x) (E l x) (E i x) (E k x)
  linear_combination h₂ - h₁ - h₃

theorem matrix_diag (G : Lengths) (x : X) :
    matrix (diag G) x = Matrix.diagonal (fun i => G i x) := by
  ext i j
  simp [matrix,diag,Matrix.diagonal_apply]

theorem det_diag (hn : ∀ i, G i x ≠ 0) : (matrix (diag G) x).det ≠ 0 := by
  rw [matrix_diag,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i

theorem inv_diag (hn : ∀ i, G i x ≠ 0) : (matrix (diag G) x)⁻¹ =
    Matrix.diagonal (fun i => (G i x)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [matrix_diag,Matrix.mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply]
  split
  · subst j; exact mul_inv_cancel₀ (hn i)
  · exact zero_mul _

theorem pair_diag (E : Fields) (B : Brackets) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    pair E B (diag G) i j k l x =
      ∑ r, gamma E B G i j r x * gamma E B G k l r x / G r x := by
  simp only [pair,inv_diag hn,lower_diag,Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp only [if_true]; poly_close
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem formula_diag (E : Fields) (B : Brackets) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    fullFormula E B (diag G) i j k l x = formula E B G i j k l x := by
  rw [fullFormula,formula,pair_diag E B hn,pair_diag E B hn,lower_diag]

include hg H in
theorem curvature (hm : Reads g c E (diag G) x) (hn : ∀ i, G i x ≠ 0) (i j k l : I4) :
    PacketChart.R4 g h c x (E i x) (E j x) (E k x) (E l x) = formula E B G i j k l x :=
  (full_curvature hg H hm (det_diag hn) i j k l).trans (formula_diag E B hn i j k l)

end Twisted.Atlas.Moving

namespace Twisted.Inward
open Atlas Atlas.Moving Filter Topology
open Metric10.CoreRow (lead tail)
section
structure Point where
  F : ℝ
  F₁ : ℝ
  F₂ : ℝ
  b : ℝ
  b₁ : ℝ
  b₂ : ℝ
  o : Angular
  m₁ : ℝ
  m₂ : ℝ

namespace Point
variable (a : Point)

def bracket (k H m : ℝ) (i j l : I4) :=
  (![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
     ![![0,0,0,0],![0,0,0,0],![0,0,0,k],![0,0,-k,0]],
     ![![0,0,0,0],![0,0,0,-k],![0,0,0,0],![0,H,m,0]],
     ![![0,0,0,0],![0,0,k,0],![0,-H,-m,0],![0,0,0,0]]] i j l : ℝ)

def B := bracket (a.o 3) (a.o 0) (a.o 6)
def dB (r : I4) :=
  bracket (![0,a.o 4,a.o 5,-a.o 3*a.o 6] r)
    (![0,0,a.o 1,a.o 2] r)
    (![0,a.m₁,a.m₂,a.o 0*(a.o 3-2)-(a.o 6)^2] r)

def g : I4 → ℝ := ![1,a.F,a.b,1]
def dg (r : I4) : I4 → ℝ :=
  if r = 0 then ![0,a.F₁,a.b₁,0] else 0
def ddg (r s : I4) : I4 → ℝ :=
  if r = 0 ∧ s = 0 then ![0,a.F₂,a.b₂,0] else 0

def sym (i j k : I4) :=
  ((if j = k then a.dg i j else 0) + (if i = k then a.dg j i else 0) -
   (if i = j then a.dg k i else 0) - a.B j k i * a.g i +
    a.B k i j * a.g j + a.B i j k * a.g k) / 2

def dProd (r i j k : I4) := a.dB r i j k * a.g k + a.B i j k * a.dg r k

def dsym (r i j k : I4) :=
  ((if j = k then a.ddg r i j else 0) + (if i = k then a.ddg r j i else 0) -
   (if i = j then a.ddg r k i else 0) - a.dProd r j k i +
    a.dProd r k i j + a.dProd r i j k) / 2

def cov (i j k l : I4) :=
  a.dsym i j l k - a.dsym j i l k -
    (∑ r, a.B i j r * a.sym r l k) -
    (∑ r, a.sym j l r * a.sym i k r / a.g r) +
    (∑ r, a.sym i l r * a.sym j k r / a.g r)

def raw (i j : Weighted.Six) := a.cov (lead i) (tail i) (lead j) (tail j)

def table := grid
  (-(2*a.F*a.F₂ - a.F₁^2)/(4*a.F))
  (3*a.F₁*a.o 0/4 - a.F*a.b₁*a.o 0/(2*a.b) + a.b₁*a.o 3/(2*a.b)
    - a.F₁*(a.b-1)*a.o 3/(4*a.F))
  ((-3*a.F*(a.o 0)^2 + 2*(1-a.b)*a.o 0*a.o 3+8*a.b*a.o 0+
    (a.b-1)^2*(a.o 3)^2/a.F)/4)
  ((a.F*a.o 2-(a.b-1)*a.o 3*a.o 6)/2)
  (-(a.F*a.o 1+(a.b-1)*a.o 5)/2)
  (a.b₁*a.o 6/2)
  ((a.F^2*(a.o 0)^2+2*a.F*(a.b-1)*a.o 0*a.o 3+
    (1-a.b)*(3*a.b+1)*(a.o 3)^2)/(4*a.b))
  (a.o 4*(a.b-1)/2)
  ((-a.F*a.b₁*a.o 0+(3*a.b+1)*a.b₁*a.o 3+2*(a.F₁/a.F)*a.b*(1-a.b)*a.o 3)/(4*a.b))
  ((a.F^2*(a.o 0)^2+2*a.F*(1-a.b)*a.o 0*a.o 3 - a.F₁*a.b₁ -
    (1-a.b)*(a.b+3)*(a.o 3)^2)/4)
  (-(2*a.b*a.b₂-a.b₁^2)/(4*a.b))

def shifted (i j : Fin 5) := a.raw i.castSucc j.castSucc -
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) then a.raw 3 5 else 0

end Point
end

namespace Point
variable (a : Point) (h : 0 < a.F) (hb : 0 < a.b)

private theorem byIndex5 (p : Fin 5 → Prop)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

include h hb in
theorem upper (i j : Fin 5) (hij : i ≤ j) :
    a.shifted i j = a.table i j := by
  revert i j
  apply byIndex5
  all_goals apply byIndex5
  all_goals intro hij; try (simp only [Fin.le_def] at hij; norm_num at hij; done)
  all_goals
    simp [shifted,raw,cov,lead,tail,Fin.sum_univ_four,dsym,dProd,dB,sym,B,g,dg,ddg,bracket,table,grid]
  all_goals field_simp <;> poly_close

end Point
end Twisted.Inward

namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
section
variable {x w χ d e : ℝ}

theorem cont_mat (i j : Fin 5) :
    Continuous (fun z : K × P × Angular => mat z.1 z.2.1 z.2.2 i j) := by
  revert i j
  apply Point.byIndex5
  all_goals apply Point.byIndex5
  all_goals simp [mat,grid]; fun_prop

def difference (y : K × P × Angular) (i j : Fin 5) :=
  mat y.1 y.2.1 y.2.2 i j - mat y.1 base origin i j

theorem uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (0 : K) 2, ∀ p ∈ Metric.ball base δ,
      ∀ o ∈ Metric.ball origin δ, ∀ i j, |mat z p o i j - mat z base origin i j| ≤ 1/2560 := by
  have hc : Continuous difference := by
    refine continuous_pi fun i => ?_
    refine continuous_pi fun j => ?_
    exact (cont_mat i j).sub ((cont_mat i j).comp
      (continuous_fst.prodMk (continuous_const (y:=(base,origin)))))
  let S := {y : K × P × Angular | ‖difference y‖ < 1/2560}
  have ho : IsOpen S := isOpen_lt hc.norm continuous_const
  have hi : Metric.closedBall (0:K) 2 ×ˢ ({(base,origin)} : Set (P × Angular)) ⊆ S := by
    rintro ⟨z,p⟩ ⟨_,hp⟩
    change p = (base,origin) at hp
    subst p
    have hz : difference (z,base,origin) = 0 := by funext i j; simp [difference]
    simp [S,hz]
  obtain ⟨U,V,_,hV,h₁,h₂,hs⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton ho hi
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₂ (Set.mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz p hp o h' i j
  have hm : (p,o) ∈ Metric.ball (base,origin) δ := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hp h'
  have hu : ‖difference (z,p,o)‖ < 1/2560 :=
    hs (show (z,p,o) ∈ U ×ˢ V from ⟨h₁ hz,he hm⟩)
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (difference (z,p,o) i) j).trans
    ((norm_le_pi_norm (difference (z,p,o)) i).trans hu.le))

def scaled (x χ d e : ℝ) (o : Angular) (v : Vec) :=
  perturbation (mat (params χ d e) (FamCollar.inputs x χ) o) (scale x (W χ d e) v)

theorem stable : ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ x, 0 < x → x ≤ b →
    ∀ χ d e, Cutoff χ d e → 0 < W χ d e → ∀ o ∈ Metric.ball origin δ,
    (∀ κ, Weighted.Model κ x (W χ d e) (scaled x χ d e o)) ∧
    ∀ v, 1/104 * mass x (W χ d e) v ≤ scaled x χ d e o v := by
  obtain ⟨δ,hδ,h⟩ := uniform
  obtain ⟨b,hb,hb'⟩ := FamCollar.variables_uniform hδ
  refine ⟨b,δ,hb,hδ,?_⟩
  intro x hx hx' χ d e hχ hw o ho
  let E := mat (params χ d e) (FamCollar.inputs x χ) o - mat (params χ d e) base origin
  have he : ∀ i j, |E i j| ≤ 1/2560 :=
    h _ (variables_mem hχ hw) _ (hb' x hx hx' _ hχ.nonneg hχ.upper) _ ho
  have eqn (v : Vec) : scaled x χ d e o v = (TiltBound.reference x χ d e).value v +
      perturbation E (scale x (W χ d e) v) := by
    rw [← at_round hw]
    simp only [E,scaled,perturbation,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
    poly_close
  refine ⟨fun _ => .endRegion hx rfl (TiltBound.expansion hχ hx) (by norm_num) he eqn,fun v => ?_⟩
  have H := perturbation_bound E he (scale x (W χ d e) v)
  have h0 : 0 ≤ ∑ i, (scale x (W χ d e) v i)^2 := by positivity
  rw [mass_scale hw.le] at H h0
  rw [eqn]
  linarith only [h0,TiltBound.round_margin hχ x v,(abs_le.mp H).1]
end

section
variable {x w χ d e : ℝ}

def factors (f v : ℝ) : Vec := ![f,v,f,f*v,v]
def mulMat (a : Vec) (T : Mat) : Mat := Matrix.of fun i j => T i j * a i * a j
theorem mul_grid (a : Vec) (r s t u b c g h j l v : ℝ) :
    mulMat a (grid r s t u b c g h j l v) =
    grid (r*a 0*a 0) (s*a 0*a 1) (t*a 1*a 1) (u*a 1*a 2)
      (b*a 1*a 3) (c*a 1*a 4) (g*a 2*a 2) (h*a 2*a 3)
      (j*a 2*a 4) (l*a 3*a 3) (v*a 4*a 4) := by
  ext i j
  revert i j
  apply Point.byIndex5
  all_goals apply Point.byIndex5
  all_goals simp [grid,mulMat] <;> poly_close

def simpler (t U L R w α η γ b J V q : ℝ) (o : Angular) :=
  let H := o 0
  let k := o 3
  grid R
    (J*(3*U*L*H/2 + t^2*w*U*η*H + (-t*w*η + t*w*α*L/2)*k))
    (J^2*(-3*t*U^2*H^2+2*t^2*U*w*α*H*k+8*U*b*H+t^3*(w*α)^2*k^2)/4)
    (J*(U*o 2 + t*w*α*k*o 6)/2)
    (J*V⁻¹*(-U*o 1+t*w*α*o 5)/2)
    (-t*q*η*o 6)
    (J^2*(U^2*H^2-2*t*U*w*α*H*k+w*α*(3*b+1)*k^2)/4)
    (-J^2*V*α*w*o 4/2)
    (J*q*((t*U*H-(3*b+1)*k)*η/2+L*α*k))
    (J^2*(U^2*H^2+2*t*U*w*α*H*k-w*α*(b+3)*k^2)/4+L*w*η)
    (γ+t^2*w*η^2)

namespace Point

def Fits (a : Point) (x U L R w α η γ b : ℝ) : Prop :=
  a.F = x^2*U ∧ a.F₁ = 2*x*U*L ∧ a.F₂ = 2*U*L^2 - 2*x^2*U*R ∧
  a.b = b ∧ a.b₁ = -2*x^3*w*b*η ∧ a.b₂ = -2*x^2*w*b*γ ∧ 1-b=x^4*w*α

theorem Fits.table_eq {a : Point} {s v L R α η γ q : ℝ}
    (h : a.Fits x (s^2) L R (q^2) α η γ (v^2)) (hx : 0 < x) (hs : 0 < s) (hv : 0 < v) :
    a.table = mulMat (factors (x*s) v * ![1,1,x,x,x*q])
      (simpler (x^2) (s^2) L R (q^2) α η γ (v^2) (s*v)⁻¹ v q a.o) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have h₇ : v^2-1 = -(x^4*q^2*α) := by linarith only [h₆]
  simp only [table,simpler,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,mul_grid,Pi.mul_apply]
  simp [factors]
  congr 1 <;> field_simp <;> poly_close

end Point
end

section
variable {x w χ d e : ℝ}
open FamCollar PolarCalculation
open Background (fSquared)
open Metric10 (coeff coeff_pos fs_pos)
variable {ε r : ℝ}

theorem fs_eq (hx : regular x) : fSquared x = x^2*unitSq x :=
  (f₁_orbit hx).symm.trans (unitSq_eq hx)

theorem fs_one (hx : regular x) : deriv fSquared x = 2 * f₁ x * deriv f₁ x := by
  have he : fSquared =ᶠ[𝓝 x] fun y => (f₁ y)^2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (f₁_orbit hy).symm
  rw [he.deriv_eq,((f₁_derivative hx).differentiableAt.hasDerivAt.fun_pow 2).deriv]
  norm_num

theorem fs_two (hx : regular x) :
    deriv (deriv fSquared) x = 2*(deriv f₁ x)^2 + 2 * f₁ x * deriv (deriv f₁) x := by
  have he : deriv fSquared =ᶠ[𝓝 x] fun y => 2 * f₁ y * deriv f₁ y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using fs_one hy
  rw [he.deriv_eq,(((f₁_derivative hx).differentiableAt.hasDerivAt.const_mul 2).fun_mul
    (f₁_second hx).differentiableAt.hasDerivAt).deriv]
  poly_close

theorem fs_fit (hx : regular x) :
    deriv fSquared x = 2*x*unitSq x*slope x ∧
    deriv (deriv fSquared) x = 2*unitSq x*(slope x)^2 - 2*x^2*unitSq x*radiusCurv x := by
  have hu : unitSq x = f₁ x ^ 2 / x^2 := by rw [unitSq_eq hx]; field_simp [hx.1.ne']
  rw [fs_one hx,fs_two hx,hu,← slope_eq hx,← radiusCurv_eq hx,rate₁,rad₁]
  have hp := f₁_pos hx
  have hx' := hx.1
  constructor <;> field_simp
  poly_close

theorem coefficient (ε r : ℝ) (hx : regular x) :
    coeff ε r x = RadialBlock.collar (FamCollar.χ ε r) x := by
  rw [Metric10.coeff,FamCollar.χ,Twisted.Profile.extend_pos _ _ _ hx.1,RoundAtlas.right_squared ε r hx]
  exact Real.sq_sqrt (positive_square ε r hx).le

theorem coeff_fit (he : 0 < ε) (hr : 0 < r) (hx : regular x) :
    coeff ε r x = secondSq x (FamCollar.χ ε r x) ∧
    deriv (coeff ε r) x = -(x^3) * FamCollar.first (FamCollar.χ ε r) x ∧
    deriv (deriv (coeff ε r)) x = -(x^2) * FamCollar.second (FamCollar.χ ε r) x := by
  have h : coeff ε r =ᶠ[𝓝 x] RadialBlock.collar (FamCollar.χ ε r) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using coefficient _ _ hy
  have hy := χ_smooth he hr
  have hd : ContDiff ℝ ∞ (dot (FamCollar.χ ε r)) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp hy).2
  have hd' := hy.differentiable (by simp)
  exact ⟨h.eq_of_nhds.trans (collar_eq _ _),h.deriv_eq.trans (collar_first (hd' x)).deriv,
    h.deriv.deriv_eq.trans (collar_second hx.1 (fun y _ => hd' y)
      (hd.differentiable (by simp) x)).deriv⟩
end

section
variable {x w χ d e : ℝ}
open FamCollar PolarCalculation
open Background (fSquared)
open Metric10 (coeff coeff_pos fs_pos)
variable {ε r : ℝ}

local notation "cut" => (FamCollar.χ ε r)
local notation "w₀" => (FamCollar.weight ε r x)
local notation "c₀" => (Metric10.coeff ε r x)
local notation "Δ₀" => (Δ x)
local notation "α₀" => (cut x / w₀ * Δ x)
local notation "η₀" => (FamCollar.first cut x / (2*w₀*c₀))
local notation "γ₀" => (FamCollar.second cut x / (2*w₀*c₀))

def radialJet (ε r x : ℝ) (o : Angular) (m₁ m₂ : ℝ) : Point :=
  ⟨fSquared x,deriv fSquared x,deriv (deriv fSquared) x,
    Metric10.coeff ε r x,deriv (Metric10.coeff ε r) x,deriv (deriv (Metric10.coeff ε r)) x,o,m₁,m₂⟩

theorem fit (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) :
    (radialJet ε r x o m₁ m₂).Fits x (unitSq x) (slope x) (radiusCurv x) w₀
      α₀ η₀ γ₀ c₀ := by
  have hc := coeff_pos ε r hx
  obtain ⟨h₁,h₂,h₃⟩ := coeff_fit he hr hx
  refine ⟨fs_eq hx,(fs_fit hx).1,(fs_fit hx).2,rfl,h₂.trans ?_,h₃.trans ?_,?_⟩
  · field_simp
  · field_simp
  · rw [h₁,secondSq]
    field_simp
    poly_close

def normalized (ε r x : ℝ) (o : Angular) :=
  mat (params ((FamCollar.χ ε r) x) (dot (FamCollar.χ ε r) x) (dot (dot (FamCollar.χ ε r)) x)) (inputs x ((FamCollar.χ ε r) x)) o

theorem simplified (he : 0 < ε) (hr : 0 < r) (hx : regular x) (hw : 0 < w₀) (o : Angular) :
    normalized ε r x o =
    simpler (x^2) (unitSq x) (slope x) (radiusCurv x) w₀ α₀ η₀ γ₀ c₀
      (Real.sqrt (unitSq x)*Real.sqrt c₀)⁻¹ (Real.sqrt c₀) (Real.sqrt w₀) o := by
  have hc := coeff_pos ε r hx
  have h₁ := (coeff_fit he hr hx).1
  have h₂ : 1 - (x^2)^2 * w₀ * α₀ = c₀ := by
    rw [h₁,secondSq]; field_simp
  have h₃ : ((4*(cut x / w₀)+dot cut x / w₀)*Δ x + cut x / w₀ * dot Δ x)*c₀⁻¹/2 = η₀ := by
    unfold FamCollar.first
    field_simp
  have h₄ : ((12*(cut x / w₀)+7*(dot cut x / w₀)+dot (dot cut) x / w₀)*Δ x +
      (7*(cut x / w₀)+2*(dot cut x / w₀))*dot Δ x+(cut x / w₀)*dot (dot Δ) x)*c₀⁻¹/2 = γ₀ := by
    unfold FamCollar.second
    field_simp
  change mat ![w₀,cut x / w₀,dot cut x / w₀,dot (dot cut) x / w₀] _ _ = _
  simp only [mat,inputs,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
    simpler,← h₁,h₂,h₃,h₄,Real.sqrt_inv]
end

variable {x w χ d e : ℝ}
open FamCollar PolarCalculation
open Background (fSquared)
open Metric10 (coeff coeff_pos fs_pos)
variable {ε r : ℝ}

local notation "w₀" => (FamCollar.weight ε r x)
local notation "c₀" => (Metric10.coeff ε r x)

theorem table_eq (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) :
    (radialJet ε r x o m₁ m₂).table =
      mulMat (factors (Real.sqrt (fSquared x)) (Real.sqrt c₀) * axis x w₀)
        (normalized ε r x o) := by
  have hv := coeff_pos ε r hx
  have hu : 0 < unitSq x := by
    have h := fs_pos hx
    rw [fs_eq hx] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hh := fit he hr hx hw o m₁ m₂
  have step := Point.Fits.table_eq (s:=Real.sqrt (unitSq x)) (v:=Real.sqrt c₀)
    (q:=Real.sqrt w₀) (L:=slope x) (R:=radiusCurv x)
    (α:=FamCollar.χ ε r x / w₀ * Δ x)
    (η:=FamCollar.first (FamCollar.χ ε r) x / (2*w₀*c₀))
    (γ:=FamCollar.second (FamCollar.χ ε r) x / (2*w₀*c₀))
    (a:=radialJet ε r x o m₁ m₂)
    (by rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,Real.sq_sqrt hw.le]; exact hh)
    hx.1 (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,Real.sq_sqrt hw.le] at step
  rw [simplified he hr hx hw,fs_eq hx,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx.1.le]
  exact step

theorem shifted_eq (he : 0 < ε) (hr : 0 < r) (hx : regular x)
    (hw : 0 < w₀) (o : Angular) (m₁ m₂ : ℝ) (i j : Fin 5) (hij : i ≤ j) :
    (radialJet ε r x o m₁ m₂).shifted i j =
      mulMat (factors (Real.sqrt (fSquared x)) (Real.sqrt c₀) * axis x w₀)
        (normalized ε r x o) i j :=
  ((radialJet ε r x o m₁ m₂).upper (fs_pos hx) (coeff_pos ε r hx) _ _ hij).trans
    (by rw [table_eq he hr hx hw])
end Twisted.Inward

/-! The coframe on each inward end before the pole angle correction.
On the right the label and its tangent are mapped by the full gluing. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Hopf.AngularCharts Glide Filter Topology Metric10 Weighted Schedule Spin
open TiltBound (depth)

def radial (j : Bool) (d : ℝ) := if j then -d else d
def frame (j : Bool) (v : PureTrace.V) := if j then Probe.turn v else v

def coords (a p ε r x : ℝ) (L : X → ℝ) (q : Label) (d : ℝ) (v : X) : PureTrace.V :=
  ![d,-(Real.sqrt (Background.fSquared x)*vert a p L q.val v),
    Real.sqrt (coeff ε r x)*beta a p q.val v,alpha a p q.val v]

variable {a p ε r t : ℝ} {G : Gluing a p}

theorem coform_at (h : Strict G) (ε r : ℝ) (ht : regular t) (j : Bool)
    (hx : depth j t ≤ 1) {s : ℝ → Label} {v : Params}
    (hd : HasDerivAt (fun w => (s w).val) v.2 0) (ho : 0 < orient G (t,(s 0).val)) :
    frame j (coform G ε r (t,(s 0).val) v) =
      coords a p ε r (depth j t) (l G j) (Q G j (s 0)) (radial j v.1) (dQ G j (s 0) v.2) := by
  cases j
  · obtain ⟨h₁,h₂⟩ := plane_left G ε r (z:=(t,(s 0).val)) ht ho hx v
    simp only [coords,frame,coform,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,depth,l,Q,dQ,radial,
      Bool.false_eq_true,if_false]
    rfl
  · have hh : 2 ≤ t := by change Real.pi-t ≤ 1 at hx; linarith [Real.pi_gt_three]
    obtain ⟨h₁,h₂⟩ := plane_right G ε r (z:=(t,(s 0).val)) ht ho hh v
    simp only [coords,frame,coform,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,depth,l,Q,dQ,radial,
      if_true,Probe.turn,Matrix.cons_val_zero,Matrix.cons_val_one,neg_neg,
      tran,vertical,LinearMap.comp_apply,G.restrict,h s v.2 hd]
    rfl

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
def data (Y : Adaptive u ρ B F) (n : ℕ) :=
  (Y.x n).tiltData (Adaptive.Active.bound Y n)

theorem basis (n : ℕ) (ε r : ℝ) (ht : regular t) (q : Label)
    (ho : Pass.OrientedAt Y n t q) (j : Bool) (hx : depth j t ≤ 1)
    {c : Chart} {x : X} (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (v : X) :
    let z := fderiv ℝ (inverseMap (e.A n) c) x v
    let G := data Y n
    frame j (e.basis n ε r c x v) = coords (u^2) (amplitude n) ε r (depth j t)
      (l G j) (Q G j q) (radial j z.1) (dQ G j q z.2) := by
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w x ≠ 0 := h.nonzero (q:=q) ht hp
  obtain ⟨s,hs,hd,_⟩ := read_path (e.diffeo n).2 c hw v
  have hh : s 0 = q := hs.trans (h.recover (q:=q) ht hw hp).2
  simp only [Adaptive.Active.basis,axes,if_neg hw,regBasis,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,h.inverseMap_recover (q:=q) ht hp]
  rw [← hh] at ho ⊢
  exact coform_at (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) ε r ht j hx
    (v:=fderiv ℝ (inverseMap (e.A n) c) x v) hd ho

end Twisted.EndFrame

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

def both (m : Mat6) (u v : Weighted.Six → ℝ) := ∑ i, ∑ j, m i j * u i * v j
def rotated (j : Bool) (m : Mat6) : Mat6 :=
  if j then fun i k => Probe.sign i * Probe.sign k * m (Probe.idx i) (Probe.idx k) else m

theorem pairing_formula (A : PointVec →ₗ[ℝ] PointVec) (x y u v : PointVec) (m : Pass.Packet) :
    Pass.pairing m (A x) (A y) (A u) (A v) =
      both (fun i j => Pass.pairing m (left A i) (right A i) (left A j) (right A j))
        (wedge x y) (wedge u v) := by
  rw [Pass.pairing,eval_axis]
  unfold both
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [eval_axis A u v]
  rw [eval_sum _ _ (fun a k l => wedgeEval (left A a) (right A a) (Pass.curv m k l))
    (wedge u v),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

theorem both_turn (j : Bool) (m : Mat6) (a b u v : PureTrace.V) :
    both (rotated j m) (wedge (EndFrame.frame j a) (EndFrame.frame j b))
      (wedge (EndFrame.frame j u) (EndFrame.frame j v)) =
      both m (wedge a b) (wedge u v) := by
  cases j
  · rfl
  let e := Equiv.ofBijective Probe.idx Probe.idx_bijective
  have hs (i : Weighted.Six) : Probe.sign i*Probe.sign i = 1 := by fin_cases i <;> norm_num [Probe.sign]
  unfold both
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun k => ?_
  simp only [rotated,EndFrame.frame,if_true,Probe.turn_signed]
  change _ = m (Probe.idx i) (Probe.idx k) * wedge a b (Probe.idx i) * wedge u v (Probe.idx k)
  calc
    _ = (Probe.sign i*Probe.sign i)*(Probe.sign k*Probe.sign k)*
      (m (Probe.idx i) (Probe.idx k)*wedge a b (Probe.idx i)*wedge u v (Probe.idx k)) := by poly_close
    _ = _ := by rw [hs,hs,one_mul,one_mul]

private theorem byIndex6 (p : Fin 6 → Prop)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

theorem wedge_axis (a : I4 → ℝ) (i r : Weighted.Six) :
    wedge (a (lead i) • Atlas.e (lead i)) (a (tail i) • Atlas.e (tail i)) r =
      if i = r then a (lead i) * a (tail i) else 0 := by
  revert i r
  apply byIndex6
  all_goals apply byIndex6
  all_goals simp [wedge,lead,tail,Atlas.e,PureTrace.normalMinor,PureTrace.baseMinor]

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))
local notation "L" => (coLinear (chosenAxes Y ε r t (n,q)))
local notation "A" => (inverseBasis Y ε r n t q)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

include ho in
theorem four_matrix (a b v w : PointVec) (s : ℝ) :
    Pass.pairing (m₀ + s • m₁) a b v w =
      both (S s) (wedge (L a) (L b)) (wedge (L v) (L w)) := by
  have h := pairing_formula A (L a) (L b) (L v) (L w) (m₀ + s • m₁)
  simp only [inverse_axis e he hr n ht q ho] at h
  have hm : S s = fun i j =>
      Pass.pairing (m₀ + s • m₁) (left A i) (right A i) (left A j) (right A j) := by
    funext i j
    rw [Actual.six,mixedPair,deformation_read e he hr n ht q]
    rfl
  rw [hm]
  exact h

include hp ht ho in
theorem pencil (i : Bool) (v w y z : X) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x v w y z =
        both (rotated i (S s)) (wedge (EndFrame.frame i (C v)) (EndFrame.frame i (C w)))
          (wedge (EndFrame.frame i (C y)) (EndFrame.frame i (C z))) := by
  obtain ⟨v',hv,hv'⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨w',hw,hw'⟩ := coframe_vector e n ht q hp ε r w
  obtain ⟨y',hy,hy'⟩ := coframe_vector e n ht q hp ε r y
  obtain ⟨z',hz,hz'⟩ := coframe_vector e n ht q hp ε r z
  filter_upwards [link_near e he hr n c,det_near e he hr n ht q] with s hl hd
  have h := hl.plane_pair ht (patch_at e n ht q hp) (assemble_span e n ht q hp) hd v' w' y' z'
  simp only [read_pencil,fixed_point e n ht q hp,assemble_eq e n ht q hp,hv,hw,hy,hz,
    four_matrix e he hr n ht q ho,hv',hw',hy',hz'] at h
  simp only [both_turn]
  exact h.symm

def prod (d : I4 → ℝ) (i : Weighted.Six) := d (lead i) * d (tail i)

include hp ht ho in
theorem frame_curve (i : Bool) (v : I4 → X) (d : I4 → ℝ)
    (h : ∀ j, EndFrame.frame i (C (v j)) = d j • Atlas.e j) (j k : Weighted.Six) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := Atlas.family g₀ g₁ 0 s
      R4 g (inverseField g) c x (v (lead j)) (v (tail j)) (v (lead k)) (v (tail k)) =
        rotated i (S s) j k * prod d j * prod d k := by
  filter_upwards [pencil e he hr n ht q hp ho i
    (v (lead j)) (v (tail j)) (v (lead k)) (v (tail k))] with s hs
  simp only [hs,h,both,wedge_axis,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,prod]

end Twisted.Inward

namespace Twisted.Inward
open Atlas Atlas.Moving Filter Topology
open Metric10.CoreRow (lead tail)

namespace Point

structure Jet (a : Point) (E : Fields) (C : Brackets) (G : Lengths) (x : X) : Prop where
  val : ∀ i, G i x = a.g i
  one : ∀ i j, Scalar E i x (G j) (a.dg i j)
  two : ∀ i j k, Scalar E i x (dir E j (G k)) (a.ddg i j k)
  bracket : ∀ i j k, C i j k x = a.B i j k
  rate : ∀ i j k l, Scalar E i x (C j k l) (a.dB i j k l)

variable {a : Point} {E : Fields} {C : Brackets} {G : Lengths} {x : X}
    (h : Jet a E C G x)
include h

theorem Jet.first (i j k : I4) :
    dir E i (diag G j k) x = if j = k then a.dg i j else 0 := by
  unfold diag
  by_cases h' : j = k
  · simpa only [h',if_true] using (h.one i j).eq
  simp [h',dir]

theorem Jet.second (r i j k : I4) :
    Scalar E r x (dir E i (diag G j k)) (if j = k then a.ddg r i j else 0) := by
  unfold diag
  by_cases h' : j = k
  · simpa only [h',if_true] using h.two r i j
  simp only [h',if_false]
  simp only [show dir E i (fun _ => (0:ℝ)) = fun _ => 0 by funext y; simp [dir]]
  exact ⟨differentiableAt_const _, by simp [dir]⟩

theorem Jet.prod (r i j k : I4) :
    Scalar E r x (fun y => C i j k y * G k y) (a.dProd r i j k) := by
  have u := h.rate r i j k
  have v := h.one r k
  refine ⟨u.diff.fun_mul v.diff,?_⟩
  rw [dProd,← h.val,← h.bracket,← u.eq,← v.eq]
  unfold dir
  rw [fderiv_fun_mul u.diff v.diff]
  simp [mul_comm,add_comm]

theorem Jet.symbol (i j k : I4) : gamma E C G i j k x = a.sym i j k := by
  simp only [gamma,sym,h.first,h.val,h.bracket]

theorem Jet.dsymbol (r i j k : I4) :
    dir E r (gamma E C G i j k) x = a.dsym r i j k :=
  ((((((h.second r i j k).add (h.second r j i k)).sub (h.second r k i j)).sub
    (h.prod r j k i)).add (h.prod r k i j)).add (h.prod r i j k)).half.eq

theorem Jet.formula_eq (i j k l : I4) : formula E C G i j k l x = a.cov i j k l := by
  simp only [formula,cov,h.dsymbol,h.symbol,h.bracket,h.val]

theorem Jet.component {g g' : Atlas.Tensor} {c : Chart} (hg : IsMetric g g')
    (hf : LocalFrame E C x) (hr : Reads g c E (diag G) x) (hF : 0 < a.F) (hb : 0 < a.b)
    (i j k l : I4) :
    PacketChart.R4 g g' c x (E i x) (E j x) (E k x) (E l x) = a.cov i j k l := by
  have hn (t : I4) : G t x ≠ 0 := by
    rw [h.val]
    fin_cases t <;> simp [Point.g,hF.ne',hb.ne']
  rw [Moving.curvature hg hf hr hn,h.formula_eq]

end Point
end Twisted.Inward

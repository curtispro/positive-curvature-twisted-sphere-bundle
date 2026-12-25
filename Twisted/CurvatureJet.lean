import Twisted.MetricOpen
import Twisted.MovingJet

/-!
# Sectional curvature along a quadratic family in adapted coordinates

All derivatives use the operators in Target. The hypotheses on the coordinate
pair concern the unperturbed metric at a single point only.
-/

noncomputable section
set_option autoImplicit false

namespace Twisted.Atlas
open Filter Topology

variable {g h k b : Tensor}

private theorem partialD_family_aux {f u v : X → ℝ}
    (hf : Differentiable ℝ f) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (s t : ℝ) (r : I4) (p : X) :
    partialD r (fun x => f x + s * u x + t * v x) p =
      partialD r f p + s * partialD r u p + t * partialD r v p := by
  unfold partialD
  rw [(((hf p).hasFDerivAt.fun_add ((hu p).hasFDerivAt.const_mul s)).fun_add
    ((hv p).hasFDerivAt.const_mul (t))).fderiv]
  rfl

private theorem Variation.entry_diff (hg : Variation g) (c : Chart) (i j : I4) :
    Differentiable ℝ (fun y => g c y i j) :=
  (hg.smooth c i j 1).differentiable (by simp)

private theorem Variation.entry_fderiv_diff (hg : Variation g) (c : Chart) (i j : I4) :
    Differentiable ℝ (fderiv ℝ (fun y => g c y i j)) :=
  ((hg.smooth c i j 2).fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

private theorem Variation.dg_diff (hg : Variation g) (c : Chart) (i j r : I4) :
    Differentiable ℝ (fun y => dg g c y i j r) :=
  (hg.entry_fderiv_diff c i j).clm_apply (differentiable_const _)

theorem dg_family (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (c : Chart) (p : X) (i j r : I4) :
    dg (family g h k s) c p i j r =
      dg g c p i j r + s * dg h c p i j r + s ^ 2 * dg k c p i j r :=
  partialD_family_aux (hg.entry_diff c i j) (hh.entry_diff c i j) (hk.entry_diff c i j) s (s ^ 2) r p

theorem ddg_family (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (c : Chart) (p : X) (i j r t : I4) :
    ddg (family g h k s) c p i j r t =
      ddg g c p i j r t + s * ddg h c p i j r t + s ^ 2 * ddg k c p i j r t := by
  unfold ddg
  simp only [dg_family hg hh hk]
  exact partialD_family_aux (hg.dg_diff c i j r) (hh.dg_diff c i j r) (hk.dg_diff c i j r) s (s ^ 2) t p

theorem christoffel_family (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (c : Chart) (p : X) (i j r : I4) :
    christoffel (family g h k s) c p i j r =
      christoffel g c p i j r + s * christoffel h c p i j r +
      s ^ 2 * christoffel k c p i j r := by
  simp only [christoffel, dg_family hg hh hk]
  ring

private theorem ddg_fderiv (hg : Variation g) (c : Chart) (p : X) (i j r t : I4) :
    ddg g c p i j r t = fderiv ℝ (fderiv ℝ (fun x => g c x i j)) p (e t) (e r) := by
  unfold ddg dg partialD
  rw [(((hg.entry_fderiv_diff c i j) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const (e r) p)).fderiv]
  simp

theorem ddg_mixed (hg : Variation g) (c : Chart) (p : X) (i j : I4) :
    ddg g c p j i i j = ddg g c p i j j i := by
  rw [ddg_fderiv hg, ddg_fderiv hg, show (fun x => g c x j i) = (fun x => g c x i j)
    from funext (fun x => hg.symmetry c x j i)]
  exact ((hg.smooth c i j 2).contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (e j) (e i)

/-- The linear combination of second derivatives in the flat-plane formula. -/
def planeLinear (h : Tensor) (c : Chart) (p : X) (i j : I4) : ℝ :=
  ddg h c p i j j i - ddg h c p j j i i / 2 - ddg h c p i i j j / 2

theorem curvature_plane (hg : Variation g) (b : Tensor) (c : Chart) (p : X) (i j : I4) :
    curvature g b c p i j i j =
      planeLinear g c p i j + contract g b c p i j j i - contract g b c p i i j j := by
  unfold curvature planeLinear
  rw [ddg_mixed hg c p i j]
  ring

theorem planeLinear_family (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (c : Chart) (p : X) (i j : I4) :
    planeLinear (family g h k s) c p i j =
      planeLinear g c p i j + s * planeLinear h c p i j + s ^ 2 * planeLinear k c p i j := by
  simp only [planeLinear, ddg_family hg hh hk]
  ring

def coordinateFrame (c : Chart) (p : X) {i j : I4} (hij : i ≠ j) : Frame where
  chart := c
  point := p
  u := e i
  v := e j
  independent := ⟨i,j,by simp [e, hij, hij.symm]⟩

theorem gram_coordinateFrame (g : Tensor) (c : Chart) (p : X) {i j : I4} (hij : i ≠ j) :
    gram g (coordinateFrame c p hij) = g c p i i * g c p j j - (g c p i j) ^ 2 := by
  simp [gram, eval, coordinateFrame, e, mul_ite]

theorem numerator_coordinateFrame (g b : Tensor) (c : Chart) (p : X) {i j : I4} (hij : i ≠ j) :
    numerator g b (coordinateFrame c p hij) = curvature g b c p i j i j := by
  simp [numerator, coordinateFrame, e, mul_ite]

theorem family_at_zero (g h k : Tensor) : family g h k 0 = g := by
  funext c p i j
  simp [family]

private theorem det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix I4 I4 ℝ} {n : ℕ} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ n (fun s => M s i j) x) :
    ContDiffAt ℝ n (fun s => (M s).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod
  exact fun i _ => hM (σ i) i

/-- Smoothness of each inverse entry from a nonzero determinant at the base point. -/
theorem inverse_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix I4 I4 ℝ} {n : ℕ} {x : E}
    (hm : ∀ i j, ContDiffAt ℝ n (fun s => M s i j) x)
    (hd : (M x).det ≠ 0) (i j : I4) : ContDiffAt ℝ n (fun s => (M s)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ContDiffAt.mul ((det_contDiffAt hm).inv hd)
  apply det_contDiffAt
  intro a d
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, if_pos ha]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, if_neg ha]
    exact hm a d

theorem inverseField_family_contDiffAt (hg : IsMetric g b) (h k : Tensor)
    (c : Chart) (p : X) (i j : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun s => inverseField (family g h k s) c p i j) 0 := by
  let M (s : ℝ) := matrixAt (family g h k s) c p
  have hm : ∀ a d, ContDiffAt ℝ n (fun s => M s a d) 0 := by
    intro a d
    change ContDiffAt ℝ n (fun s : ℝ => g c p a d + s * h c p a d + s ^ 2 * k c p a d) 0
    fun_prop
  have hd : (M 0).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c p)
    ext a d
    simp only [M, family_at_zero, Matrix.mul_apply, Matrix.one_apply]
    exact hg.inverse c p a d
  exact inverse_contDiffAt hm hd i j

/-- Only the three indicated first-kind symbols are required to vanish. -/
structure AdaptedFlat (g b : Tensor) (c : Chart) (p : X) (i j : I4) : Prop where
  unit₁ : g c p i i = 1
  unit₂ : g c p j j = 1
  perp : g c p i j = 0
  flat : curvature g b c p i j i j = 0
  ii : ∀ a, christoffel g c p i i a = 0
  ij : ∀ a, christoffel g c p i j a = 0
  jj : ∀ a, christoffel g c p j j a = 0

variable {c : Chart} {p : X} {i j : I4}

theorem AdaptedFlat.ne (A : AdaptedFlat g b c p i j) : i ≠ j := by
  intro h
  subst j
  exact one_ne_zero (A.unit₁.symm.trans A.perp)

theorem AdaptedFlat.linear_eq_zero (A : AdaptedFlat g b c p i j) (hg : Variation g) :
    planeLinear g c p i j = 0 := by
  have hh := A.flat
  rw [curvature_plane hg] at hh
  simpa [contract, A.ii, A.ij] using hh

theorem christoffel_swap (hg : Variation g) (c : Chart) (p : X) (i j a : I4) :
    christoffel g c p j i a = christoffel g c p i j a := by
  unfold christoffel dg
  rw [show (fun y => g c y j i) = (fun y => g c y i j) from funext (fun y => hg.symmetry c y j i)]
  ring

/-- After extracting a factor of s from each first-kind symbol. -/
def residualContract (g h k : Tensor) (s : ℝ) (c : Chart) (p : X) (i j r t : I4) : ℝ :=
  ∑ a : I4, ∑ d : I4,
    (christoffel h c p i j a + s * christoffel k c p i j a) *
    inverseField (family g h k s) c p a d *
    (christoffel h c p r t d + s * christoffel k c p r t d)

theorem residualContract_contDiffAt (hg : IsMetric g b) (h k : Tensor)
    (c : Chart) (p : X) (i j r t : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun s => residualContract g h k s c p i j r t) 0 := by
  unfold residualContract
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro d _
  apply ContDiffAt.mul
  · exact (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).mul
      (inverseField_family_contDiffAt hg h k c p a d n)
  · fun_prop

theorem residualContract_zero (g h k : Tensor) (c : Chart) (p : X) (i j r t : I4) :
    residualContract g h k 0 c p i j r t = contract h (inverseField g) c p i j r t := by
  simp [residualContract, contract, family_at_zero]

theorem contract_family_zero_symbols (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {r t : I4} (hij : ∀ a, christoffel g c p i j a = 0)
    (hrt : ∀ a, christoffel g c p r t a = 0) :
    contract (family g h k s) (inverseField (family g h k s)) c p i j r t =
      s ^ 2 * residualContract g h k s c p i j r t := by
  unfold contract residualContract
  simp only [Finset.mul_sum, christoffel_family hg hh hk, hij, hrt]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Exact identity for the numerator. No invertibility away from zero is needed. -/
theorem AdaptedFlat.curvature_family (A : AdaptedFlat g b c p i j)
    (hg : Variation g) (hh : Variation h) (hk : Variation k) (s : ℝ) :
    curvature (family g h k s) (inverseField (family g h k s)) c p i j i j =
      s * (planeLinear h c p i j + s * (planeLinear k c p i j +
        residualContract g h k s c p i j j i - residualContract g h k s c p i i j j)) := by
  have ji : ∀ a, christoffel g c p j i a = 0 :=
    fun a => (christoffel_swap hg c p i j a).trans (A.ij a)
  rw [curvature_plane (hg.family_tensor hh hk s), planeLinear_family hg hh hk,
    A.linear_eq_zero hg, contract_family_zero_symbols hg hh hk s A.ij ji,
    contract_family_zero_symbols hg hh hk s A.ii A.jj]
  ring

private theorem jet_product {H : ℝ → ℝ} (hH : ContDiffAt ℝ 2 H 0) :
    HasDerivAt (fun s => s * H s) (H 0) 0 ∧
    HasDerivAt (deriv (fun s => s * H s)) (2 * deriv H 0) 0 := by
  have hd : HasDerivAt H (deriv H 0) 0 := (hH.differentiableAt (by norm_num)).hasDerivAt
  have h₂ : ContDiffAt ℝ 1 (deriv H) 0 :=
    (hH.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have he : deriv (fun s => s * H s) =ᶠ[𝓝 0] (fun s => H s + s * deriv H s) := by
    filter_upwards [hH.eventually (by simp)] with s hs
    have ht := (hasDerivAt_id' s).fun_mul (hs.differentiableAt (by norm_num)).hasDerivAt
    simpa using ht.deriv
  constructor
  · simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul hd
  · have ht := hd.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul
      (h₂.differentiableAt le_rfl).hasDerivAt)
    exact (ht.congr_deriv (by simp [two_mul])).congr_of_eventuallyEq he

theorem quadratic_quotient_jet {B D : ℝ → ℝ} (a d : ℝ) (hB : ContDiffAt ℝ 2 B 0)
    (hD : ContDiffAt ℝ 2 D 0) (h₀ : D 0 = 1) (hd : HasDerivAt D d 0) :
    let K := fun s => s * (a + s * B s) / D s
    HasDerivAt K a 0 ∧ HasDerivAt (deriv K) (2 * (B 0 - a * d)) 0 := by
  have hn : D 0 ≠ 0 := by rw [h₀]; exact one_ne_zero
  let H := fun s => (a + s * B s) / D s
  have hs : ContDiffAt ℝ 2 H 0 :=
    (contDiffAt_const.add (contDiffAt_id.mul hB)).div hD hn
  have hh : HasDerivAt H (B 0 - a * d) 0 := by
    have ht := ((hasDerivAt_const (0 : ℝ) a).fun_add (jet_product hB).1).div hd hn
    simpa [H, h₀] using ht
  have he : (fun s => s * (a + s * B s) / D s) = (fun s => s * H s) := by
    funext s
    simp only [H, mul_div_assoc]
  have hzero : H 0 = a := by simp [H, h₀]
  dsimp only
  rw [he]
  simpa only [hzero, hh.deriv] using jet_product hs

private theorem family_entry_derivative (g h k : Tensor) (c : Chart) (p : X) (i j : I4) :
    HasDerivAt (fun s => family g h k s c p i j) (h c p i j) 0 := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have ht := ((hasDerivAt_const (0 : ℝ) (g c p i j)).fun_add
    (hi.mul_const (h c p i j))).fun_add ((hi.pow 2).mul_const (k c p i j))
  simpa [family, Pi.pow_def] using ht

theorem AdaptedFlat.gram_derivative (A : AdaptedFlat g b c p i j) (h k : Tensor) :
    HasDerivAt (fun s => gram (family g h k s) (coordinateFrame c p A.ne))
      (h c p i i + h c p j j) 0 := by
  simp only [gram_coordinateFrame]
  have hf := family_entry_derivative g h k c p
  have ht := ((hf i i).fun_mul (hf j j)).fun_sub ((hf i j).pow 2)
  simpa [Pi.pow_def, family_at_zero, A.unit₁, A.unit₂, A.perp] using ht

/-- Sectional curvature with the inverse determined by the perturbed metric. -/
def sectionalFamily (g h k : Tensor) (f : Frame) (s : ℝ) : ℝ :=
  sec (family g h k s) (inverseField (family g h k s)) f

/-- The coefficient of s² at the fixed plane. The final term is the
contribution from differentiating the Gram determinant. -/
def planeQuadratic (g h k : Tensor) (c : Chart) (p : X) (i j : I4) : ℝ :=
  planeLinear k c p i j + contract h (inverseField g) c p i j j i -
    contract h (inverseField g) c p i i j j -
    planeLinear h c p i j * (h c p i i + h c p j j)

/-- Equation (1) and the complete second jet on a fixed adapted plane. -/
theorem AdaptedFlat.sectionalFamily_jet (A : AdaptedFlat g b c p i j)
    (hg : IsMetric g b) (hh : Variation h) (hk : Variation k) :
    let K := sectionalFamily g h k (coordinateFrame c p A.ne)
    HasDerivAt K (planeLinear h c p i j) 0 ∧
      HasDerivAt (deriv K) (2 * planeQuadratic g h k c p i j) 0 := by
  let D := fun s => gram (family g h k s) (coordinateFrame c p A.ne)
  let B := fun s => planeLinear k c p i j + residualContract g h k s c p i j j i -
    residualContract g h k s c p i i j j
  have hD : ContDiffAt ℝ 2 D 0 := by
    simp only [D, gram_coordinateFrame, family]
    fun_prop
  have h₀ : D 0 = 1 := by
    simp [D, family_at_zero, gram_coordinateFrame, A.unit₁, A.unit₂, A.perp]
  have hB : ContDiffAt ℝ 2 B 0 :=
    (contDiffAt_const.add (residualContract_contDiffAt hg h k c p i j j i 2)).sub
      (residualContract_contDiffAt hg h k c p i i j j 2)
  have he : sectionalFamily g h k (coordinateFrame c p A.ne) =
      (fun s => s * (planeLinear h c p i j + s * B s) / D s) := by
    funext s
    unfold sectionalFamily sec
    rw [numerator_coordinateFrame, A.curvature_family hg.variation hh hk]
  dsimp only
  rw [he]
  simpa only [B, residualContract_zero, planeQuadratic] using
    quadratic_quotient_jet (planeLinear h c p i j) _ hB hD h₀ (A.gram_derivative h k)

/-! ## Varying the plane and the metric simultaneously -/

private theorem path_second_derivative {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) {γ V : ℝ → ℝ × ℝ} {a : ℝ × ℝ}
    (h₀ : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (V t) t) (hV : HasDerivAt V a 0) :
    deriv (deriv (F ∘ γ)) 0 =
      fderiv ℝ (fderiv ℝ F) 0 (V 0) (V 0) + fderiv ℝ F 0 a := by
  have hc : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ (hγ 0).continuousAt
  have hd : deriv (F ∘ γ) =ᶠ[𝓝 0] (fun y => fderiv ℝ F (γ y) (V y)) := by
    filter_upwards [hc.eventually (hF.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have h₂ : DifferentiableAt ℝ (fderiv ℝ F) (γ 0) := by
    rw [h₀]
    exact (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ht := (h₂.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).clm_apply hV
  rw [hd.deriv_eq]
  simpa only [Function.comp_def, h₀] using ht.deriv

/-- The extra acceleration in the second parameter multiplies only its
first variation, independently of the velocity in the first parameter. -/
theorem quadratic_path_correction {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (s : ℝ) :
    deriv (deriv (fun t => F (t, (t*s)^2))) 0 =
      deriv (deriv (fun t => F (t, 0))) 0 +
        2 * s ^ 2 * deriv (fun t => F (0, t)) 0 := by
  have hp : ∀ t, HasDerivAt (fun t : ℝ => (t, (t*s)^2)) (1, 2*t*s^2) t := by
    intro t
    refine ((hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).mul_const s).fun_pow 2)).congr_deriv ?_
    simp
    ring
  have hv : HasDerivAt (fun t : ℝ => ((1 : ℝ), 2*t*s^2)) (0, 2*s^2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (s^2))
  have hl : ∀ t, HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) t := fun t =>
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
  have h₁ := path_second_derivative hF (γ := fun t => (t, (t*s)^2))
    (V := fun t => (1, 2*t*s^2)) (by simp) hp hv
  have h₂ := path_second_derivative hF (γ := fun t => (t, 0))
    (V := fun _ => (1, 0)) rfl hl (hasDerivAt_const 0 _)
  have h₃ : deriv (fun t => F (0,t)) 0 = fderiv ℝ F 0 (0,1) := by
    have ht : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0,1) 0 :=
      (hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0)
    exact ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ht).deriv
  simp only [Function.comp_def, mul_zero, zero_mul, map_zero, add_zero] at h₁ h₂
  rw [h₁, h₂, h₃, show ((0 : ℝ), 2*s^2) = (2*s^2) • ((0 : ℝ), (1 : ℝ)) by simp,
    map_smul, smul_eq_mul]

/-- Independent coefficients of the two variations. The first coordinate
also parametrizes the plane. -/
def twoParameter (g h k : Tensor) (s : ℝ) (z : ℝ × ℝ) : Tensor :=
  fun c p i j => g c p i j + (z.1 * s) * h c p i j + z.2 * k c p i j

theorem twoParameter_origin (g h k : Tensor) (s : ℝ) : twoParameter g h k s 0 = g := by
  funext c p i j
  simp [twoParameter]

private theorem twoParameter_dg (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (z : ℝ × ℝ) (c : Chart) (p : X) (i j r : I4) :
    dg (twoParameter g h k s z) c p i j r =
      dg g c p i j r + (z.1 * s) * dg h c p i j r + z.2 * dg k c p i j r :=
  partialD_family_aux (hg.entry_diff c i j) (hh.entry_diff c i j) (hk.entry_diff c i j)
    (z.1 * s) z.2 r p

private theorem twoParameter_ddg (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) (z : ℝ × ℝ) (c : Chart) (p : X) (i j r t : I4) :
    ddg (twoParameter g h k s z) c p i j r t =
      ddg g c p i j r t + (z.1 * s) * ddg h c p i j r t + z.2 * ddg k c p i j r t := by
  unfold ddg
  simp only [twoParameter_dg hg hh hk]
  exact partialD_family_aux (hg.dg_diff c i j r) (hh.dg_diff c i j r) (hk.dg_diff c i j r)
    (z.1 * s) z.2 t p

private theorem twoParameter_contract (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {w : ℝ × ℝ} (hw : IsMetric (twoParameter g h k s w) b)
    (c : Chart) (p : X) (i j r t : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun z => contract (twoParameter g h k s z)
      (inverseField (twoParameter g h k s z)) c p i j r t) w := by
  let M (z : ℝ × ℝ) := matrixAt (twoParameter g h k s z) c p
  have hm : ∀ a d, ContDiffAt ℝ n (fun z => M z a d) w := by
    intro a d
    change ContDiffAt ℝ n (fun z : ℝ × ℝ => g c p a d +
      (z.1 * s) * h c p a d + z.2 * k c p a d) w
    fun_prop
  have hd : (M w).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c p)
    ext a d
    simp only [M, Matrix.mul_apply, Matrix.one_apply]
    exact hw.inverse c p a d
  have hΓ (a d l : I4) :
      ContDiffAt ℝ n (fun z => christoffel (twoParameter g h k s z) c p a d l) w := by
    simp only [christoffel, twoParameter_dg hg hh hk]
    fun_prop
  unfold contract
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro d _
  exact ((hΓ i j a).mul (inverse_contDiffAt hm hd a d)).mul (hΓ r t d)

theorem twoParameter_curvature (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {w : ℝ × ℝ} (hw : IsMetric (twoParameter g h k s w) b)
    (c : Chart) (p : X) (i j r t : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun z => curvature (twoParameter g h k s z)
      (inverseField (twoParameter g h k s z)) c p i j r t) w := by
  unfold curvature
  apply ContDiffAt.sub
  · apply ContDiffAt.add
    · simp only [twoParameter_ddg hg hh hk]
      fun_prop
    · exact twoParameter_contract hg hh hk s hw c p i t j r n
  · exact twoParameter_contract hg hh hk s hw c p i r j t n

private theorem twoParameter_eval (g h k : Tensor) (s : ℝ) (c : Chart) (p : X)
    {w : ℝ × ℝ} {u v : ℝ → X} {n : ℕ} (hu : ContDiffAt ℝ n u w.1) (hv : ContDiffAt ℝ n v w.1) :
    ContDiffAt ℝ n (fun z => eval (twoParameter g h k s z) c p (u z.1) (v z.1)) w := by
  unfold eval
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro d _
  have h₁ : ContDiffAt ℝ n (fun z : ℝ × ℝ => u z.1 a) w :=
    (contDiffAt_pi.mp hu a).comp (f := (Prod.fst : ℝ × ℝ → ℝ))
        (g := fun x => u x a) w contDiffAt_fst
  have h₂ : ContDiffAt ℝ n (fun z : ℝ × ℝ => v z.1 d) w :=
    (contDiffAt_pi.mp hv d).comp (f := (Prod.fst : ℝ × ℝ → ℝ))
        (g := fun x => v x d) w contDiffAt_fst
  exact ((show ContDiffAt ℝ n (fun z => twoParameter g h k s z c p a d) w by
    unfold twoParameter
    fun_prop).mul h₁).mul h₂

def movingSection (g h k : Tensor) (s : ℝ) (c : Chart) (p : X)
    (u v : ℝ → X) (z : ℝ × ℝ) : ℝ :=
  sectionalAt (twoParameter g h k s z) (inverseField (twoParameter g h k s z))
    c p (u z.1) (v z.1)

/-- Joint smoothness follows from the coordinate formula, without a
differentiability assumption on the sectional curvature itself. -/
theorem movingSection_contDiffAt_of_metric (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {w : ℝ × ℝ} (hw : IsMetric (twoParameter g h k s w) b)
    {u v : ℝ → X} {n : ℕ} (hu : ContDiffAt ℝ n u w.1) (hv : ContDiffAt ℝ n v w.1)
    (h₀ : areaSquared (twoParameter g h k s w) c p (u w.1) (v w.1) ≠ 0) :
    ContDiffAt ℝ n (movingSection g h k s c p u v) w := by
  unfold movingSection sectionalAt
  apply ContDiffAt.div
  · apply ContDiffAt.sum
    intro a _
    apply ContDiffAt.sum
    intro d _
    apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.sum
    intro m _
    have h₁ (r : I4) : ContDiffAt ℝ n (fun z : ℝ × ℝ => u z.1 r) w :=
      (contDiffAt_pi.mp hu r).comp (f := (Prod.fst : ℝ × ℝ → ℝ))
        (g := fun x => u x r) w contDiffAt_fst
    have h₂ (r : I4) : ContDiffAt ℝ n (fun z : ℝ × ℝ => v z.1 r) w :=
      (contDiffAt_pi.mp hv r).comp (f := (Prod.fst : ℝ × ℝ → ℝ))
        (g := fun x => v x r) w contDiffAt_fst
    exact ((((twoParameter_curvature hg hh hk s hw c p a d l m n).mul (h₁ a)).mul
      (h₂ d)).mul (h₁ l)).mul (h₂ m)
  · exact ((twoParameter_eval g h k s c p (w := w) hu hu).mul (twoParameter_eval g h k s c p (w := w) hv hv)).sub
      ((twoParameter_eval g h k s c p (w := w) hu hv).pow 2)
  · exact h₀

theorem movingSection_contDiffAt (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {u v : ℝ → X} {n : ℕ} (hu : ContDiffAt ℝ n u 0) (hv : ContDiffAt ℝ n v 0)
    (h₀ : areaSquared g c p (u 0) (v 0) ≠ 0) :
    ContDiffAt ℝ n (movingSection g h k s c p u v) 0 := by
  have hm : IsMetric (twoParameter g h k s 0) b := by rw [twoParameter_origin]; exact hg
  apply movingSection_contDiffAt_of_metric hg.variation hh hk s hm hu hv
  rw [twoParameter_origin]
  exact h₀

theorem zero_variation : Variation (0 : Tensor) := by
  constructor
  · intro c i j n
    exact contDiff_const
  · intro c p i j
    rfl
  · simp [Compatible, eval]

theorem twoParameter_axis (g h k : Tensor) (s t : ℝ) :
    twoParameter g h k s (0, t) = family g k 0 t := by
  funext c p i j
  simp [twoParameter, family]

theorem twoParameter_base (g h k : Tensor) (s t : ℝ) :
    twoParameter g h k s (t, 0) = family g h 0 (t*s) := by
  funext c p i j
  simp [twoParameter, family]

def sectionalAlong (g h k : Tensor) (s : ℝ) (c : Chart) (p : X)
    (u v : ℝ → X) (t : ℝ) : ℝ :=
  sectionalAt (family g h k (t*s)) (inverseField (family g h k (t*s))) c p (u t) (v t)

/-- On a moving plane the second derivative changes by exactly twice the
linearized curvature of the correction, times the square of the speed.
Neither the plane velocity nor the first variation is required to vanish. -/
theorem AdaptedFlat.moving_correction (A : AdaptedFlat g b c p i j)
    (hg : IsMetric g b) (hh : Variation h) (hk : Variation k) (s : ℝ)
    {u v : ℝ → X} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0)
    (h₁ : u 0 = e i) (h₂ : v 0 = e j) :
    deriv (deriv (sectionalAlong g h k s c p u v)) 0 =
      deriv (deriv (sectionalAlong g h 0 s c p u v)) 0 + 2*s^2 * planeLinear k c p i j := by
  have h₀ : areaSquared g c p (u 0) (v 0) ≠ 0 := by
    rw [h₁, h₂]
    change gram g (coordinateFrame c p A.ne) ≠ 0
    simp [gram_coordinateFrame, A.unit₁, A.unit₂, A.perp]
  have hF := movingSection_contDiffAt hg hh hk s (n := 2) hu hv h₀
  have he : (fun t => movingSection g h k s c p u v (0,t)) =
      sectionalFamily g k 0 (coordinateFrame c p A.ne) := by
    funext t
    simp only [movingSection, twoParameter_axis, h₁, h₂]
    rfl
  have hl : (fun t => movingSection g h k s c p u v (t,0)) =
      sectionalAlong g h 0 s c p u v := by
    funext t
    simp only [movingSection, twoParameter_base, sectionalAlong]
  have ht := quadratic_path_correction hF s
  rw [hl, he, (A.sectionalFamily_jet hg hk zero_variation).1.deriv] at ht
  exact ht

theorem sectionalAlong_contDiffAt (hg : Variation g) (hh : Variation h) (hk : Variation k)
    {s t : ℝ} (hm : IsMetric (family g h k (t*s)) b)
    {u v : ℝ → X} {n : ℕ} (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v t)
    (h₀ : areaSquared (family g h k (t*s)) c p (u t) (v t) ≠ 0) :
    ContDiffAt ℝ n (sectionalAlong g h k s c p u v) t := by
  let γ := fun t : ℝ => (t, (t*s)^2)
  have hγ : ContDiffAt ℝ n γ t := by unfold γ; fun_prop
  have hf : ContDiffAt ℝ n (movingSection g h k s c p u v) (γ t) :=
    movingSection_contDiffAt_of_metric hg hh hk s (w := γ t) (b := b) hm hu hv h₀
  exact hf.comp t hγ

theorem sectionalFamily_contDiffAt (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    (f : Frame) (n : ℕ) : ContDiffAt ℝ n (sectionalFamily g h k f) 0 := by
  have hm : IsMetric (family g h k (0*1)) b := by simp [family_at_zero, hg]
  have ha : areaSquared (family g h k (0*1)) f.chart f.point f.u f.v ≠ 0 :=
    (hm.gram_pos f).ne'
  have ht := sectionalAlong_contDiffAt hg.variation hh hk (s := 1) (t := 0) hm
    (u := fun _ => f.u) (v := fun _ => f.v) (n := n) contDiffAt_const contDiffAt_const ha
  unfold sectionalAlong at ht
  simp only [mul_one] at ht
  exact ht

theorem quadratic_path_tangent {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (s : ℝ) :
    deriv (fun t => F (t, (t*s)^2)) 0 = deriv (fun t => F (t, 0)) 0 := by
  have hp : HasDerivAt (fun t : ℝ => (t, (t*s)^2)) (1, 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).mul_const s).fun_pow 2)
  have hl : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)
  have hp' : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ), ((0 : ℝ)*s)^2) := by
    simpa using (hF.differentiableAt (by norm_num)).hasFDerivAt
  exact (hp'.comp_hasDerivAt 0 hp).deriv.trans
    (((hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0 hl).deriv.symm)

/-- The moving-plane correction applies even if the fixed atlas is not adapted.
In this form the fixed-plane derivative is still in the original coordinates. -/
theorem sectionalAlong_correction (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    (s : ℝ) {u v : ℝ → X} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0)
    (h₀ : areaSquared g c p (u 0) (v 0) ≠ 0) :
    deriv (sectionalAlong g h k s c p u v) 0 =
      deriv (sectionalAlong g h 0 s c p u v) 0 ∧
    deriv (deriv (sectionalAlong g h k s c p u v)) 0 =
      deriv (deriv (sectionalAlong g h 0 s c p u v)) 0 +
        2*s^2 * deriv (fun t => sectionalAt (family g k 0 t)
          (inverseField (family g k 0 t)) c p (u 0) (v 0)) 0 := by
  have hf := movingSection_contDiffAt hg hh hk s (n := 2) hu hv h₀
  have he : (fun t => movingSection g h k s c p u v (0,t)) =
      (fun t => sectionalAt (family g k 0 t) (inverseField (family g k 0 t)) c p (u 0) (v 0)) := by
    funext t
    simp only [movingSection, twoParameter_axis]
  have hl : (fun t => movingSection g h k s c p u v (t,0)) =
      sectionalAlong g h 0 s c p u v := by
    funext t
    simp only [movingSection, twoParameter_base, sectionalAlong]
  have ht := quadratic_path_tangent hf s
  have hq := quadratic_path_correction hf s
  rw [hl] at ht
  rw [hl, he] at hq
  exact ⟨ht, hq⟩

end Twisted.Atlas

namespace Twisted.Motion
open Atlas

variable {d : Data} {f : Frame} {g h k b : Tensor}

def GraphPath.sectional (p : GraphPath d f) (g h k : Tensor) (s t : ℝ) : ℝ :=
  sec (family g h k (t*s)) (inverseField (family g h k (t*s))) (p.frame t)

theorem displace_contDiffAt (u v : X) (t : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (displace u v) t := by
  unfold displace
  fun_prop

theorem GraphPath.sectional_contDiffAt (p : GraphPath d f)
    (hg : Variation g) (hh : Variation h) (hk : Variation k)
    {s t : ℝ} (hm : IsMetric (family g h k (t*s)) b) (n : ℕ) :
    ContDiffAt ℝ n (p.sectional g h k s) t :=
  sectionalAlong_contDiffAt hg hh hk (s := s) (t := t) hm (c := f.chart) (p := f.point)
    (displace_contDiffAt f.u p.du t n) (displace_contDiffAt f.v p.dv t n)
    (hm.gram_pos (p.frame t)).ne'

theorem GraphPath.sectional_correction (p : GraphPath d f)
    (hg : IsMetric g b) (hh : Variation h) (hk : Variation k) (s : ℝ) :
    deriv (p.sectional g h k s) 0 = deriv (p.sectional g h 0 s) 0 ∧
    deriv (deriv (p.sectional g h k s)) 0 =
      deriv (deriv (p.sectional g h 0 s)) 0 +
        2*s^2 * deriv (sectionalFamily g k 0 (p.frame 0)) 0 :=
  sectionalAlong_correction hg hh hk s (c := f.chart) (p := f.point)
    (displace_contDiffAt f.u p.du 0 2) (displace_contDiffAt f.v p.dv 0 2)
    (hg.gram_pos (p.frame 0)).ne'

open Filter Topology

private theorem twice_diff_deriv {K : ℝ → ℝ} {t : ℝ}
    (hs : ContDiffAt ℝ 3 K t) : ContDiffAt ℝ 2 (deriv K) t :=
  (hs.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem once_diff_deriv {K : ℝ → ℝ} {t : ℝ}
    (hs : ContDiffAt ℝ 2 K t) : ContDiffAt ℝ 1 (deriv K) t :=
  (hs.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem deriv_sub_square {K : ℝ → ℝ} {t : ℝ} (hK : ContDiffAt ℝ 3 K t) (a : ℝ) :
    deriv (fun x => K x - x^2*a) t = deriv K t - 2*t*a := by
  have ht := (hK.differentiableAt (by norm_num)).hasDerivAt.fun_sub
    (((hasDerivAt_id' t).fun_pow 2).mul_const a)
  simpa using ht.deriv

private theorem deriv₂_sub_square {K : ℝ → ℝ} {t : ℝ} (hK : ContDiffAt ℝ 3 K t) (a : ℝ) :
    deriv (deriv (fun x => K x - x^2*a)) t = deriv (deriv K) t - 2*a := by
  have he : deriv (fun x => K x - x^2*a) =ᶠ[𝓝 t] (fun x => deriv K x - 2*x*a) := by
    filter_upwards [hK.eventually (by simp)] with x hx
    exact deriv_sub_square hx a
  rw [he.deriv_eq]
  have ht := ((twice_diff_deriv hK).differentiableAt (by norm_num)).hasDerivAt.fun_sub
    (((hasDerivAt_id' t).const_mul 2).mul_const a)
  simpa using ht.deriv

theorem deriv₃_sub_square {K : ℝ → ℝ} {t : ℝ} (hK : ContDiffAt ℝ 3 K t) (a : ℝ) :
    deriv (deriv (deriv (fun x => K x - x^2*a))) t = deriv (deriv (deriv K)) t := by
  have he : deriv (deriv (fun x => K x - x^2*a)) =ᶠ[𝓝 t]
      (fun x => deriv (deriv K) x - 2*a) := by
    filter_upwards [hK.eventually (by simp)] with x hx
    exact deriv₂_sub_square hx a
  rw [he.deriv_eq]
  exact (((once_diff_deriv (twice_diff_deriv hK)).differentiableAt le_rfl).hasDerivAt.sub_const
    (2*a)).deriv

theorem ThirdOrder.of_square {K : ℝ → ℝ} {a D : ℝ} (h₀ : K 0 = 0)
    (h₁ : deriv K 0 = 0) (h₂ : deriv (deriv K) 0 = 2*a)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 K x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv K)) x| ≤ D) :
    ThirdOrder (fun x => K x - x^2*a) D := by
  have hz := hK 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 (fun y => K y - y^2*a) x :=
    fun x hx => (hK x hx).sub ((contDiffAt_id.pow 2).mul contDiffAt_const)
  exact {
    zero := by simp [h₀]
    first := by rw [deriv_sub_square hz a, h₁]; simp
    second := by rw [deriv₂_sub_square hz a, h₂, sub_self]
    d₀ := fun x hx => (hd x hx).differentiableAt (by norm_num)
    d₁ := fun x hx => (twice_diff_deriv (hd x hx)).differentiableAt (by norm_num)
    d₂ := fun x hx => (once_diff_deriv (twice_diff_deriv (hd x hx))).differentiableAt le_rfl
    bound := fun x hx => by rw [deriv₃_sub_square (hK x hx) a]; exact hb x hx }

/-- The uncorrected graph jet and the first variation on the fixed plane
determine the corrected graph jet. The remaining derivative bound is on
the curvature itself. -/
theorem GraphPath.onGraph_of_uncorrected (p : GraphPath d f)
    (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    {j : TiltJet} {ρ μ B C : ℝ}
    (hμ₁ : μ * (j.first.R + j.first.A) ≤ j.first.det)
    (hμ₂ : μ * (j.second.R + j.second.A) ≤ j.second.det)
    (hc : 4 * (center j).sq ≤ B ^ 2) (hr : 32 * C * p.r ≤ μ)
    (hm : ∀ y : ℝ, 0 ≤ y → y < ρ → IsMetric (family g h k y) (inverseField (family g h k y)))
    (h₀ : sec g (inverseField g) (p.frame 0) = 0)
    (h₁ : ∀ s : ℝ, 0 < s → s < ρ → deriv (p.sectional g h 0 s) 0 = 0)
    (h₂ : ∀ s : ℝ, 0 < s → s < ρ →
      deriv (deriv (p.sectional g h 0 s)) 0 = 2 * model j s p.b)
    (hb : ∀ s : ℝ, 0 < s → s < ρ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |deriv (deriv (deriv (p.sectional g h k s))) t| ≤ C * (p.r + s) ^ 3) :
    OnGraph p (fun y => sec (family g h k y) (inverseField (family g h k y))) j
      (deriv (sectionalFamily g k 0 (p.frame 0)) 0) ρ μ B C := by
  refine ⟨hμ₁, hμ₂, hc, hr, ?_⟩
  intro s hs hs'
  obtain ⟨he, hq⟩ := p.sectional_correction hg hh hk s
  apply ThirdOrder.of_square (K := p.sectional g h k s)
  · simpa [sectional, family_at_zero] using h₀
  · exact he.trans (h₁ s hs hs')
  · rw [hq, h₂ s hs hs']
    ring
  · intro t ht
    exact p.sectional_contDiffAt hg.variation hh hk
      (hm (t*s) (mul_nonneg ht.1 hs.le) ((mul_le_of_le_one_left hs.le ht.2).trans_lt hs')) 3
  · exact hb s hs hs'

end Twisted.Motion
end

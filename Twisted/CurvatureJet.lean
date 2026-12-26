import Twisted.CoreDepth

noncomputable section
set_option autoImplicit false

/-!
# Sectional curvature along a quadratic family in adapted coordinates

All derivatives use the operators in Target. The hypotheses on the coordinate
pair concern the unperturbed metric at a single point only.
-/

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
  poly_close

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

variable {c : Chart} {p : X} {i j : I4}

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

/-- Sectional curvature with the inverse determined by the perturbed metric. -/
def sectionalFamily (g h k : Tensor) (f : Frame) (s : ℝ) : ℝ :=
  sec (family g h k s) (inverseField (family g h k s)) f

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
    poly_close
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

/-!
# Curvature gain from the normal two-jet

At a core the two families agree in value and first derivatives. Thus
all of the curvature change comes from the second derivatives of the
metric. We contract the change with an arbitrary real frame before
specializing to an orthonormal mixed pair.
-/

namespace Twisted.Atlas

variable {g h k₀ k : Tensor} {B : ℝ} {c : Chart} {p : X} {f : Frame}

theorem CoreJet.value_family (J : CoreJet g k₀ k c p B) (h : Tensor) (s : ℝ) :
    family g h k s c p = family g h k₀ s c p := by
  funext i j
  simp only [family, J.value]

theorem CoreJet.gram_family (J : CoreJet g k₀ k f.chart f.point B) (h : Tensor) (s : ℝ) :
    gram (family g h k s) f = gram (family g h k₀ s) f := by
  simp only [gram, eval, J.value_family h s]

theorem CoreJet.inverse_family (J : CoreJet g k₀ k c p B) (h : Tensor) (s : ℝ) :
    inverseField (family g h k s) c p = inverseField (family g h k₀ s) c p := by
  funext i j
  simp only [inverseField, matrixAt, J.value_family h s]

theorem CoreJet.contract_family (J : CoreJet g k₀ k c p B) (hg : Variation g)
    (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) (i j a b : I4) :
    contract (family g h k s) (inverseField (family g h k s)) c p i j a b =
      contract (family g h k₀ s) (inverseField (family g h k₀ s)) c p i j a b := by
  simp only [contract, J.inverse_family h s, christoffel, dg_family hg hh hk,
    dg_family hg hh hk₀, J.first]

theorem CoreJet.curvature_family_sub (J : CoreJet g k₀ k c p B) (hg : Variation g)
    (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) (i j a b : I4) :
    curvature (family g h k s) (inverseField (family g h k s)) c p i j a b -
    curvature (family g h k₀ s) (inverseField (family g h k₀ s)) c p i j a b =
      s ^ 2 * B * (normalForm c p (e i) (e a) * g c p j b +
        g c p i a * normalForm c p (e j) (e b) -
        normalForm c p (e i) (e b) * g c p j a -
        g c p i b * normalForm c p (e j) (e a)) := by
  simp only [curvature, J.contract_family hg hh hk₀ hk s, ddg_family hg hh hk,
    ddg_family hg hh hk₀, J.second]
  poly_close

theorem normalForm_sum (c : Chart) (p u v : X) :
    (∑ i : I4, ∑ j : I4, normalForm c p (e i) (e j) * u i * v j) =
      normalForm c p u v := by
  simp [normalForm, e, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib]
  poly_close

private theorem sum_change (N G : I4 → I4 → ℝ) (u v : X) (a : ℝ) :
    (∑ i : I4, ∑ j : I4, ∑ r : I4, ∑ t : I4,
      a * (N i r * G j t + G i r * N j t - N i t * G j r - G i t * N j r) *
        u i * v j * u r * v t) =
    a * ((∑ i, ∑ r, N i r * u i * u r) * (∑ j, ∑ t, G j t * v j * v t) +
      (∑ i, ∑ r, G i r * u i * u r) * (∑ j, ∑ t, N j t * v j * v t) -
      (∑ i, ∑ t, N i t * u i * v t) * (∑ j, ∑ r, G j r * v j * u r) -
      (∑ i, ∑ t, G i t * u i * v t) * (∑ j, ∑ r, N j r * v j * u r)) := by
  calc
    _ = ∑ i : I4, ∑ j : I4, ∑ r : I4, ∑ t : I4, a *
        ((N i r * u i * u r) * (G j t * v j * v t) +
        (G i r * u i * u r) * (N j t * v j * v t) -
        (N i t * u i * v t) * (G j r * v j * u r) -
        (G i t * u i * v t) * (N j r * v j * u r)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      poly_close
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The change in the sectional numerator for any frame, without
normalization or any assumption on the position of the plane. -/
theorem CoreJet.numerator_family_sub (J : CoreJet g k₀ k f.chart f.point B)
    (hg : Variation g) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) :
    numerator (family g h k s) (inverseField (family g h k s)) f -
    numerator (family g h k₀ s) (inverseField (family g h k₀ s)) f =
      s ^ 2 * B * (normalForm f.chart f.point f.u f.u * eval g f.chart f.point f.v f.v +
        eval g f.chart f.point f.u f.u * normalForm f.chart f.point f.v f.v -
        normalForm f.chart f.point f.u f.v * eval g f.chart f.point f.v f.u -
        eval g f.chart f.point f.u f.v * normalForm f.chart f.point f.v f.u) := by
  unfold numerator
  simp only [← Finset.sum_sub_distrib, ← sub_mul, J.curvature_family_sub hg hh hk₀ hk s]
  simpa only [normalForm_sum, eval] using
    sum_change (fun i j => normalForm f.chart f.point (e i) (e j))
      (g f.chart f.point) f.u f.v (s^2 * B)

open Filter Topology

/-- For a normalized mixed pair, the coefficient of s² increases by B.
The linear term is unchanged. Neither assertion requires a flat initial
plane or vanishing first variation. -/
theorem CoreJet.sec_family_jet_of_change {b : Tensor}
    (hg : IsMetric g b) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k)
    (hchange : ∀ s, sec (family g h k s) (inverseField (family g h k s)) f -
        sec (family g h k₀ s) (inverseField (family g h k₀ s)) f =
        s ^ 2 * B / gram (family g h k₀ s) f)
    (hA : gram g f = 1) :
    deriv (sectionalFamily g h k f) 0 = deriv (sectionalFamily g h k₀ f) 0 ∧
    deriv (deriv (sectionalFamily g h k f)) 0 =
      deriv (deriv (sectionalFamily g h k₀ f)) 0 + 2 * B := by
  let F := sectionalFamily g h k f
  let G := sectionalFamily g h k₀ f
  let D := fun s => gram (family g h k₀ s) f
  have hD : ContDiffAt ℝ 2 D 0 := by
    simp only [D, gram, eval_family]
    fun_prop
  have h₀ : D 0 = 1 := by simp [D, family_at_zero, hA]
  have hq := quadratic_quotient_jet (B := fun _ => B) 0 _ contDiffAt_const hD h₀
    (hD.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun s => s * (0 + s * B) / D s) = (fun s => F s - G s) := by
    funext s
    unfold F G sectionalFamily
    rw [hchange s]
    simp only [D, zero_add, sq, mul_assoc]
  dsimp only at hq
  rw [he] at hq
  have hF : ContDiffAt ℝ 2 F 0 := sectionalFamily_contDiffAt hg hh hk f 2
  have hG : ContDiffAt ℝ 2 G 0 := sectionalFamily_contDiffAt hg hh hk₀ f 2
  have hsub : deriv (fun s => F s - G s) =ᶠ[𝓝 0] fun s => deriv F s - deriv G s := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with s hf hg'
    exact ((hf.differentiableAt (by norm_num)).hasDerivAt.fun_sub
      (hg'.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hf : ContDiffAt ℝ 1 (deriv F) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hg' : ContDiffAt ℝ 1 (deriv G) 0 :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have h₁ := hq.1.deriv
  have h₂ := hq.2.deriv
  rw [hsub.eq_of_nhds] at h₁
  rw [hsub.deriv_eq, ((hf.differentiableAt le_rfl).hasDerivAt.fun_sub
    (hg'.differentiableAt le_rfl).hasDerivAt).deriv, zero_mul, sub_zero] at h₂
  exact ⟨sub_eq_zero.mp h₁, (sub_eq_iff_eq_add.mp h₂).trans (add_comm _ _)⟩

end Twisted.Atlas

/-! The curvature change of the actual correction on a core plane. -/

namespace Twisted.Atlas
open Hopf

def scaledTensor (C : ℝ) (k : Tensor) : Tensor := fun c p i j => C * k c p i j

theorem eval_scaledTensor (C : ℝ) (k : Tensor) (c : Chart) (p u v : X) :
    eval (scaledTensor C k) c p u v = C * eval k c p u v := by
  simp only [eval, scaledTensor, Finset.mul_sum, mul_assoc]

theorem Variation.scaled {k : Tensor} (hk : Variation k) (C : ℝ) :
    Variation (scaledTensor C k) := by
  refine ⟨fun c i j n => contDiff_const.mul (hk.smooth c i j n),
    fun c p i j => congrArg (C * ·) (hk.symmetry c p i j), ?_, ?_⟩
  · intro a b p hp u v
    rw [eval_scaledTensor, eval_scaledTensor, hk.transition.1 a b p hp]
  · intro a b p hp u v
    rw [eval_scaledTensor, eval_scaledTensor, hk.transition.2 a b p hp]

def secondCoefficient (g h k : Tensor) (f : Frame) : ℝ :=
  deriv (deriv (sectionalFamily g h k f)) 0 / 2

/-!
# Compact sets of orthonormal two-frames

Over a closed coordinate ball, minimize the metric on the product with
the fixed coordinate unit sphere. The positive minimum bounds the
coordinate norm of every metric unit vector uniformly in the base point.
-/

abbrev Triple := X × X × X

def unitFrames (g : Tensor) (c : Chart) : Set Triple :=
  {x | x.1 ∈ Metric.closedBall (0 : X) 1 ∧
    eval g c x.1 x.2.1 x.2.1 = 1 ∧ eval g c x.1 x.2.2 x.2.2 = 1 ∧
    eval g c x.1 x.2.1 x.2.2 = 0}

/-- If all minors vanished, then uᵢ v = vᵢ u. Pairing with u on
the left would force every vᵢ to vanish. -/
theorem unitFrames_independent {g : Tensor} {c : Chart} {x : Triple}
    (hx : x ∈ unitFrames g c) :
    ∃ i j : I4, x.2.1 i * x.2.2 j ≠ x.2.1 j * x.2.2 i := by
  obtain ⟨_,hu,hv,huv⟩ := hx
  rw [← coordinateForm_eval] at hu hv huv
  by_contra! h
  have hz : x.2.2 = 0 := by
    funext i
    have he : x.2.1 i • x.2.2 = x.2.2 i • x.2.1 := by
      funext j
      change x.2.1 i * x.2.2 j = x.2.2 i * x.2.1 j
      rw [h i j,mul_comm]
    have he' := congrArg (coordinateForm g c x.1 x.2.1) he
    simpa only [map_smul,hu,huv,smul_eq_mul,mul_zero,mul_one] using he'.symm
  rw [hz,map_zero] at hv
  exact zero_ne_one hv

def unitFrame (g : Tensor) (c : Chart) (x : Triple) (hx : x ∈ unitFrames g c) : Frame :=
  ⟨c,x.1,x.2.1,x.2.2,unitFrames_independent hx⟩

theorem gram_unitFrame (g : Tensor) (c : Chart) (x : Triple) (hx : x ∈ unitFrames g c) :
    gram g (unitFrame g c x hx) = 1 := by simp [gram,unitFrame,hx.2.1,hx.2.2.1,hx.2.2.2]

variable {g inv : Tensor}

theorem IsMetric.closed_unitFrames (hg : IsMetric g inv) (c : Chart) :
    IsClosed (unitFrames g c) := by
  have hu : Continuous (fun x : Triple => x.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun x : Triple => x.2.2) := continuous_snd.comp continuous_snd
  have hB : Continuous (fun x : Triple => coordinateForm g c x.1) :=
    (hg.coordinateForm_smooth c).continuous.comp continuous_fst
  simp only [unitFrames, ← coordinateForm_eval, Set.setOf_and]
  exact (Metric.isClosed_closedBall.preimage continuous_fst).inter
    ((isClosed_eq ((hB.clm_apply hu).clm_apply hu) continuous_const).inter
      ((isClosed_eq ((hB.clm_apply hv).clm_apply hv) continuous_const).inter
        (isClosed_eq ((hB.clm_apply hu).clm_apply hv) continuous_const)))

theorem IsMetric.uniform_unit_lower (hg : IsMetric g inv) (c : Chart) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ Metric.closedBall (0 : X) 1,
      ∀ u ∈ Metric.sphere (0 : X) 1, m ≤ eval g c p u u := by
  have hK := (isCompact_closedBall (0 : X) 1).prod (isCompact_sphere (0 : X) 1)
  have hn : (Metric.closedBall (0 : X) 1 ×ˢ Metric.sphere (0 : X) 1).Nonempty :=
    ⟨(0,1), by simp⟩
  have hc : Continuous (fun x : X × X => eval g c x.1 x.2 x.2) := by
    simp only [← coordinateForm_eval]
    exact (((hg.coordinateForm_smooth c).continuous.comp continuous_fst).clm_apply
      continuous_snd).clm_apply continuous_snd
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hc.continuousOn
  have hu0 : x.2 ≠ 0 := by
    have hs : x.2 ∈ Metric.sphere (0 : X) 1 := hx.2
    intro h
    simp [h] at hs
  refine ⟨eval g c x.1 x.2 x.2, hg.definite c x.1 x.2 hu0, ?_⟩
  intro p hp u hu
  exact hmin (a := (p,u)) ⟨hp,hu⟩

private theorem eval_rescaled (g : Tensor) (c : Chart) (p v : X) (r : ℝ) :
    eval g c p (r • v) (r • v) = r * (r * eval g c p v v) := by
  simp only [← coordinateForm_eval, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem norm_bound (r m : ℝ) (hr : 0 < r) (hm : 0 < m)
    (h : m ≤ r⁻¹ * (r⁻¹ * 1)) : r ≤ Real.sqrt (1 / m) := by
  rw [Real.le_sqrt hr.le (by positivity),le_div_iff₀ hm]
  calc
    _ ≤ r ^ 2 * (r⁻¹ * (r⁻¹ * 1)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 := by field_simp

theorem IsMetric.bound_unit_vectors (hg : IsMetric g inv) (c : Chart) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ Metric.closedBall (0 : X) 1,
      ∀ v, eval g c p v v = 1 → v ∈ Metric.closedBall (0 : X) R := by
  obtain ⟨m,hm,hlo⟩ := hg.uniform_unit_lower c
  refine ⟨Real.sqrt (1 / m), by positivity, ?_⟩
  intro p hp v hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [eval] at hv
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv0
  have h := hlo p hp _ hs
  rw [eval_rescaled,hv] at h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_bound _ _ (norm_pos_iff.mpr hv0) hm h

theorem IsMetric.compact_unitFrames (hg : IsMetric g inv) (c : Chart) :
    IsCompact (unitFrames g c) := by
  obtain ⟨R,_,hR⟩ := hg.bound_unit_vectors c
  have hB := isCompact_closedBall (0 : X) R
  apply ((isCompact_closedBall (0 : X) 1).prod (hB.prod hB)).of_isClosed_subset
    (hg.closed_unitFrames c)
  intro x hx
  exact ⟨hx.1,hR _ hx.1 _ hx.2.1,hR _ hx.1 _ hx.2.2.1⟩

end Twisted.Atlas

/-!
# Invariance of sectional curvature under changes of frame

The point and chart are fixed. We use the same two linear combinations of
the original vectors for every metric in the varying family.
-/

namespace Twisted.Atlas
open scoped Matrix

def frameMix (u v : X) (a b : ℝ) : X := fun i => a * u i + b * v i

theorem inverseField_symm_at {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (i j : I4) :
    inverseField g c p i j = inverseField g c p j i := by
  have ht : (matrixAt g c p)ᵀ = matrixAt g c p := by
    ext a b
    exact hs b a
  have hh : ((matrixAt g c p)⁻¹)ᵀ = (matrixAt g c p)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,ht]
  exact congrArg (fun M : Matrix I4 I4 ℝ => M j i) hh

theorem contract_interchange (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (i j k l : I4) :
    contract g h c p i j k l = contract g h c p k l i j := by
  unfold contract
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [hs b a]
  ring

theorem curvature_swap_first (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (i j k l : I4) :
    curvature g h c p j i k l = - curvature g h c p i j k l := by
  unfold curvature
  rw [contract_interchange g hs j l i k, contract_interchange g hs j k i l]
  poly_close

theorem curvature_swap_last (g h : Tensor) (c : Chart) (p : X) (i j k l : I4) :
    curvature g h c p i j l k = - curvature g h c p i j k l := by
  unfold curvature
  poly_close

private def pairValue (M : I4 → I4 → ℝ) (u v : X) :=
  ∑ i : I4, ∑ j : I4, M i j * u i * v j

private theorem pairValue_mix (M : I4 → I4 → ℝ) (u v : X) (a b d e : ℝ) :
    pairValue M (frameMix u v a b) (frameMix u v d e) =
      (a*d) * pairValue M u u + (a*e) * pairValue M u v +
      (b*d) * pairValue M v u + (b*e) * pairValue M v v := by
  simp only [pairValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold frameMix
  poly_close

private theorem pairValue_scale (M : I4 → I4 → ℝ) (u v : X) (a : ℝ) :
    pairValue (fun i j => a*M i j) u v = a * pairValue M u v := by
  simp only [pairValue, Finset.mul_sum, mul_assoc]

private theorem pairValue_skew (M : I4 → I4 → ℝ)
    (h : ∀ i j, M j i = -M i j) (u v : X) (a b d e : ℝ) :
    pairValue M (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d) * pairValue M u v := by
  have he (x y : X) : pairValue M y x = -pairValue M x y := by
    unfold pairValue
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h i j]
    poly_close
  have hz (x : X) : pairValue M x x = 0 := by linarith only [he x x]
  rw [pairValue_mix,hz,hz,he u v]
  poly_close

private def pairedCurvature (g h : Tensor) (c : Chart) (p u v : X) :=
  pairValue (fun i j => pairValue (curvature g h c p i j) u v) u v

private theorem pairedCurvature_eq (g h : Tensor) (c : Chart) (p u v : X) :
    pairedCurvature g h c p u v =
    ∑ i : I4, ∑ j : I4, ∑ k : I4, ∑ l : I4,
      curvature g h c p i j k l * u i * v j * u k * v l := by
  simp only [pairedCurvature, pairValue, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

private theorem pairedCurvature_mix (g : Tensor) {h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, h c p i j = h c p j i) (u v : X) (a b d e : ℝ) :
    pairedCurvature g h c p (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d)^2 * pairedCurvature g h c p u v := by
  have hleft (x y : X) (i j : I4) :
      pairValue (curvature g h c p j i) x y = -pairValue (curvature g h c p i j) x y := by
    unfold pairValue
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [curvature_swap_first g hs i j k l]
    ring
  have hr (i j : I4) := pairValue_skew _ (curvature_swap_last g h c p i j) u v a b d e
  unfold pairedCurvature
  rw [pairValue_skew _ (hleft _ _),sq,mul_assoc]
  simp only [hr,pairValue_scale]

theorem eval_frameMix (g : Tensor) (c : Chart) (p u v : X) (a b d e : ℝ) :
    eval g c p (frameMix u v a b) (frameMix u v d e) =
      (a*d)*eval g c p u u + (a*e)*eval g c p u v +
      (b*d)*eval g c p v u + (b*e)*eval g c p v v :=
  pairValue_mix (g c p) u v a b d e

theorem eval_symm_at {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (u v : X) :
    eval g c p v u = eval g c p u v := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hs j i]
  ring

theorem areaSquared_frameMix {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (u v : X) (a b d e : ℝ) :
    areaSquared g c p (frameMix u v a b) (frameMix u v d e) =
      (a*e-b*d)^2 * areaSquared g c p u v := by
  simp only [areaSquared,eval_frameMix,eval_symm_at hs u v]
  poly_close

/-- A GL(2) change acts on the curvature numerator and squared area by
the common factor det². The identities also apply when the new metric
is indefinite or singular, with Lean's total division operation. -/
theorem sectionalAt_frameMix {g h : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i) (hi : ∀ i j, h c p i j = h c p j i)
    (u v : X) {a b d e : ℝ} (hdet : a*e-b*d ≠ 0) :
    sectionalAt g h c p (frameMix u v a b) (frameMix u v d e) =
      sectionalAt g h c p u v := by
  unfold sectionalAt
  rw [← pairedCurvature_eq, ← pairedCurvature_eq, pairedCurvature_mix g hi,
    areaSquared_frameMix hs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hdet)

theorem sectionalAt_inverse_frameMix {g : Tensor} {c : Chart} {p : X}
    (hs : ∀ i j, g c p i j = g c p j i)
    (u v : X) {a b d e : ℝ} (hdet : a*e-b*d ≠ 0) :
    sectionalAt g (inverseField g) c p (frameMix u v a b) (frameMix u v d e) =
      sectionalAt g (inverseField g) c p u v :=
  sectionalAt_frameMix hs (inverseField_symm_at hs) u v hdet

/-- Gram-Schmidt in coefficients. The second vector is proportional to
A v − B u where A = g(u,u) and B = g(u,v). -/
private theorem gramSchmidt_coefficients {A B D : ℝ} (hA : 0 < A)
    (hG : 0 < A*D-B^2) :
    ∃ a b d e : ℝ, a*e-b*d ≠ 0 ∧
      (a*a)*A + (a*b)*B + (b*a)*B + (b*b)*D = 1 ∧
      (d*d)*A + (d*e)*B + (e*d)*B + (e*e)*D = 1 ∧
      (a*d)*A + (a*e)*B + (b*d)*B + (b*e)*D = 0 := by
  let x := Real.sqrt A
  let y := Real.sqrt (A*(A*D-B^2))
  have hx : 0 < x := Real.sqrt_pos.mpr hA
  have hy : 0 < y := Real.sqrt_pos.mpr (mul_pos hA hG)
  have hx₂ : x^2 = A := Real.sq_sqrt hA.le
  have hy₂ : y^2 = A*(A*D-B^2) := Real.sq_sqrt (mul_pos hA hG).le
  refine ⟨x⁻¹, 0, -B/y, A/y, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul,sub_zero]
    positivity
  · simp only [zero_mul,mul_zero,add_zero]
    rw [← mul_inv,← sq,hx₂,inv_mul_cancel₀ hA.ne']
  · field_simp
    nlinarith only [hy₂]
  · field_simp
    poly_close

/-- The change of basis depends only on g at the original frame. -/
theorem IsMetric.frameMix_orthonormal {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) :
    ∃ a b d e : ℝ, a*e-b*d ≠ 0 ∧
      eval g f.chart f.point (frameMix f.u f.v a b) (frameMix f.u f.v a b) = 1 ∧
      eval g f.chart f.point (frameMix f.u f.v d e) (frameMix f.u f.v d e) = 1 ∧
      eval g f.chart f.point (frameMix f.u f.v a b) (frameMix f.u f.v d e) = 0 := by
  have hu : f.u ≠ 0 := by
    intro hz
    obtain ⟨i,j,hij⟩ := f.independent
    exact hij (by simp [hz])
  have hA := hg.definite f.chart f.point f.u hu
  have hG := hg.gram_pos f
  unfold gram at hG
  obtain ⟨a,b,d,e,hdet,h₁,h₂,h₃⟩ := gramSchmidt_coefficients hA hG
  refine ⟨a,b,d,e,hdet,?_⟩
  simp only [eval_frameMix,hg.eval_symm f.chart f.point f.v f.u]
  exact ⟨h₁,h₂,h₃⟩

/-- Choose one orthonormal frame in the same chart and at the same point.
It gives the identical sectional value for every symmetric tensor and its
computed inverse. No positivity interval for a perturbed family is needed. -/
theorem IsMetric.normalize_frame_symm {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ m : Tensor, (∀ i j, m f.chart f.point i j = m f.chart f.point j i) →
        sectionalAt m (inverseField m) f.chart f.point f.u f.v =
        sectionalAt m (inverseField m) f.chart x.1 x.2.1 x.2.2 := by
  obtain ⟨a,b,d,e,hd,h₁,h₂,h₃⟩ := hg.frameMix_orthonormal f
  refine ⟨(f.point,frameMix f.u f.v a b,frameMix f.u f.v d e),
    ⟨hp,h₁,h₂,h₃⟩,rfl,?_⟩
  intro m hm
  exact (sectionalAt_inverse_frameMix hm f.u f.v hd).symm

/-- This version accepts an arbitrary certified inverse. -/
theorem IsMetric.normalize_frame {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ m h : Tensor, IsMetric m h →
        sectionalAt m h f.chart f.point f.u f.v =
        sectionalAt m h f.chart x.1 x.2.1 x.2.2 := by
  obtain ⟨x,hx,he,hm⟩ := hg.normalize_frame_symm f hp
  refine ⟨x,hx,he,?_⟩
  intro m h hmet
  rw [← hmet.inverse_eq]
  exact hm m (hmet.symmetry f.chart f.point)

/-- Equality of the entire lines permits taking derivatives without
differentiating the normalization map. The frame x is chosen before
both variations and the real parameter. -/
theorem IsMetric.normalize_frame_family {g inv : Tensor} (hg : IsMetric g inv)
    (f : Frame) (hp : f.point ∈ Metric.closedBall (0 : X) 1) :
    ∃ x : Triple, ∃ hx : x ∈ unitFrames g f.chart, x.1 = f.point ∧
      ∀ h k : Tensor, Variation h → Variation k →
        sectionalFamily g h k f = sectionalFamily g h k (unitFrame g f.chart x hx) := by
  obtain ⟨x,hx,he,hm⟩ := hg.normalize_frame_symm f hp
  refine ⟨x,hx,he,?_⟩
  intro h k hh hk
  funext s
  exact hm (family g h k s) ((hg.variation.family_tensor hh hk s).symmetry f.chart f.point)

end Twisted.Atlas

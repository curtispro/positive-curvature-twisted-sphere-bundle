import FamRightReduction

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-! Admissible cutoffs and continuity of the collar weight. -/
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
variable {ε r t x D κ C a : ℝ}

def Valid (ε : ℝ) :=
  0 < ε ∧ ∀ r x : ℝ, 0 < r → 0 < x →
    Cutoff (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x)

theorem exists_valid : ∃ ε, Valid ε := by
  obtain ⟨ε,hε,h⟩ := χ_cutoff
  exact ⟨ε,hε,h ε hε le_rfl⟩

theorem weight_cont (he : 0 < ε) (hr : 0 < r) : Continuous (FamCollar.weight ε r) := by
  have h := χ_smooth he hr
  have hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dot f) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp hf).2
  exact (h.continuous.add (hd h).continuous).add (hd (hd h)).continuous.abs

end Twisted.TiltBound

/- The shift and its ambient differential are small uniformly in the
spin label. Both estimates follow from the actual adaptive budget. -/
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
section
open Schedule.Spin

def Slow {a p : ℝ} (G : Gluing a p) := ∀ j (q : Label), |l G j q.val| ≤ 1 ∧
    ∀ v, |fderiv ℝ (l G j) q.val v| ≤ 1/8 * ‖v‖

theorem slow_eventually {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q) :
    ∀ᶠ n in atTop, Slow ((Y.x n).tiltData (Adaptive.Active.bound Y n)) := by
  filter_upwards [Y.converges 2 (show (0:ℝ) < 1/8 by norm_num)] with n hn
  intro j q
  have h (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (Pass.angles Y n) q.val‖ < 1/8 := by
    rw [((Pass.angles_germ Y n q).iteratedFDeriv ℝ k).self_of_nhds]
    exact hn.1 k hk q
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [← norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at h1
  let i : I4 := if j then 1 else 0
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I4 => ℝ) i
  have he : l ((Y.x n).tiltData (Adaptive.Active.bound Y n)) j = P ∘ Pass.angles Y n := by
    cases j <;> rfl
  rw [he]
  constructor
  · exact ((Real.norm_eq_abs _).symm.le.trans
      (norm_le_pi_norm (Pass.angles Y n q.val) i)).trans (by linarith)
  intro v
  rw [fderiv_comp _ P.differentiableAt ((Pass.angles_smooth Y n 1).differentiable le_rfl _),
    P.fderiv,ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (fderiv ℝ (Pass.angles Y n) q.val v) i).trans
    (((fderiv ℝ (Pass.angles Y n) q.val).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)))

lemma label_le (q : Label) : ‖q.val‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have h := Finset.single_le_sum (f:=fun j => q.val j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [q.property] at h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma generator_le (v : X) : ‖generatorI v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · simpa [generatorI] using norm_le_pi_norm v 1
  · simpa [generatorI] using norm_le_pi_norm v 0
  · simpa [generatorI] using norm_le_pi_norm v 3
  · simpa [generatorI] using norm_le_pi_norm v 2

lemma rotD_bound (θ k : ℝ) (q : Label) (v : X) :
    ‖rotD θ k q.val v‖ ≤ 2 * ‖v‖ + 2 * |k| := by
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  have h₁ : ‖Real.cos θ • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs];exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h₂ : ‖(-Real.sin θ * k) • q.val‖ ≤ |k| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (by positivity) (label_le q)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hs)
  have h₃ : ‖Real.sin θ • generatorI v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (generator_le v)
  have h₄ : ‖(Real.cos θ * k) • generatorI q.val‖ ≤ |k| := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) ((generator_le _).trans (label_le q))).trans
      (mul_le_of_le_one_left (abs_nonneg _) hc)
  unfold rotD
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans
      (by linarith))
end

/- Implicit differentiation of the physical normal angle. Derivatives
of the inverse gluing map are eliminated before estimating. -/
section
variable {a p : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label}
    (hi : SmoothInverse A) (he : Ends A G) (hs : Slow G) (j : Bool)

include he in
lemma implicit_angle (q : Label) :
    angle G A j q.val =
      -l G j (rotateI (-angle G A j q.val) q.val) := by
  obtain ⟨r,rfl⟩ := (A (time₀ j)).surjective q
  rw [angle_eq,turn_at he j]
  change shift G j r = -l G j (spinI _ (spinI _ _)).val
  rw [← spinI_add,neg_add_cancel,spinI_zero]
  rfl

include he hs in
lemma angle_abs (q : Label) : |angle G A j q.val| ≤ 1 := by
  rw [implicit_angle he j q,abs_neg]
  exact (hs j (spinI _ q)).1

include he hs hi in
lemma angle_path {f : ℝ → X} {v : X} (hf : HasDerivAt f v 0)
    (hu : ∀ᶠ s in 𝓝 (0:ℝ), ∃ q : Label, f s = q.val) :
    |fderiv ℝ (angle G A j) (f 0) v| ≤ ‖v‖ := by
  let θ := angle G A j
  let k := fderiv ℝ θ (f 0) v
  have hθ : HasDerivAt (fun s => θ (f s)) k 0 :=
    ((angle_smooth G hi j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hf
  have hl : ContDiff ℝ 1 (l G j) := by
    cases j
    · exact G.leftSmooth 1
    · exact G.rightSmooth 1
  have hv := (hl.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 (rotD_path hf hθ.neg)
  have ht : k = -fderiv ℝ (l G j) (rotateI (-θ (f 0)) (f 0))
      (rotD (-θ (f 0)) (-k) (f 0) v) := by
    apply hθ.unique
    apply hv.neg.congr_of_eventuallyEq
    filter_upwards [hu] with s hh
    obtain ⟨q,hq⟩ := hh
    change θ (f s) = -l G j (rotateI (-θ (f s)) (f s))
    rw [hq]
    exact implicit_angle he j q
  obtain ⟨q,hq⟩ := hu.self_of_nhds
  let d := rotD (-θ (f 0)) (-k) (f 0) v
  have h₁ : |k| ≤ 1/8 * ‖d‖ := by
    conv_lhs => rw [ht,abs_neg]
    unfold d
    rw [hq]
    exact (hs j (spinI _ q)).2 _
  have h₂ : ‖d‖ ≤ 2*‖v‖ + 2*|k| := by
    unfold d
    rw [hq]
    simpa only [abs_neg] using rotD_bound (-θ q.val) (-k) q v
  change |k| ≤ ‖v‖
  linarith [norm_nonneg v]

lemma line {x v : X} : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

lemma label_path {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    HasDerivAt (fun t : ℝ => labelValue c (x + t • v)) (fderiv ℝ (labelValue c) x v) 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q : Label, labelValue c (x + t • v) = q.val := by
  have h := line (x:=x) (v:=v)
  have hn : Atlas.w (x + (0:ℝ) • v) ≠ 0 := by simpa
  constructor
  · simpa only [Function.comp_def,zero_smul,add_zero] using
      ((labelValue_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h
  filter_upwards [h.continuousAt.eventually (w_smooth.continuous.continuousAt.eventually_ne hn)]
    with t ht
  exact ⟨label c _ ht,rfl⟩
end

/- Weighted derivatives of the spin label. The nonsingular product is
the depth times the unit spinor and is smooth across the core. -/

abbrev ball := Metric.closedBall (0:X) 1

lemma depth_diff {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) :
    DifferentiableAt ℝ (chartDepth c) x :=
  (RoundAtlas.r_diff c hw).arctan.const_mul 2

lemma ray_formula {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    fderiv ℝ (ray c) x v = chartDepth c x • fderiv ℝ (labelValue c) x v +
      fderiv ℝ (chartDepth c) x v • labelValue c x ∧
    fderiv ℝ (chartDepth c) x v = σ₀ (labelValue c x) (fderiv ℝ (ray c) x v) := by
  have h : fderiv ℝ (ray c) x v = chartDepth c x • fderiv ℝ (labelValue c) x v +
      fderiv ℝ (chartDepth c) x v • labelValue c x := by
    rw [funext (ray_eq c),((depth_diff (c:=c) hw).hasFDerivAt.fun_smul
      ((labelValue_smooth c hw).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  obtain ⟨hp,hl⟩ := label_path (c:=c) hw v
  have ht : σ₀ (labelValue c x) (fderiv ℝ (labelValue c) x v) = 0 := by
    have hz := σ₀_tangent hp (hl.mono fun _ he => by
      obtain ⟨q,hq⟩ := he;rw [hq];exact σ₀_unit q)
    simpa only [zero_smul,add_zero] using hz
  have hu : σ₀ (labelValue c x) (labelValue c x) = 1 := σ₀_unit (label c x hw)
  refine ⟨h,?_⟩
  rw [h]
  linear_combination (norm := (simp [σ₀]; poly_close))
    -(chartDepth c x)*ht - (fderiv ℝ (chartDepth c) x v)*hu

lemma unit_frame_ray :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c : Chart, ∀ x ∈ ball, ∀ i : I4,
      ‖fderiv ℝ (ray c) x (Atlas.e i)‖ ≤ R ∧
      ∀ q ∈ ball, |σ₀ q (fderiv ℝ (ray c) x (Atlas.e i))| ≤ R := by
  let F := fun t : X × X => fun c : Chart => fun i : I4 =>
    (fderiv ℝ (ray c) t.1 (Atlas.e i),σ₀ t.2 (fderiv ℝ (ray c) t.1 (Atlas.e i)))
  have hh : Continuous F := by
    apply continuous_pi;intro c
    apply continuous_pi;intro i
    have h : Continuous (fun t : X × X => fderiv ℝ (ray c) t.1 (Atlas.e i)) :=
      (((ray_smooth c).fderiv_right (m:=∞) (by simp)).continuous.comp continuous_fst).clm_apply
        continuous_const
    exact h.prodMk (by unfold σ₀;fun_prop)
  have hb : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨R,hR⟩ := (hb.prod hb).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro c x hx i
  have he (q : X) (hq : q ∈ ball) :
      ‖fderiv ℝ (ray c) x (Atlas.e i)‖ ≤ max 1 R ∧
      |σ₀ q (fderiv ℝ (ray c) x (Atlas.e i))| ≤ max 1 R := by
    have ha := (norm_le_pi_norm (F (x,q) c) i).trans
      ((norm_le_pi_norm (F (x,q)) c).trans ((hR (x,q) ⟨hx,hq⟩).trans (le_max_right 1 R)))
    simpa only [F,Prod.norm_def,max_le_iff,Real.norm_eq_abs] using ha
  exact ⟨(he x hx).1,fun q hq => (he q hq).2⟩

lemma depth_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → ∀ i : I4,
      |partialD i (chartDepth c) x| ≤ R ∧
      chartDepth c x * ‖fderiv ℝ (labelValue c) x (Atlas.e i)‖ ≤ R := by
  obtain ⟨D,hD,h⟩ := unit_frame_ray
  refine ⟨D+D,by linarith,?_⟩
  intro c x hx hw i
  obtain ⟨ha,hb⟩ := h c x hx i
  obtain ⟨hr,hd⟩ := ray_formula (c:=c) hw (Atlas.e i)
  have hl : ‖labelValue c x‖ ≤ 1 := label_le (label c x hw)
  have he : |fderiv ℝ (chartDepth c) x (Atlas.e i)| ≤ D := by
    rw [hd]; exact hb _ (by rwa [Metric.mem_closedBall,dist_zero_right])
  refine ⟨he.trans (by linarith),?_⟩
  have hu : ‖fderiv ℝ (chartDepth c) x (Atlas.e i) • labelValue c x‖ ≤ D := by
    rw [norm_smul,Real.norm_eq_abs];exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans he
  have hi := (norm_sub_le (fderiv ℝ (ray c) x (Atlas.e i))
    (fderiv ℝ (chartDepth c) x (Atlas.e i) • labelValue c x)).trans (add_le_add ha hu)
  rw [hr,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (depth_reg c hw).1] at hi
  exact hi

/- Extract exactly one factor of chart depth from each smooth angular
covector. The remaining function is smooth in independent variables. -/
section
open RoundAtlas (B B_smooth denom denom_pos)
open FamCollar (χ)

def invDepth (c : Chart) (x : X) := (2 * atanFactor (fiberSquare c x))⁻¹

lemma atan_pos (c : Chart) (x : X) : 0 < 2 * atanFactor (fiberSquare c x) := by
  rcases (fiberSquare_nonneg c x).eq_or_lt with he|he
  · rw [← he,atanFactor_zero]; norm_num
  have h := Real.sqrt_pos.mpr he
  have ht := Real.arctan_pos.mpr h
  rw [arctan_factor,Real.sq_sqrt he.le] at ht
  exact mul_pos (by norm_num) (pos_of_mul_pos_right ht h.le)

lemma invDepth_smooth (c : Chart) : ContDiff ℝ ∞ (invDepth c) :=
  (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp (fiberSquare_smooth c))).inv
    fun x => (atan_pos c x).ne'

lemma B_scale (c : Chart) (x : X) :
    B c x = chartDepth c x • (invDepth c x • labelValue c x) := by
  rw [smul_comm,← ray_eq,ray,invDepth,inv_smul_smul₀ (atan_pos c x).ne']

abbrev Args := X × ℝ × ℝ × X × ℝ
def inputs {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ) (c : Chart)
    (x : X) : Args :=
  (x,p,angle G A c.2 (labelValue c x),labelValue c x,χ ε b (chartDepth c x))

def shiftBeta (a : ℝ) (v : Pole.Pair) (z : Args) :=
  Pole.rotate (2*z.2.2.1) (warp a z.2.1 z.2.2.2.1 v) 1

def Jscaled (c : Chart) (v : X) (z : Args) :=
  σ₂ (invDepth c z.1 • z.2.2.2.1) (fderiv ℝ (B c) z.1 v)
def Kscaled (c : Chart) (v : X) (z : Args) :=
  σ₃ (invDepth c z.1 • z.2.2.2.1) (fderiv ℝ (B c) z.1 v)

def remainder (a : ℝ) (c : Chart) (v : X) (z : Args) :=
  z.2.2.2.2 * (shiftBeta a Pole.axis z * Kscaled c v z +
    shiftBeta a Pole.perp z * Jscaled c v z)^2 / denom (fiberSquare c z.1)

lemma remainder_eq {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (v x : X) :
    cart G A ε b c v x = connLength a p c v x -
      chartDepth c x ^ 2 * remainder a c v (inputs G A ε b c x) := by
  have hj : jB c v x = chartDepth c x * Jscaled c v (inputs G A ε b c x) := by
    rw [jB,B_scale c x]
    simp [Jscaled,inputs,σ₂]
    poly_close
  have hk : kB c v x = chartDepth c x * Kscaled c v (inputs G A ε b c x) := by
    rw [kB,B_scale c x]
    simp [Kscaled,inputs,σ₃]
    poly_close
  simp only [cart,connLength,flatPart,hj,hk,turn,rotBeta,remainder,shiftBeta,inputs]
  poly_close

lemma shiftBeta_smooth {a : ℝ} (ha : 0 < a) (v : Pole.Pair) :
    ContDiff ℝ ∞ (shiftBeta a v) := by
  have hz := contDiff_infty.mpr (quotient_smooth ha)
  unfold shiftBeta; simp [Pole.rotate,warp,axisPair,m,y,Glide.z,dotProduct,Fin.sum_univ_succ]
  fun_prop

lemma JK_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (Jscaled c v) ∧ ContDiff ℝ ∞ (Kscaled c v) := by
  have h : ContDiff ℝ ∞ (fun z : Args => fderiv ℝ (B c) z.1 v) :=
    (((B_smooth c).fderiv_right (m:=∞) (by simp)).comp contDiff_fst).clm_apply contDiff_const
  have hk := invDepth_smooth c
  constructor
  · unfold Jscaled σ₂;fun_prop
  · unfold Kscaled σ₃;fun_prop

lemma remainder_smooth {a : ℝ} (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (remainder a c v) := by
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by
    have h := fiberSquare_smooth c
    unfold denom;fun_prop
  obtain ⟨hJ,hK⟩ := JK_smooth c v
  exact (contDiff_snd.snd.snd.snd.mul ((((shiftBeta_smooth ha _).mul hK).add
    ((shiftBeta_smooth ha _).mul hJ)).pow 2)).div (hd.comp contDiff_fst)
      fun x => (denom_pos (fiberSquare_nonneg c x.1)).ne'
end

/- Uniform compact input set and weighted first derivatives of all
physical variables, including the shrinking radial cutoff. -/
section
open FamCollar (χ)
open Twisted.Profile (dot)
open TiltBound (Valid)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

lemma basis_norm (i : I4) : ‖Atlas.e i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [Atlas.e]
  split <;> norm_num

lemma cutoff_diff_bound (he : Valid ε) (hb : 0 < b) (hw : Atlas.w x ≠ 0)
    (i : I4) :
    chartDepth c x * |partialD i (χ ε b ∘ chartDepth c) x| ≤
      |partialD i (chartDepth c) x| := by
  have hr := (depth_reg c hw).1
  have hv := he.2 b (chartDepth c x) hb hr
  have hu : |chartDepth c x * deriv (χ ε b) (chartDepth c x)| ≤ 1 :=
    (abs_of_nonneg hv.increasing).le.trans (hv.slow.trans (by norm_num))
  have hd := ((FamCollar.χ_smooth he.1 hb).differentiable (by simp) (chartDepth c x)).hasDerivAt
  have hz := hd.comp_hasFDerivAt x (depth_diff (c:=c) hw).hasFDerivAt
  have h : partialD i (χ ε b ∘ chartDepth c) x =
      partialD i (chartDepth c) x * deriv (χ ε b) (chartDepth c x) := by
    rw [partialD,hz.fderiv]
    exact mul_comm _ _
  rw [h,mul_comm (partialD _ _ _),abs_mul,← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) (by rwa [abs_mul,abs_of_pos hr] at hu)

lemma inputs_ball (he : Valid ε) (hb : 0 < b) (hs : Slow G) (ht : Ends A G)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ ball) (hw : Atlas.w x ≠ 0) :
    inputs G A ε b c x ∈ Metric.closedBall (0:Args) 1 := by
  have hv := he.2 b _ hb (depth_reg c hw).1
  have ha : |angle G A c.2 (labelValue c x)| ≤ 1 := angle_abs ht hs _ (label c x hw)
  have hl : ‖labelValue c x‖ ≤ 1 := label_le (label c x hw)
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  simp only [inputs,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_of_nonneg hp.1,abs_of_nonneg hv.nonneg]
  exact ⟨hx,hp.2,ha,hl,hv.upper⟩

theorem inputs_bound :
    ∃ R : ℝ, 1 ≤ R ∧
    ∀ {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label},
    SmoothInverse A → Ends A G → Slow G → Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x ≤ 1 →
      DifferentiableAt ℝ (inputs G A ε b c) x ∧ ∀ i,
      |partialD i (chartDepth c) x| ≤ R ∧
      chartDepth c x * ‖fderiv ℝ (inputs G A ε b c) x (Atlas.e i)‖ ≤ R := by
  obtain ⟨R,hR,h⟩ := depth_bound
  refine ⟨R,hR,?_⟩
  intro a p ε b G A hi ht hs he hb c x hx hw hr
  have hp := (labelValue_smooth c hw).differentiableAt (by simp)
  have ht' := ((angle_smooth G hi c.2).differentiable (by simp) _).comp x hp
  have hc := ((FamCollar.χ_smooth he.1 hb).differentiable (by simp) _).comp x
    (depth_diff (c:=c) hw)
  have hu := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk
    (ht'.hasFDerivAt.prodMk (hp.hasFDerivAt.prodMk hc.hasFDerivAt)))
  refine ⟨hu.differentiableAt,?_⟩
  intro i
  obtain ⟨hd,hl⟩ := h c x hx hw i
  have ha := (depth_reg c hw).1
  have hw' := angle_path hi ht hs c.2 (label_path (c:=c) hw (Atlas.e i)).1
    (label_path (c:=c) hw (Atlas.e i)).2
  have hθ : chartDepth c x * |partialD i (angle G A c.2 ∘ labelValue c) x| ≤ R := by
    rw [partialD,fderiv_comp _ ((angle_smooth G hi _).differentiable (by simp) _) hp,
      ContinuousLinearMap.comp_apply]
    simpa only [zero_smul,add_zero] using (mul_le_mul_of_nonneg_left hw' ha.le).trans hl
  have hb' := (cutoff_diff_bound (c:=c) he hb hw i).trans hd
  have hi' := (mul_le_of_le_one_right ha.le (basis_norm i)).trans (hr.trans hR)
  have hz : 0 ≤ R := zero_le_one.trans hR
  refine ⟨hd,?_⟩
  rw [show fderiv ℝ (inputs G A ε b c) x = _ from hu.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.zero_apply,Prod.norm_def,Real.norm_eq_abs,norm_zero,
    mul_max_of_nonneg _ _ ha.le,max_le_iff,mul_zero]
  exact ⟨hi',hz,hθ,hl,hb'⟩
end

/- The affine metric differs from its unflattened version by a depth
squared factor times a smooth function of compact inputs. -/
section
open TiltBound (Valid)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

def errorTerm (a : ℝ) (c : Chart) (i j : I4) (z : Args) :=
  (remainder a c (frameMix (Atlas.e i) (Atlas.e j) 1 1) z -
    remainder a c (Atlas.e i) z - remainder a c (Atlas.e j) z)/2

lemma error_smooth (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (errorTerm a c i j) :=
  (((remainder_smooth ha c _).sub (remainder_smooth ha c _)).sub (remainder_smooth ha c _)).div_const 2

lemma error_germ (hi : SmoothInverse A) (ht : Ends A G) (hg : Strict G) (ε b : ℝ)
    (hx : chartDepth c x < 1/2) (i j : I4) :
    (fun y => metric G A ε b c y i j) =ᶠ[𝓝 x] fun y =>
      conn a p c y i j - chartDepth c y ^ 2 * errorTerm a c i j (inputs G A ε b c y) := by
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  let g := metric G A ε b
  let u := Atlas.e i
  let v := Atlas.e j
  have hh (i j : I4) : eval g c y (Atlas.e i) (Atlas.e j) = g c y i j := by
    simp [eval,Atlas.e,mul_ite]
  have hl : g c y i j = (eval g c y (frameMix u v 1 1) (frameMix u v 1 1) -
      eval g c y u u - eval g c y v v)/2 := by
    unfold u v
    rw [eval_frameMix,hh,hh,hh,hh,show g c y j i = g c y i j from symmetric _ _ _ _ _ _ _ _]
    poly_close
  change g c y i j = _
  rw [hl]
  simp only [g,u,v,cart_eq hi ht hg ε b c (x:=y) hy,remainder_eq,conn,errorTerm]
  poly_close

lemma error_bound (ha : 0 < a) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ c : Chart, ∀ i j : I4, ∀ z ∈ Metric.closedBall (0:Args) 1,
      |errorTerm a c i j z| ≤ L ∧ ‖fderiv ℝ (errorTerm a c i j) z‖ ≤ L := by
  let F := fun z : Args => fun c : Chart => fun i j : I4 =>
    (errorTerm a c i j z,fderiv ℝ (errorTerm a c i j) z)
  have hh : Continuous F :=
    continuous_pi fun c => continuous_pi fun i => continuous_pi fun j =>
      (error_smooth ha c i j).continuous.prodMk
        ((error_smooth ha c i j).fderiv_right (m:=∞) (by simp)).continuous
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Args) 1).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro c i j z hz
  have he := (norm_le_pi_norm (F z c i) j).trans ((norm_le_pi_norm (F z c) i).trans
    ((norm_le_pi_norm (F z) c).trans ((hD z hz).trans (le_max_right 1 D))))
  simpa only [F,Prod.norm_def,max_le_iff,Real.norm_eq_abs] using he

lemma pd_square {f g : X → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (k : I4) :
    partialD k (fun y => f y ^ 2 * g y) x =
      2 * f x * partialD k f x * g x + f x ^ 2 * partialD k g x := by
  simp only [sq,partialD,((hf.hasFDerivAt.fun_mul hf.hasFDerivAt).fun_mul hg.hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  poly_close

lemma pd_estimate {f g : X → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : I4) (ht : 0 < f x) {R L : ℝ} (hd : |partialD i f x| ≤ R)
    (hu : |g x| ≤ L) (he : f x * |partialD i g x| ≤ L*R) :
    |partialD i (fun y => f y ^ 2 * g y) x| ≤ 3*L*R*f x := by
  rw [pd_square hf hg]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos ht,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_pow]
  have hl := (abs_nonneg _).trans hu
  have hr := (abs_nonneg _).trans hd
  have hb := mul_le_mul hd hu (abs_nonneg _) hr
  linear_combination 2*f x*hb + f x*he
end

/- First jet comparison for the actual background, uniform as the
flattening width shrinks. Only value and logarithmic first derivative
of the profile enter these estimates. -/
section
open TiltBound (Valid)
open Schedule.Spin

lemma scalar_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label},
    SmoothInverse A → Ends A G → Strict G → Slow G → Valid ε → 0 < b →
    p ∈ Set.Icc (0:ℝ) 1 →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < 1/2 →
    ∀ i j, |metric G A ε b c x i j - conn a p c x i j| ≤ M * chartDepth c x ∧
    ∀ k, |dg (metric G A ε b) c x i j k - dg (conn a p) c x i j k| ≤ M * chartDepth c x := by
  obtain ⟨R,hR,hr⟩ := inputs_bound
  obtain ⟨L,hL,hl⟩ := error_bound ha
  have hL' := zero_le_one.trans hL
  have hR' := zero_le_one.trans hR
  refine ⟨max L (3*L*R),by positivity,?_⟩
  intro p ε b G A hi ht hg hs he hb hp c x hx hw hd i j
  let F := inputs G A ε b c
  let E := errorTerm a c i j
  have hs' := error_smooth ha c i j
  have hh := error_germ hi ht hg ε b hd i j
  have hu := (depth_reg c hw).1
  have hv : chartDepth c x ≤ 1 := by linarith
  obtain ⟨hf,hf'⟩ := hr hi ht hs he hb c x hx hw hv
  obtain ⟨h₀,h₁⟩ := hl c i j (F x) (inputs_ball he hb hs ht hp hx hw)
  constructor
  · rw [hh.eq_of_nhds,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_pow,abs_of_pos hu]
    exact (mul_le_mul (show chartDepth c x^2 ≤ chartDepth c x by nlinarith)
      (h₀.trans (le_max_left _ _)) (abs_nonneg _) hu.le).trans (mul_comm _ _).le
  intro k
  have hc : DifferentiableAt ℝ (fun y => conn a p c y i j) x :=
    ((CoreRow.conn_joint ha c i j).comp
      (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have he' : DifferentiableAt ℝ E (F x) := hs'.differentiable (by simp) _
  have hf'' : DifferentiableAt ℝ F x := hf
  have heF := he'.comp x hf''
  obtain ⟨hk,hq⟩ := hf' k
  have h₂ : chartDepth c x * |partialD k (E ∘ F) x| ≤ L*R := by
    rw [partialD,fderiv_comp x he' hf'',ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
    calc
      _ ≤ chartDepth c x * (L*‖fderiv ℝ F x (Atlas.e k)‖) :=
        mul_le_mul_of_nonneg_left (((fderiv ℝ E (F x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) hu.le
      _ = L * (chartDepth c x * ‖fderiv ℝ F x (Atlas.e k)‖) := by poly_close
      _ ≤ L*R := mul_le_mul_of_nonneg_left hq hL'
  let err := fun y => chartDepth c y^2 * (E ∘ F) y
  have hdr := depth_diff (c:=c) hw
  have herr : DifferentiableAt ℝ err x := (hdr.pow 2).mul heF
  have heq : dg (metric G A ε b) c x i j k - dg (conn a p) c x i j k = -partialD k err x := by
    change fderiv ℝ (fun y => metric G A ε b c y i j) x (Atlas.e k) - _ = _
    rw [hh.fderiv_eq]
    change fderiv ℝ (fun y => conn a p c y i j - err y) x (Atlas.e k) - _ = _
    rw [(hc.hasFDerivAt.fun_sub herr.hasFDerivAt).fderiv,
      ContinuousLinearMap.sub_apply]
    unfold dg partialD
    poly_close
  rw [heq,abs_neg]
  exact (pd_estimate hdr heF k hu hk h₀ h₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)

theorem actual_jet {u : ℝ} (hu : 0 < u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
      ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < 1/2 →
      ‖jet (e.background n ε b) c x - jet (conn (u^2) (amplitude n)) c x‖ ≤ M*chartDepth c x := by
  obtain ⟨M,hM,h⟩ := scalar_bound (sq_pos_of_pos hu)
  refine ⟨M,hM,?_⟩
  intro ρ B Q Y e
  filter_upwards [slow_eventually Y] with n hn ε b he hb c x hx hw hd
  have ht := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hm := h (e.diffeo n).2 ht (plan_strict (Y.x n) (Adaptive.Active.bound Y n))
    hn he hb (CoreRow.amplitude_unit n) c x hx hw hd
  have hp := mul_nonneg hM (depth_reg c hw).1.le
  rw [Prod.norm_def,max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hm i j).1
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun j => (pi_norm_le_iff_of_nonneg hp).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  exact (hm i j).2 k
end

/- Affine projection and comparison of its distance with chart depth. -/

open CoreBack (lam norm2)
def foot (x : X) := pack (Atlas.z x) 0

lemma foot_zero (x : X) : Atlas.w (foot x) = 0 := by simp [foot,pack_w]
lemma foot_ball {x : X} (hx : x ∈ ball) : foot x ∈ ball := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · change ‖(0:ℝ)‖ ≤ 1;norm_num
  · change ‖(0:ℝ)‖ ≤ 1;norm_num

lemma depth_to_radius (c : Chart) (x : X) :
    chartDepth c x * invDepth c x = Real.sqrt (fiberSquare c x) := by
  have h := fiberSquare_nonneg c x
  have he : chartDepth c x = Real.sqrt (fiberSquare c x) *
      (2*atanFactor (fiberSquare c x)) := by
    rw [chartDepth,arctan_factor,Real.sq_sqrt h];ring
  rw [he,invDepth,mul_inv_cancel_right₀ (atan_pos c x).ne']

lemma foot_dist (c : Chart) (x : X) :
    ‖x - foot x‖ ≤ invDepth c x / lam c x * chartDepth c x := by
  have hp := CoreBack.lam_pos c x
  have he : invDepth c x / lam c x * chartDepth c x = Real.sqrt (norm2 x) := by
    rw [div_mul_eq_mul_div,mul_comm (invDepth _ _),depth_to_radius,CoreBack.square_eq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_div_cancel_left₀ _ hp.ne']
  have hb : 0 ≤ norm2 x := by unfold norm2;positivity
  rw [he,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  fin_cases i
  · simp [foot,pack,Atlas.z]
  · simp [foot,pack,Atlas.z]
  · change ‖x 2 - (0:ℝ)‖ ≤ _
    rw [sub_zero,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hb,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · change ‖x 3 - (0:ℝ)‖ ≤ _
    rw [sub_zero,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hb,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem projection_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ c : Chart, ∀ x ∈ ball, ‖x - foot x‖ ≤ M*chartDepth c x := by
  let f := fun x : X => fun c : Chart => invDepth c x / lam c x
  have hh : Continuous f := continuous_pi fun c => (invDepth_smooth c).continuous.div
    (CoreBack.lam_smooth c).continuous fun y => (CoreBack.lam_pos c y).ne'
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro c x hx
  have hc := (norm_le_pi_norm (f x) c).trans (hM x hx)
  rw [Real.norm_eq_abs] at hc
  exact (foot_dist c x).trans (mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans hc).trans (le_max_right _ _)) (by unfold chartDepth; positivity))
end Twisted.Metric10.PolarRows

namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
variable {ε r t x D κ C a : ℝ}

variable {R : ℝ} {P : Probe.Domain → Probe}
def depth (i : Bool) (t : ℝ) := if i then Real.pi - t else t

def Middle (κ C R : ℝ) (p : Probe) : Prop :=
  (∀ v, κ * mass 1 1 v ≤ p.B v v) ∧ Rows C 1 1 p.H ∧ |p.fixed| ≤ R

end Twisted.TiltBound

set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem gauss_four (hg : IsMetric g h) (hf : ContDiffAt ℝ 3 F p) (i j k l : X) :
    let L := transD F p
    curvLin g d (F p) (L i) (L j) (L k) (L l) +
      curvQuad g h d (F p) (L i) (L j) (L k) (L l) =
    (D₂ g d F p j k i l + D₂ g d F p i l j k -
     D₂ g d F p j l i k - D₂ g d F p i k j l)/2 +
        pair g h d F p i l j k - pair g h d F p i k j l := by
  simp only [curvLin,curvQuad,pull_second hg hf,pair_expand hg]
  simp only [mixedGamma,transH_swap hf,transT_swap12 hf,transT_swap23 hf,
    form_symm hg d (F p),firstD_swap hg d (F p)]
  poly_close

theorem Units.all_dual (hu : Units g d F) (hd : Dual g d F) (hg : Variation g) (w : X) :
    ∃ a b : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      coeff g d F (e 0) w (sheet z.1 z.2) = a ∧ coeff g d F (e 1) w (sheet z.1 z.2) = b := by
  have hh : Tendsto (fun z : ℝ × ℝ => sheet z.1 z.2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun z : ℝ × ℝ => sheet z.1 z.2) := by unfold sheet; fun_prop
    simpa [sheet] using h.tendsto 0
  have hp (j : I4) : ∃ a b : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      coeff g d F (e 0) (e j) (sheet z.1 z.2) = a ∧
      coeff g d F (e 1) (e j) (sheet z.1 z.2) = b := by
    by_cases hj : 2 ≤ j.val
    · exact hd j hj
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> first | decide | exact absurd (by decide) hj)
      with rfl | rfl
    · rw [coeff_swap hg F (e 1) (e 0)]
      exact ⟨1,0,(hh.eventually hu).mono fun _ h => ⟨h.1,h.2.1⟩⟩
    · exact ⟨0,1,(hh.eventually hu).mono fun _ h => h.2⟩
  choose a b he using hp
  refine ⟨∑ i, w i * a i,∑ i, w i * b i,?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  have haux (i : I4) :
      coeff g d F (e i) w (sheet z.1 z.2) =
        ∑ j, w j * coeff g d F (e i) (e j) (sheet z.1 z.2) := by
    conv_lhs => rw [← sum_basis w]
    simp only [coeff,transD,map_sum,map_smul,smul_eq_mul]
  rw [haux,haux]
  simp only [fun j => (hz j).1,fun j => (hz j).2,and_self]

end Twisted.Atlas.Leaf

/-! The cylinder commutator, both for the parameterization itself
    and for the derivative fields obtained from it. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Geo Geo.Koszul Pass Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def d (i : Idx) (F : Domain → E) (z : Domain) : E := fderiv ℝ F z (velocity i z)

theorem d_vel (j : Idx) (z v : Domain) :
    fderiv ℝ (velocity j) z v = velocity j v - velocity j 0 := by
  have h : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hh := ((velocity_smooth j).differentiable (by norm_num) (z+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [zero_smul,add_zero] at hh
  apply hh.unique
  have he (s : ℝ) : velocity j (z+s • v) = velocity j z + s • (velocity j v - velocity j 0) := by
    fin_cases j <;> apply Prod.ext
    all_goals simp [velocity]
    all_goals funext i; fin_cases i <;> simp [Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;> poly_close
  simp only [Function.comp_def,he]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (velocity j v - velocity j 0)).const_add (velocity j z))

theorem velocity_bracket (z : Domain) (i j : Idx) :
    d i (velocity j) z - d j (velocity i) z =
      ∑ m, structureCoeff i j m • velocity m z := by
  simp only [d,d_vel]
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;> apply Prod.ext
  all_goals simp [velocity,structureCoeff,Fin.sum_univ_four]
  all_goals funext k; fin_cases k <;>
    simp [Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;> poly_close

variable {F : Domain → E} {z : Domain}

theorem d_smooth (h : ContDiffAt ℝ ∞ F z) (i : Idx) : ContDiffAt ℝ ∞ (d i F) z :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_infty.mpr (velocity_all i)).contDiffAt

theorem bracket (h : ContDiffAt ℝ ∞ F z) (i j : Idx) :
    d i (d j F) z - d j (d i F) z =
      ∑ m, structureCoeff i j m • d m F z := by
  have hd := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hv (k : Idx) := (velocity_smooth k).differentiable (by norm_num) z
  have he (k l : Idx) : d k (d l F) z =
      fderiv ℝ F z (d k (velocity l) z) +
        fderiv ℝ (fderiv ℝ F) z (velocity k z) (velocity l z) := by
    unfold d
    rw [fderiv_clm_apply hd (hv l)]
    rfl
  rw [he,he,(contDiffAt_infty.mp h 2).isSymmSndFDerivAt (by norm_num) (velocity i z) (velocity j z),
    add_sub_add_right_eq_sub,← map_sub,velocity_bracket,map_sum]
  simp only [d,map_smul]

end Twisted.PacketChart

/-! The spin frame in a fixed affine chart. The discrete rule choosing
    one of four charts is never differentiated. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}

def Patch (A : ℝ → Label ≃ Label) (c : Chart) (t : ℝ) (q : Label) :=
  primary c.1 (A t q).val ≠ 0

variable (hf : SmoothForward A) (ht : regular t) (hx : Patch A c t q)

include hf ht hx in
theorem smooth : ContDiffAt ℝ ∞ (fixedMap A c) (t,q.val) := by
  have h : primary c.1 (forwardExt A (t,q.val)) ≠ 0 := by rw [forwardExt_eq]; exact hx
  exact (parameter_smooth c (x := (t,forwardExt A (t,q.val))) ht h).comp (t,q.val)
    (contDiffAt_fst.prodMk (forwardExt_smooth hf ht q))

include hf ht hx in
theorem near (i : Idx) :
    ∀ᶠ s in 𝓝 (0:ℝ), Patch A c (framePath t q i s).1 (pathLabel q i s) := by
  have hu := (framePath_hasDerivAt t q i).continuousAt
  have hp : ContinuousAt (primary c.1 ∘ forwardExt A) (framePath t q i 0) := by
    rw [framePath_zero]
    exact (primary_smooth _).continuous.continuousAt.comp (forwardExt_smooth hf ht q).continuousAt
  have hs : (primary c.1 ∘ forwardExt A ∘ framePath t q i) 0 ≠ 0 := by
    simp only [Function.comp_apply,framePath_zero,forwardExt_eq]
    exact hx
  filter_upwards [(hp.comp hu).eventually_ne hs] with s hs'
  change primary c.1 (forwardExt A (framePath t q i s)) ≠ 0 at hs'
  rw [show framePath t q i s = ((framePath t q i s).1,(pathLabel q i s).val) by
    rw [pathLabel_val t]] at hs'
  rw [forwardExt_eq] at hs'
  exact hs'

include hf ht hx in
theorem jet {F : Domain → ℝ} {u : R} (hF : DifferentiableAt ℝ F (t,q.val))
    (hu : ∀ r, ∀ hr : regular r, ∀ p : Label, Patch A c r p → F (r,p.val) = atR hr p u)
    (i : Idx) : atR ht q (dir i u) = d i F (t,q.val) := by
  have he : F ∘ framePath t q i =ᶠ[𝓝 0] pathEntry t q i u := by
    filter_upwards [path_regular ht q i,near hf ht hx i] with s hs hp
    rw [pathEntry,dif_pos hs,← hu _ hs _ hp,pathLabel_val t,Function.comp_apply]
  have hk : DifferentiableAt ℝ F (framePath t q i 0) := by rw [framePath_zero]; exact hF
  have hd := hk.hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt t q i)
  rw [framePath_zero] at hd
  exact ((pathEntry_jet ht q i u).2.congr_of_eventuallyEq he).unique hd

include hx ht in
theorem represents : SamePoint (chart (A t q)) (point (Real.tan (t/2)) (A t q))
    c (fixedMap A c (t,q.val)) := by
  rw [fixedMap_eq]
  exact parameter_rep ht hx

include hf ht hx in
theorem transition (i : Idx) :
    d i (fixedMap A c) (t,q.val) =
      fderiv ℝ (chartChange (chart (A t q)) c) (point (Real.tan (t/2)) (A t q))
        (Glide.push A t q (frameVelocity q i)) := by
  let j := chart (A t q)
  let y := point (Real.tan (t/2)) (A t q)
  have hh : Patch A j t q := by
    let b : Cylinder := { Hopf.cylinder with
      chart := fun r x => chart (A r x)
      point := fun r x => point (Real.tan (r/2)) (A r x) }
    have hb : AngularCharts b A := ⟨fun _ _ _ => .refl _ _⟩
    exact (hb.fixedMap_rep (q:=q) ht (overlap_refl _ _)).2
  have h₀ : fixedMap A j (t,q.val) = y := by
    have he := (samePoint_iff_change.mp (represents ht hh)).2
    rw [← he,chartChange_refl,id_eq]
  have he : fixedMap A c ∘ framePath t q i =ᶠ[𝓝 0]
      chartChange j c ∘ (fixedMap A j ∘ framePath t q i) := by
    filter_upwards [path_regular ht q i,near hf ht hx i,near hf ht hh i] with s hs h₁ h₂
    have h := (samePoint_iff_change.mp ((represents hs h₂).symm.trans (represents hs h₁))).2
    rw [pathLabel_val t] at h
    exact h.symm
  have H {l : Chart} (h : Patch A l t q) :
      HasDerivAt (fixedMap A l ∘ framePath t q i) (d i (fixedMap A l) (t,q.val)) 0 := by
    have hs : ContDiffAt ℝ ∞ (fixedMap A l) (framePath t q i 0) := by
      rw [framePath_zero]; exact smooth hf ht h
    have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (framePath_hasDerivAt t q i)
    rw [framePath_zero] at hd
    exact hd
  have hd : DifferentiableAt ℝ (chartChange j c) ((fixedMap A j ∘ framePath t q i) 0) := by
    rw [Function.comp_apply,framePath_zero,h₀]
    exact chartChange_differentiable (samePoint_iff_change.mp (represents ht hx)).1
  have hu := hd.hasFDerivAt.comp_hasDerivAt 0 (H hh)
  rw [Function.comp_apply,framePath_zero,h₀] at hu
  exact (H hx).unique (hu.congr_of_eventuallyEq he)

end Twisted.PacketChart

/-! Differentiation of the metric and its Christoffel symbols in a
    moving frame on a five-dimensional ambient parameter space. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Geo Geo.Koszul Pass Filter Topology
variable {g h : Atlas.Tensor} {z : Domain} {F U V W : Domain → X}

structure Scalar (i : Idx) (z : Domain) (f : Domain → ℝ) (r : ℝ) : Prop where
  diff : DifferentiableAt ℝ f z
  eq : d i f z = r

namespace Scalar
variable {i : Idx} {f k : Domain → ℝ} {a b : ℝ}

theorem add (hf : Scalar i z f a) (hg : Scalar i z k b) :
    Scalar i z (fun y => f y + k y) (a+b) := by
  refine ⟨hf.diff.fun_add hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold d
  rw [fderiv_fun_add hf.diff hg.diff]
  rfl

theorem sub (hf : Scalar i z f a) (hg : Scalar i z k b) :
    Scalar i z (fun y => f y - k y) (a-b) := by
  refine ⟨hf.diff.fun_sub hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold d
  rw [fderiv_fun_sub hf.diff hg.diff]
  rfl

theorem half (hf : Scalar i z f a) : Scalar i z (fun y => f y / 2) (a/2) := by
  simp only [div_eq_mul_inv]
  refine ⟨hf.diff.mul_const _,?_⟩
  rw [← hf.eq]
  unfold d
  rw [fderiv_fun_mul hf.diff (differentiableAt_const _)]
  simp [mul_comm]

end Scalar

variable (hg : IsMetric g h) (c : Chart) (i : Idx) (hF : ContDiffAt ℝ ∞ F z)
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) (hW : ContDiffAt ℝ ∞ W z)

include hg hF hU hV in
theorem Dmetric :
    Scalar i z (fun y => coordinateForm g c (F y) (U y) (V y))
      (firstD g c (F z) (U z) (V z) (d i F z) +
        coordinateForm g c (F z) (d i U z) (V z) +
        coordinateForm g c (F z) (U z) (d i V z)) := by
  have hd := ((((hg.coordinateForm_smooth c).differentiable (by simp)
    (F z)).hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hU.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hV.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  unfold d
  rw [he]
  simp [firstD]
  poly_close

include hg hF hU hV hW in
theorem Dfirst :
    Scalar i z (fun y => firstD g c (F y) (U y) (V y) (W y))
      (secondD g c (F z) (U z) (V z) (W z) (d i F z) +
       firstD g c (F z) (U z) (V z) (d i W z) +
       firstD g c (F z) (d i U z) (V z) (W z) +
       firstD g c (F z) (U z) (d i V z) (W z)) := by
  have hh := ((hg.coordinateForm_smooth c).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have hd := ((((hh (F z)).hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hW.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hU.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hV.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  unfold d firstD
  rw [he]
  simp [secondD]
  poly_close

def dChrist (g : Atlas.Tensor) (c : Chart) (x a b u r : X) :=
  (secondD g c x b u a r + secondD g c x a u b r - secondD g c x a b u r)/2

include hg hF hU hV hW in
theorem Dgamma :
    Scalar i z (fun y => mixedGamma g c (F y) (U y) (V y) (W y))
      (dChrist g c (F z) (U z) (V z) (W z) (d i F z) +
       mixedGamma g c (F z) (d i U z) (V z) (W z) +
       mixedGamma g c (F z) (U z) (d i V z) (W z) +
       mixedGamma g c (F z) (U z) (V z) (d i W z)) := by
  have h₁ := Dfirst hg c i hF hV hW hU
  have h₂ := Dfirst hg c i hF hU hW hV
  have h₃ := Dfirst hg c i hF hU hV hW
  convert ((h₁.add h₂).sub h₃).half using 1
  unfold mixedGamma dChrist
  poly_close

end Twisted.PacketChart

import FamBandPull

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-! Fifteen slope values determine the minimized coefficient. -/
namespace Twisted.Weighted.Graph
open ScaledBlocks Filter Topology

def axis (i : Fin 4) : schurSpace :=
  ⟨Pi.single (![0,1,2,4] i) 1,by
    change (Pi.single (![0,1,2,4] i) (1:ℝ) : Vec) 3 = 0
    fin_cases i <;> simp⟩

def coords (v : schurSpace) (i : Fin 4) : ℝ := v.val (![0,1,2,4] i)

theorem expansion (v : schurSpace) : ∑ i, coords v i • (axis i).val = v.val := by
  have h : v.val 3 = 0 := v.property
  funext j
  fin_cases j <;> simp [Fin.sum_univ_four,coords,axis,Pi.single_apply,h]

theorem lin_eval (g : Graph) (u : schurSpace) :
    mixedRow g.p.H u.val = (g.poly u - g.poly (-u))/4 := by simp [poly]; ring

theorem cross_eval (g : Graph) (u v : schurSpace) :
    g.p.B u.val v.val = (g.poly (u+v) - g.poly u - g.poly v + g.poly 0)/2 := by
  simp [poly,g.symm v.val u.val]
  poly_close

theorem diag_eval (g : Graph) (u : schurSpace) :
    g.p.B u.val u.val = (g.poly u + g.poly (-u))/2 - g.poly 0 := by simp [poly]; poly_close

theorem reconstruction (g : Graph) (u : schurSpace) :
    g.poly u = g.poly 0 +
        (∑ i, ∑ j, coords u i * coords u j * g.p.B (axis i).val (axis j).val) +
        2 * (∑ i, coords u i * mixedRow g.p.H (axis i).val) := by
  have h : g.poly 0 = g.p.fixed := by simp [poly]
  rw [h,poly,← expansion u]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]

  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.symm (axis i).val (axis j).val]

variable {I : Type*} {l : Filter I} {f : I → Graph} {g : Graph}

def Test (f : I → Graph) (l : Filter I) (g : Graph) (v : schurSpace) :=
  Tendsto (fun i => (f i).poly v) l (𝓝 (g.poly v))

structure Samples (f : I → Graph) (l : Filter I) (g : Graph) : Prop where
  origin : Test f l g 0
  positive : ∀ i, Test f l g (axis i)
  negative : ∀ i, Test f l g (-axis i)
  mixed : ∀ i j, i < j → Test f l g (axis i + axis j)

theorem Samples.cross (h : Samples f l g) (i j : Fin 4) :
    Tendsto (fun r => (f r).p.B (axis i).val (axis j).val) l
      (𝓝 (g.p.B (axis i).val (axis j).val)) := by
  by_cases he : i = j
  · subst j
    simp_rw [diag_eval]
    exact (((h.positive i).add (h.negative i)).div_const 2).sub h.origin
  have hm : Test f l g (axis i + axis j) := by
    rcases lt_or_gt_of_ne he with hi|hi
    · exact h.mixed _ _ hi
    · rw [add_comm]; exact h.mixed _ _ hi
  simp_rw [cross_eval]
  exact (((hm.sub (h.positive i)).sub (h.positive j)).add h.origin).div_const 2

theorem Samples.all (h : Samples f l g) (v : schurSpace) : Test f l g v := by
  unfold Test
  simp_rw [reconstruction _ v]
  refine Tendsto.add (Tendsto.add h.origin ?_) (tendsto_const_nhds.mul ?_)
  · apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    exact fun j _ => tendsto_const_nhds.mul (h.cross i j)
  · apply tendsto_finset_sum
    intro i _
    simp_rw [lin_eval]
    exact tendsto_const_nhds.mul (((h.positive i).sub (h.negative i)).div_const 4)

theorem fifteen (h : Samples f l g) :
    Tendsto (fun i => (f i).p.value) l (𝓝 g.p.value) := tendsto h.all

end Twisted.Weighted.Graph

/-! The nine inputs of ScaledBlocks.Profile, as functions of the physical
radius and the flattening cutoff. Uniformity in the latter is needed since
it can take every value from zero to one arbitrarily close to the pole. -/

namespace Twisted.FamCollar
open Filter Topology PolarCalculation
open Radial.Scaled hiding dot
open Twisted.Profile (dot)
open ScaledBlocks.Profile (base)
open RadialBlock (collar deficit)

def sine (x : ℝ) := Real.sin (x/2)
def Δ (x : ℝ) := dslope sine 0 x ^ 4 / (1 + Real.sin x ^ 2 / 2)

theorem Δ_analytic (x : ℝ) : AnalyticAt ℝ Δ x := by
  have hs : AnalyticAt ℝ sine x :=
    Real.analyticAt_sin.comp (analyticAt_id.div analyticAt_const (by norm_num))
  have ha : AnalyticAt ℝ (dslope sine 0) x := by
    by_cases hx : x = 0
    · subst x
      obtain ⟨p,hp⟩ := hs
      exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
    · have he : dslope sine 0 =ᶠ[𝓝 x] fun y => (sine y - sine 0) / (y-0) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with u hu
        rw [dslope_of_ne _ hu,slope_def_field]
      exact (((hs.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (by simpa using hx))).congr he.symm
  exact (ha.pow 4).div (analyticAt_const.add
    (((Real.analyticAt_sin).pow 2).div analyticAt_const (by norm_num))) (by dsimp; positivity)

@[simp] theorem Δ_zero : Δ 0 = 1/16 := by
  have he : deriv sine 0 = 1/2 := by
    unfold sine; rw [(((hasDerivAt_id' (0:ℝ)).div_const 2).sin.deriv)]; norm_num
  norm_num [Δ,dslope_same,he]

theorem deficit_factor (x : ℝ) : deficit x = x^4 * Δ x := by
  have he := sub_smul_dslope sine 0 x
  simp only [sub_zero,smul_eq_mul,show sine 0 = 0 by simp [sine]] at he
  rw [deficit,Δ,← mul_div_assoc,← mul_pow,he]
  rfl

def quotient (x : ℝ) := dslope radialMap 0 x

theorem radial_initial : HasDerivAt radialMap (1/2) 0 := by
  simpa [radial_zero,s] using radial_deriv 0 Set.left_mem_uIcc

@[simp] theorem quotient_zero : quotient 0 = 1/2 := by
  rw [quotient,dslope_same,radial_initial.deriv]

theorem quotient_cont : ContinuousAt quotient 0 :=
  continuousAt_dslope_same.mpr radial_initial.differentiableAt

theorem radial_factor (x : ℝ) : x * quotient x = radialMap x := by
  simpa [quotient,radial_zero] using sub_smul_dslope radialMap 0 x

def unitSq (x : ℝ) := quotient x ^ 2 * F (radialMap x) / P (radialMap x)
def slope (x : ℝ) :=
  p (radialMap x) / (quotient x * F (radialMap x) * P (radialMap x))
def radiusCurv (x : ℝ) := R₁ (radialMap x)

theorem unitSq_eq {x : ℝ} (hx : regular x) : f₁ x ^ 2 = x^2 * unitSq x := by
  rw [f₁_sq hx,unitSq,← mul_div_assoc,← mul_assoc,← mul_pow,radial_factor]
  rfl

theorem slope_eq {x : ℝ} (hx : regular x) : x * rate₁ x = slope x := by
  have hr := (radial_interior hx).1
  have hq : quotient x ≠ 0 := right_ne_zero_of_mul
    (show x * quotient x ≠ 0 from (radial_factor x).trans_ne hr.ne')
  have h₀ := hx.1
  rw [rate₁_eq hx,p₁,slope,← radial_factor x]
  field_simp

theorem radiusCurv_eq {x : ℝ} (hx : regular x) : rad₁ x = radiusCurv x :=
  rad₁_eq hx

@[simp] theorem unitSq_zero : unitSq 0 = 1 := by norm_num [unitSq,radial_zero,F,P,s]
@[simp] theorem slope_zero : slope 0 = 1 := by norm_num [slope,radial_zero,p,F,P,s]
@[simp] theorem radiusCurv_zero : radiusCurv 0 = 37/16 := by
  norm_num [radiusCurv,R₁,R,F,P,s,radial_zero]

theorem unitSq_cont : ContinuousAt unitSq 0 := by
  have hc := radial_initial.continuousAt
  have hq := quotient_cont
  unfold unitSq F P s
  fun_prop (disch := norm_num [radial_zero])

theorem slope_cont : ContinuousAt slope 0 := by
  have hc := radial_initial.continuousAt
  have hq := quotient_cont
  unfold slope p F P s
  fun_prop (disch := norm_num [radial_zero])

theorem radiusCurv_cont : ContinuousAt radiusCurv 0 := by
  have hc := radial_initial.continuousAt
  unfold radiusCurv R₁ R F P s
  fun_prop (disch := norm_num [radial_zero])

theorem dotΔ_analytic (x : ℝ) : AnalyticAt ℝ (Profile.dot Δ) x :=
  analyticAt_id.mul (Δ_analytic x).deriv

theorem ddotΔ_analytic (x : ℝ) : AnalyticAt ℝ (Profile.dot (Profile.dot Δ)) x :=
  analyticAt_id.mul (dotΔ_analytic x).deriv

def secondSq (x c : ℝ) := 1 - x^4 * Δ x * c

def inputs (x c : ℝ) : ScaledBlocks.Profile.P :=
  ![x^2,unitSq x,slope x,Δ x,Profile.dot Δ x,Profile.dot (Profile.dot Δ) x,
    (Real.sqrt (unitSq x) * Real.sqrt (secondSq x c))⁻¹,(secondSq x c)⁻¹,radiusCurv x]

@[simp] theorem secondSq_zero (c : ℝ) : secondSq 0 c = 1 := by simp [secondSq]

@[simp] theorem variables_zero (c : ℝ) : inputs 0 c = base := by simp [inputs,base,Profile.dot]

theorem variables_cont (c : ℝ) :
    ContinuousAt (fun y : ℝ × ℝ => inputs y.1 y.2) (0,c) := by
  have hu : ContinuousAt (fun y : ℝ × ℝ => unitSq y.1) (0,c) :=
    unitSq_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  have hv : ContinuousAt (fun y : ℝ × ℝ => secondSq y.1 y.2) (0,c) :=
    continuousAt_const.sub ((((continuousAt_fst.pow 4).mul
      ((Δ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst))).mul continuousAt_snd)
  have hU : unitSq 0 ≠ 0 := by simp
  have hV : secondSq 0 c ≠ 0 := by simp
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_fst.pow 2
  · exact hu
  · exact slope_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (Δ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (dotΔ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (ddotΔ_analytic 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst
  · exact (hu.sqrt.mul hv.sqrt).inv₀ (by simp)
  · exact hv.inv₀ hV
  · exact radiusCurv_cont.comp (f := Prod.fst) (x := ((0:ℝ),c)) continuousAt_fst

/-- A single neighborhood of the core works for every cutoff value. -/
theorem variables_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, 0 < x → x ≤ ρ → ∀ c, 0 ≤ c → c ≤ 1 →
      inputs x c ∈ Metric.ball base ε := by
  let S := {y : ℝ × ℝ | inputs y.1 y.2 ∈ Metric.ball base ε}
  have hi : ({0} : Set ℝ) ×ˢ Set.Icc 0 1 ⊆ interior S := by
    rintro ⟨x,c⟩ ⟨hx,_⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    apply (variables_cont c).preimage_mem_nhds
    simp only [variables_zero]
    exact Metric.ball_mem_nhds _ hε
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  obtain ⟨ρ,hρ,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (Set.mem_singleton 0)))
  refine ⟨ρ/2,by positivity,?_⟩
  intro x hx hxr c hc hc'
  have hmem : x ∈ U := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  exact (show (x,c) ∈ S from interior_subset (hsub (show (x,c) ∈ U ×ˢ V from ⟨hmem,hv ⟨hc,hc'⟩⟩)))

/-! The radial entries for the flattened square-root profile. -/
open Filter Topology
open Twisted.Profile (dot)
open RadialBlock (collar)

variable {x : ℝ} {χ : ℝ → ℝ}

def f (χ : ℝ → ℝ) (x : ℝ) := Real.sqrt (collar χ x)

def first (χ : ℝ → ℝ) (x : ℝ) :=
  (4*χ x + dot χ x)*Δ x + χ x*dot Δ x
def second (χ : ℝ → ℝ) (x : ℝ) :=
  (12*χ x + 7*dot χ x + dot (dot χ) x)*Δ x +
    (7*χ x + 2*dot χ x)*dot Δ x + χ x*dot (dot Δ) x

theorem collar_eq (χ : ℝ → ℝ) (x : ℝ) : collar χ x = secondSq x (χ x) := by
  rw [collar,deficit_factor,secondSq]

theorem f_pos (hu : 0 < collar χ x) : 0 < f χ x := Real.sqrt_pos.mpr hu

theorem collar_first (hχ : DifferentiableAt ℝ χ x) :
    HasDerivAt (collar χ) (-(x^3) * first χ x) x := by
  have he : collar χ = fun y => 1 - y^4 * Δ y * χ y := funext (collar_eq χ)
  rw [he]
  have hd := (Δ_analytic x).differentiableAt.hasDerivAt
  apply (((((hasDerivAt_id' x).fun_pow 4).mul hd).mul hχ.hasDerivAt).const_sub 1).congr_deriv
  unfold first dot
  norm_num
  poly_close

theorem collar_second (hx : 0 < x) (hχ : ∀ y, 0 < y → DifferentiableAt ℝ χ y)
    (hdχ : DifferentiableAt ℝ (dot χ) x) :
    HasDerivAt (deriv (collar χ)) (-(x^2) * second χ x) x := by
  have he : deriv (collar χ) =ᶠ[𝓝 x] fun y => -(y^3) * first χ y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (collar_first (hχ y hy)).deriv
  have h := (hχ x hx).hasDerivAt
  have hΔ := (Δ_analytic x).differentiableAt.hasDerivAt
  have hdΔ := (dotΔ_analytic x).differentiableAt.hasDerivAt
  have hf := ((((h.const_mul 4).add hdχ.hasDerivAt).mul hΔ).add (h.mul hdΔ))
  apply (((((hasDerivAt_id' x).fun_pow 3).neg.mul hf).congr_of_eventuallyEq he)).congr_deriv
  unfold second dot
  norm_num
  poly_close

end Twisted.FamCollar

/-! Reduction of the actual cyclic expressions in inward coordinates to
the normalized profile map in Section4. The off-diagonal entries here
are Cᵢ − C₃ in the orientation used in the collar estimate. -/
namespace Twisted.FamCollar
open PolarCalculation ScaledBlocks
open ScaledBlocks.Profile (params)
open Twisted.Profile (dot)
open RadialBlock (collar)

def cyclic (u v p q r s : ℝ) : Blocks :=
  let d := u/v
  let e := v/u
  let j := 1/(u*v)
  let L := e+j-d
  let M := j+d-e
  let N := d+e-j
  let C := -M*p-L*q
  ⟨2*d*L-M*N, 2*d*p-N*q-C, r,
   2*e*M-N*L, 2*e*q-N*p-C, s,
   2*j*N-L*M-p*q⟩

def rational (u v J p q r s : ℝ) : Blocks :=
  let a := 1-v
  ⟨(4*u-2*u*a-3*u^2+a^2)*J^2,
    ((3*u+a)*p+2*(1-u)*q)*J, r,
    (u^2+4*a-2*a*u-3*a^2)*J^2,
    (2*a*p+(3*v+1-u)*q)*J, s,
    ((u+a)^2-4*a)*J^2-p*q⟩

theorem rational_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p q r s : ℝ) :
    cyclic u v p q r s = rational (u^2) (v^2) (u*v)⁻¹ p q r s := by
  unfold cyclic rational
  dsimp only
  congr 1 <;> field_simp <;> poly_close

/-! The scaled estimate on the entire punctured reference collar, uniformly
in the width and with the cutoff extended smoothly to the singular core.
The connection and horizontal perturbation estimate is stated separately. -/
open Filter Topology PolarCalculation ScaledBlocks
open Twisted.Profile (dot)
open RadialBlock (collar)

def χ (ε r : ℝ) := Profile.extend Profile.psi ε r
def weight (ε r x : ℝ) :=
  W (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x)

variable {x ε r : ℝ}

theorem χ_smooth (hε : 0 < ε) (hr : 0 < r) : ContDiff ℝ ∞ (χ ε r) :=
  Profile.psi_admissible.extend_smooth hε hr

theorem χ_pos (ε r : ℝ) (hx : 0 < x) : 0 < χ ε r x := by
  rw [χ,Profile.extend_pos _ _ _ hx]
  exact Real.exp_pos _

theorem dot_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    dot f =ᶠ[𝓝 x] dot g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y he
  change f =ᶠ[𝓝 y] g at he
  rw [dot,dot,he.deriv_eq]

theorem χ_cutoff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r x, 0 < r → 0 < x →
      Cutoff (χ ε r x) (dot (χ ε r) x) (dot (dot (χ ε r)) x) := by
  obtain ⟨ε₀,h₀,h⟩ := Profile.cutoff
  refine ⟨ε₀,h₀,?_⟩
  intro ε hε hε' r x hr hx
  have he : χ ε r =ᶠ[𝓝 x] Background.flatten Profile.psi ε r := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using Profile.extend_pos _ _ _ hy
  rw [he.eq_of_nhds,(dot_congr he).eq_of_nhds,(dot_congr (dot_congr he)).eq_of_nhds]
  exact h ε hε hε' r x hr hx

theorem χ_one (hε : 0 < ε) (hr : 0 < r) (hx : r ≤ x) : χ ε r x = 1 :=
  (Profile.extend_pos _ _ _ (hr.trans_le hx)).trans
    (Profile.psi_admissible.flatten_one hε.le hr hx)

theorem f_matches (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r ≤ x) :
    f (χ ε r) x = f₂ x := by
  rw [f,collar,χ_one hε hr hrx,mul_one,RadialBlock.deficit,← f₂_orbit hx,
    Real.sqrt_sq (f₂_pos hx).le]

end Twisted.FamCollar

/-! Strict positivity of the cyclic formula outside the active cutoff. -/

namespace Twisted.FamCollar
open Filter Topology PolarCalculation
open ScaledBlocks hiding a b

def interiorBlocks (x : ℝ) : Blocks :=
  cyclic (f₁ x) (f₂ x) (rate₁ x) (rate₂ x) (rad₁ x) (rad₂ x)

variable {x ε r : ℝ}

theorem f_matches_near (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < x) :
    f (χ ε r) =ᶠ[𝓝 x] f₂ := by
  filter_upwards [Ioi_mem_nhds hrx,Iio_mem_nhds hx.2] with y hy hy'
  exact f_matches hε hr ⟨hr.trans hy,hy'⟩ hy.le

end Twisted.FamCollar

/-! A single pair of radial profiles with both ends flattened, in the
same orientation on the full regular interval. All rate and radial
curvature arguments of the cyclic formula use ordinary derivatives. -/

namespace Twisted.FamCollar
open Filter Topology PolarCalculation ScaledBlocks
open RadialBlock (collar deficit)
variable {x ε r : ℝ}

def left (ε r x : ℝ) := f (χ ε r) (reflected x)
def right (ε r : ℝ) := f (χ ε r)

theorem positive_square (ε r : ℝ) (hx : regular x) : 0 < collar (χ ε r) x := by
  have h : χ ε r x ≤ 1 := by
    rw [χ,Profile.extend_pos _ _ _ hx.1,Background.flatten,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Profile.psi_admissible.nonneg _)
  have ha := sq_pos_of_pos (f₂_pos hx)
  rw [f₂_orbit hx] at ha
  exact lt_of_lt_of_le ha (sub_le_sub_left
    (mul_le_of_le_one_right (RadialBlock.deficit_bound hx.1.le).1 h) 1)

theorem smooth_square (hε : 0 < ε) (hr : 0 < r) : ContDiff ℝ ∞ (collar (χ ε r)) := by
  have hd : ContDiff ℝ ∞ deficit := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rw [show deficit = fun y => y^4 * Δ y from funext deficit_factor]
    exact (contDiffAt_id.pow 4).mul (Δ_analytic x).contDiffAt
  exact contDiff_const.sub (hd.mul (χ_smooth hε hr))

theorem lengths (hε : 0 < ε) (hr : 0 < r) (hx : regular x) :
    0 < left ε r x ∧ 0 < right ε r x ∧
    ContDiffAt ℝ ∞ (left ε r) x ∧ ContDiffAt ℝ ∞ (right ε r) x := by
  have hs (y : ℝ) (hy : regular y) : ContDiffAt ℝ ∞ (right ε r) y :=
    (smooth_square hε hr).contDiffAt.sqrt (positive_square _ _ hy).ne'
  exact ⟨f_pos (positive_square _ _ (reflected_regular hx)),f_pos (positive_square _ _ hx),
    (hs _ (reflected_regular hx)).comp x (contDiffAt_const.sub contDiffAt_id),hs _ hx⟩

theorem left_matches (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < reflected x) :
    left ε r =ᶠ[𝓝 x] f₁ := by
  have hc : ContinuousAt reflected x := continuousAt_const.sub continuousAt_id
  filter_upwards [hc.eventually (f_matches_near hε hr (reflected_regular hx) hrx)] with y hy
  change left ε r y = f₂ (reflected y) at hy
  simpa only [f₂,reflect_twice] using hy

def flip (ξ : Vec) : Vec := ![-ξ 4,ξ 2,ξ 1,ξ 3,-ξ 0]

@[simp] theorem flip_flip (ξ : Vec) : flip (flip ξ) = ξ := by
  funext i
  fin_cases i <;> simp [flip]

end Twisted.FamCollar

/-! The diagonal metric with variable orbit lengths on the cylinder.
We use the project's ring of smooth cylinder functions and genuine
directional derivatives T,K,I,J. -/
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation Filter Topology

structure Radius where
  val : ℝ → ℝ
  smooth : SmoothTime val
  pos : ∀ {t}, regular t → 0 < val t

variable (u v : Radius) {t : ℝ} (ht : regular t) (q : Label)

def coeff (u : Radius) : R :=
  liftR (Kernel9.RegularField.radial (u := fun x => u.val x ^ 2)
    (fun x hx => (u.smooth x hx).pow 2))

@[simp] theorem coeff_at : atR ht q (coeff u) = u.val t ^ 2 := rfl

@[simp] theorem coeff_D : atR ht q (D (coeff u)) = 2*u.val t*deriv u.val t := by
  rw [coeff,D_lift]
  have hd := ((u.smooth t ht).differentiableAt (by simp)).hasDerivAt
  simpa using (hd.fun_pow 2).deriv

@[simp] theorem coeff_DD : atR ht q (D (D (coeff u))) =
    2*u.val t*deriv (deriv u.val) t + 2*(deriv u.val t)^2 := by
  obtain ⟨g,hg,eg⟩ := exists_liftR (D (coeff u))
  rw [eg,D_lift]
  have he : (fun x => g x q) =ᶠ[𝓝 t] (fun x => 2*u.val x*deriv u.val x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (congrArg (atR hx q) eg.symm).trans (coeff_D u hx q)
  have hd := ((u.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((u.smooth.derivative t ht).differentiableAt (by simp)).hasDerivAt
  refine he.deriv_eq.trans ?_
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  poly_close

@[simp] theorem coeff_L : L (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,L_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

@[simp] theorem coeff_M : M (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,M_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

@[simp] theorem coeff_U : U (coeff u) = 0 := by
  apply extR
  intro x hx p
  rw [coeff,U_lift]
  change deriv (fun _ : ℝ => (u.val x)^2) 0 = 0
  simp

def metric : Form :=
  ![![1,0,0,0],![0,1,0,0],![0,0,coeff u,0],![0,0,0,coeff v]]

variable {ε r : ℝ}
def leftRadius (hε : 0 < ε) (hr : 0 < r) : Radius :=
  ⟨left ε r, fun _ h => (lengths hε hr h).2.2.1,fun h => (lengths hε hr h).1⟩
def rightRadius (hε : 0 < ε) (hr : 0 < r) : Radius :=
  ⟨right ε r, fun _ h => (lengths hε hr h).2.2.2,fun h => (lengths hε hr h).2.1⟩
def diagonal (hε : 0 < ε) (hr : 0 < r) : Form :=
  metric (leftRadius hε hr) (rightRadius hε hr)

end Twisted.FamCollar

/-! Exact sectional-curvature minimum of the flattened reference on
the open cylinder. The curvature used here is Geo.riemann, evaluated
with directional derivatives of the raised connection coefficients. -/
namespace Twisted.FamCollar
open Geo Geo.Koszul
variable {t ε r : ℝ} (ht : regular t) (q : Label)

def sec (g : Form) (x y : Idx → ℝ) :=
  wedgeSquare x y (riemann ht q g) / area ht q g x y

end Twisted.FamCollar

/-! Match the compact-band estimate to the same physical coordinate and
the ordinary derivatives used by the cylinder Levi-Civita calculation. -/
namespace Twisted.FamCollar
open Filter Topology PolarCalculation ScaledBlocks
variable {t ε r ρ : ℝ}

theorem first_profile_eq (ht : regular t) : RoundBlocks.profile t = f₁ t := by
  rw [RoundBlocks.profile,show (1:ℝ)/2 * Real.sin t^2 = Real.sin t^2/2 by ring,
    ← f₁_orbit ht,Real.sqrt_sq (f₁_pos ht).le]

theorem band_form (ht : regular t) (ξ : Vec) :
    (interiorBlocks t).value ξ = RoundBlocks.referenceForm t (ξ 1) (ξ 0) (ξ 2) (ξ 4) (ξ 3) := by
  have ha : RoundBlocks.profile =ᶠ[𝓝 t] f₁ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using first_profile_eq hx
  have hb : RoundBlocks.reflected =ᶠ[𝓝 t] f₂ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using first_profile_eq (reflected_regular hx)
  simp only [RoundBlocks.referenceForm,ha.eq_of_nhds,hb.eq_of_nhds,ha.deriv_eq,hb.deriv_eq,
    ha.deriv.deriv_eq,hb.deriv.deriv_eq,interiorBlocks,Blocks.value,cyclic,RoundBlocks.form,
    RoundBlocks.cyclicA,RoundBlocks.cyclicC,form,rate₁,rate₂,rad₁,rad₂]
  poly_close

theorem compact_band (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, ρ ≤ t → ρ ≤ reflected t → ∀ ξ : Vec,
      κ * mass 1 1 ξ ≤ (interiorBlocks t).value ξ := by
  have hs : Set.Icc ρ (Real.pi-ρ) ⊆ Set.Ioo 0 Real.pi := by
    intro x hx
    exact ⟨hρ.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hρ)⟩
  obtain ⟨κ,hκ,hb⟩ := RoundBlocks.interior_band isCompact_Icc hs
  refine ⟨κ,hκ,?_⟩
  intro t ht ht' ξ
  have hx : t ∈ Set.Icc ρ (Real.pi-ρ) := ⟨ht,by unfold reflected at ht'; linarith⟩
  rw [band_form (hs hx)]
  convert hb t hx (ξ 1) (ξ 0) (ξ 2) (ξ 4) (ξ 3) using 1
  unfold mass
  poly_close

end Twisted.FamCollar

/-! Locality in radial time, including the derivative of the raised
symbols on the cylinder. No sign or invertibility is needed here. -/
namespace Twisted.FamCollar
open Geo Geo.Koszul Filter Topology

def Agree (t : ℝ) (g k : Form) : Prop :=
  ∀ᶠ x in 𝓝 t, ∀ hx : regular x, ∀ p : Label, atMat hx p g = atMat hx p k

variable {t : ℝ} {g k : Form} (h : Agree t g k) (ht : regular t) (q : Label)

theorem path_radial (t : ℝ) (q : Label) (i : Idx) :
    Tendsto (fun s => (framePath t q i s).1) (𝓝 0) (𝓝 t) := by
  simpa only [framePath_zero] using (framePath_hasDerivAt t q i).continuousAt.fst.tendsto

include h ht

theorem Agree.entry (i j : Idx) : atR ht q (g i j) = atR ht q (k i j) :=
  congrArg (fun A => A i j) (h.self_of_nhds ht q)

theorem Agree.direction (i j l : Idx) :
    atR ht q (dir i (g j l)) = atR ht q (dir i (k j l)) := by
  have he : pathEntry t q i (g j l) =ᶠ[𝓝 0] pathEntry t q i (k j l) := by
    filter_upwards [path_regular ht q i,(path_radial t q i).eventually h] with s hs hA
    rw [pathEntry,pathEntry,dif_pos hs,dif_pos hs]
    exact congrArg (fun A => A j l) (hA hs (pathLabel q i s))
  exact (pathEntry_jet ht q i _).2.unique
    ((pathEntry_jet ht q i _).2.congr_of_eventuallyEq he)

theorem Agree.symbols (i j l : Idx) :
    atR ht q (gamma g i j l) = atR ht q (gamma k i j l) := by
  simp only [gamma,map_add,map_sub,bracket_eval,h.direction ht q,h.entry ht q]

theorem Agree.raised_eq (i j : Idx) :
    raised ht q g i j = raised ht q k i j := by
  simp only [raised,first_at,h.symbols ht q,h.self_of_nhds ht q]

theorem Agree.path_eq (i j l : Idx) :
    raisedPath t q g i j l =ᶠ[𝓝 0] raisedPath t q k i j l := by
  have he : ∀ᶠ x in 𝓝 t, Agree x g k := eventually_eventually_nhds.mpr h
  filter_upwards [path_regular ht q i,(path_radial t q i).eventually he] with s hs hA
  rw [raisedPath,raisedPath,dif_pos hs,dif_pos hs]
  exact hA.raised_eq hs _ _ _

theorem Agree.twice (i j l : Idx) :
    nablaTwice ht q g i j l = nablaTwice ht q k i j l := by
  simp only [nablaTwice,(h.path_eq ht q i j l).deriv_eq,h.raised_eq ht q]

theorem Agree.riemann_eq : riemann ht q g = riemann ht q k := by
  funext i j l m
  simp only [riemann,h.twice ht q,h.raised_eq ht q,Koszul.lower,h.self_of_nhds ht q]

end Twisted.FamCollar

/-! Away from the two flattened regions the entire perturbed
sectional-value set is unchanged. Consequently the minimizing
second coefficient coincides exactly on each closed interior band. -/
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation First9 Filter Topology
variable {t ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)

def line (δ s : ℝ) : Form :=
  fun i j => diagonal hε hr i j + scalar s * variation (physical δ) normalBlock i j

theorem diagonal_eq (ht : regular t) (hx : r < t) (hy : r < reflected t) (q : Label) :
    atMat ht q (diagonal hε hr) = atMat ht q back := by
  have hl := (left_matches hε hr ht hy).eq_of_nhds
  have hv : right ε r t = f₂ t := f_matches hε hr ht hx.le
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atMat,diagonal,metric,back,leftRadius,rightRadius,hl,hv]

theorem line_agree (hx : r < t) (hy : r < reflected t) (δ s : ℝ) :
    Agree t (line hε hr δ s) (roundLine δ s) := by
  have hc : ContinuousAt reflected t := continuousAt_const.sub continuousAt_id
  filter_upwards [Ioi_mem_nhds hx,hc.eventually (Ioi_mem_nhds hy)] with x h₁ h₂
  intro h p
  ext i j
  have he : atR h p (diagonal hε hr i j) = atR h p (back i j) :=
    congrArg (fun A => A i j) (diagonal_eq hε hr h h₁ h₂ p)
  simp only [roundLine_eq,atMat,Matrix.of_apply,line,family,map_add,he]

end Twisted.FamCollar

/-! The horizontal length in an arbitrary affine chart, computed from the
complex determinant of the unit spinor and its differential. -/

namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped Topology ComplexConjugate
section
local notation "E" => Atlas.X

private theorem primary_rel (c : Chart) {p : E} (hw : w p ≠ 0) :
    primary (!c.1) (labelValue c p) = z p * primary c.1 (labelValue c p) := by
  have ha : z (affine c p) = z p := by
    rcases c with ⟨b,_|_⟩ <;> simp [affine, changeFiber, pack_z]
  obtain ⟨h1,h2⟩ := scaled_primary c hw
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne')
  rw [h2,mul_left_comm (Hopf.radius c p : ℂ),h1,ha]

private theorem primary_deriv (b : Bool) {s : ℝ → E} {v : E} (h : HasDerivAt s v 0) :
    HasDerivAt (fun t => primary b (s t)) (primary b v) 0 := by
  have hv := hasDerivAt_pi.mp h
  cases b
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((hv 0).prodMk (hv 1))
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((hv 2).prodMk (hv 3).neg)

private theorem primary_diff (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let V := (fderiv ℝ (ambientCoords c) p u).2
    primary (!c.1) V = z u * primary c.1 (labelValue c p) + z p * primary c.1 V := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs : HasDerivAt (fun s => labelValue c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have hz : HasDerivAt (fun t => z (γ t)) (z u) 0 := primary_deriv false hg
  have h := (primary_deriv (!c.1) hs).unique
    ((hz.fun_mul (primary_deriv c.1 hs)).congr_of_eventuallyEq (by
      filter_upwards [hg.continuousAt.eventually
        (w_smooth.continuous.continuousAt.eventually_ne hn)] with t ht
      exact primary_rel c ht))
  rw [h0] at h
  exact h

private theorem primary_aux (b : Bool) (q v : E) :
    Complex.normSq (primary b q * primary (!b) v - primary (!b) q * primary b v) =
      σ₃ q v ^ 2 + σ₂ q v ^ 2 := by
  cases b <;> simp [primary,z,Complex.normSq_apply,σ₃,σ₂] <;> poly_close

theorem base_length (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let q := labelValue c p
    let V := (fderiv ℝ (ambientCoords c) p u).2
    σ₃ q V ^ 2 + σ₂ q V ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4 := by
  let q := labelValue c p
  let V := (fderiv ℝ (ambientCoords c) p u).2
  have he : primary c.1 q * primary (!c.1) V - primary (!c.1) q * primary c.1 V =
      z u * (primary c.1 q) ^ 2 := by
    unfold q V
    rw [primary_diff c hw,primary_rel c hw]
    poly_close
  have hsum (b : Bool) : Complex.normSq (primary b q) + Complex.normSq (primary (!b) q) =
      σ₀ q q := by
    cases b <;> simp [primary,z,Complex.normSq_apply,σ₀] <;> poly_close
  have hnorm : Complex.normSq (primary c.1 q) * End8.Core.D c p ^ 2 = 1 := by
    rw [D_sq,mul_add,mul_one,mul_comm _ (Complex.normSq (z p)),← Complex.normSq_mul,
      ← primary_rel c hw, hsum]
    exact σ₀_unit (label c p hw)
  change σ₃ q V ^ 2 + σ₂ q V ^ 2 = _
  rw [← primary_aux c.1,he,Complex.normSq_mul,map_pow,eq_div_iff (pow_ne_zero _ (D_pos c p).ne')]
  calc
    _ = Complex.normSq (z u) * (Complex.normSq (primary c.1 q) * End8.Core.D c p ^ 2)^2 := by poly_close
    _ = _ := by rw [hnorm,Complex.normSq_apply,z]; dsimp; poly_close
end

/-! Smooth unnormalized spinor in each of the four charts. -/

section
local notation "E" => Atlas.X

def B (c : Chart) (p : E) : E :=
  (fiber c p).re • sectionValue c p + (fiber c p).im • End8.generatorI (sectionValue c p)

theorem B_smooth (c : Chart) : ContDiff ℝ ∞ (B c) := by
  have hg : ContDiff ℝ ∞ End8.generatorI := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [End8.generatorI] <;> fun_prop
  exact ((Complex.reCLM.contDiff.comp (fiber_smooth c)).smul (section_smooth c)).add
    ((Complex.imCLM.contDiff.comp (fiber_smooth c)).smul (hg.comp (section_smooth c)))

theorem B_zero (c : Chart) {p : E} (hw : w p = 0) : B c p = 0 := by simp [B, fiber, hw]

def r (c : Chart) (p : E) := Real.sqrt (fiberSquare c p)

theorem B_eq (c : Chart) (p : E) : B c p = r c p • labelValue c p := by
  by_cases hw : w p = 0
  · simp [B_zero c hw,r,fiberSquare,hw]
  rw [B,← fiber_eq c hw,label_split]
  simp [r,smul_add,mul_smul,Complex.mul_re,Complex.mul_im]

theorem r_sq (c : Chart) (p : E) : r c p ^ 2 = fiberSquare c p :=
  Real.sq_sqrt (fiberSquare_nonneg c p)

theorem B_norm (c : Chart) (p : E) : σ₀ (B c p) (B c p) = fiberSquare c p := by
  by_cases hw : w p = 0
  · simp [B_zero c hw,σ₀,fiberSquare,hw]
  rw [B_eq]
  calc
    _ = r c p ^ 2 * σ₀ (labelValue c p) (labelValue c p) := by simp [σ₀]; poly_close
    _ = _ := by rw [r_sq,show σ₀ (labelValue c p) (labelValue c p) = 1 from
      σ₀_unit (label c p hw),mul_one]

private theorem section_same (c : Chart) (p : E) (a : ℂ) :
    sectionValue c (pack (z p) a) = sectionValue c p := by
  unfold sectionValue sectionLabel
  change labelValue _ (End8.Core.base (pack (z p) a)) = labelValue _ (End8.Core.base p)
  simp [End8.Core.base,pack_z]

private theorem D_same (c : Chart) (p : E) (a : ℂ) :
    End8.Core.D c (pack (z p) a) = End8.Core.D c p := by simp [End8.Core.D,End8.Core.base,pack_z]

private theorem B_scale (c : Chart) (p : E) (a : ℂ) (t : ℝ) (h : w p = t*a) :
    B c p = t • B c (pack (z p) a) := by
  have hf : fiber c p = t * fiber c (pack (z p) a) := by
    simp only [fiber,h,D_same,pack_w,map_mul,Complex.conj_ofReal]
    split <;> poly_close
  rw [B,hf,B,section_same]
  simp [smul_add,mul_smul,Complex.mul_re,Complex.mul_im]

theorem B_deriv_zero (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    fderiv ℝ (B c) p u = B c (pack (z p) (w u)) := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hB := ((B_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  let f : ℝ → E := fun t => pack (z (γ t)) (w u)
  have hdf : DifferentiableAt ℝ f 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [f,γ,pack,z]
  have hC := ((B_smooth c).differentiable (by simp) (f 0)).comp 0 hdf
  have hh := hB.unique (((hasDerivAt_id' (0:ℝ)).fun_smul hC.hasDerivAt).congr_of_eventuallyEq (by
    apply Eventually.of_forall
    intro t
    apply B_scale c (γ t) (w u) t
    have h2 : p 2 = 0 := congrArg Complex.re hw
    have h3 : p 3 = 0 := congrArg Complex.im hw
    apply Complex.ext <;> simp [γ,w,h2,h3]))
  simpa [f,h0] using hh

theorem r_diff (c : Chart) {p : E} (hw : w p ≠ 0) : DifferentiableAt ℝ (r c) p := by
  have hh : 0 < fiberSquare c p := by
    have h := Complex.normSq_pos.mpr hw
    have h' := Complex.normSq_nonneg (z p)
    unfold fiberSquare
    split <;> positivity
  exact ((fiberSquare_smooth c).differentiable (by simp) p).sqrt hh.ne'

theorem radial_derivatives (c : Chart) {p : E} (hw : w p ≠ 0) (u : E) :
    let V := fderiv ℝ (ambientCoords c) p u
    let dr := fderiv ℝ (r c) p u
    fderiv ℝ (B c) p u = r c p • V.2 + dr • labelValue c p ∧
    V.1 ^ 2 = (2 * (1 / (1 + r c p ^ 2) * dr)) ^ 2 := by
  let γ : ℝ → E := fun t => p + t • u
  have hg : HasDerivAt γ u 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hc := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs : HasDerivAt (fun s => labelValue c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have ht : HasDerivAt (fun s => time c (γ s))
      (fderiv ℝ (ambientCoords c) (γ 0) u).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hc
  have hr := (r_diff c hn).hasFDerivAt.comp_hasDerivAt 0 hg
  have hB := ((B_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have hθ : HasDerivAt (fun t => chartDepth c (γ t))
      (2 * (1 / (1 + r c (γ 0) ^ 2) * fderiv ℝ (r c) (γ 0) u)) 0 :=
    hr.arctan.const_mul 2
  have hh : (fun t => chartDepth c (γ t)) =ᶠ[𝓝 0] (fun t =>
      if c.2 then Real.pi - time c (γ t) else time c (γ t)) := by
    filter_upwards [hg.continuousAt.eventually
      (w_smooth.continuous.continuousAt.eventually_ne hn)] with t h
    exact chartDepth_eq c h
  constructor
  · have he := hB.unique ((hr.fun_smul hs).congr_of_eventuallyEq
      (Eventually.of_forall fun t => B_eq c (γ t)))
    simpa only [Function.comp_apply,h0] using he
  · have hd := hθ.congr_of_eventuallyEq hh.symm
    rw [h0] at ht hd
    by_cases hb : c.2 = true
    · simp only [if_pos hb] at hd
      rw [hd.unique (ht.const_sub Real.pi),neg_sq]
    · simp only [if_neg hb] at hd
      rw [hd.unique ht]
end

/-! A nonsingular quadratic expression near either core. -/

local notation "E" => Atlas.X

open Geo (roundCoeffs roundCylinder)
open Relabel (bilinear transform frame bilinear_pullback eval_bilinear θ_left θ_right dθ_left dθ_right)
private theorem pull_left {t : ℝ} (ht : t < 1) (q : Label) (v : Relabel.Frame) :
    bilinear (Relabel.pullback roundCoeffs) t q v v =
      v.dt ^ 2 + v.k ^ 2 + Gauge9.f₁sq t * v.i ^ 2 + Gauge9.f₂sq t * v.j ^ 2 := by
  rw [bilinear_pullback]
  simp [roundCoeffs,bilinear,transform,Relabel.C,Relabel.S,Relabel.rate,θ_left ht.le,dθ_left ht]
  poly_close

private theorem pull_right {t : ℝ} (ht : 2 < t) (q : Label) (v : Relabel.Frame) :
    bilinear (Relabel.pullback roundCoeffs) t q v v =
      v.dt ^ 2 + v.k ^ 2 + Gauge9.f₁sq (Real.pi-t) * v.i ^ 2 +
      Gauge9.f₂sq (Real.pi-t) * v.j ^ 2 := by
  rw [bilinear_pullback]
  simp [roundCoeffs,bilinear,transform,Relabel.C,Relabel.S,Relabel.rate,θ_right ht.le,dθ_right ht,
    show (2:ℝ)*(Real.pi/4) = Real.pi/2 by poly_close,Gauge9.f₂sq]
  poly_close

theorem length_regular (c : Chart) {p : E} (hw : w p ≠ 0) (hl : chartDepth c p < 1)
    (u : E) :
    let q := labelValue c p
    let V := fderiv ℝ (ambientCoords c) p u
    eval roundCylinder c p u u = V.1 ^ 2 + σ₃ q V.2 ^ 2 +
      Gauge9.f₁sq (chartDepth c p) * σ₁ q V.2 ^ 2 +
      Gauge9.f₂sq (chartDepth c p) * σ₂ q V.2 ^ 2 := by
  dsimp only
  rw [roundCylinder,eval_bilinear _ c hw]
  rw [chartDepth_eq c hw] at hl ⊢
  by_cases h : c.2 = true
  · simp only [if_pos h] at hl ⊢
    have hh : 2 < time c p := by linarith only [Real.pi_gt_three,hl]
    exact pull_right hh _ _
  · simp only [if_neg h] at hl ⊢
    exact pull_left hl _ _

def denom (y : ℝ) := y^2 + 4*y + 1

theorem denom_pos {y : ℝ} (hy : 0 ≤ y) : 0 < denom y := by unfold denom; positivity

/-- This formula has no division by the radial coordinate. -/
def cart (c : Chart) (p u : E) : ℝ :=
  let y := fiberSquare c p
  let d := fderiv ℝ (B c) p u
  (1 - y*(y+4)/denom y) * ((u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4) +
    (y+4)/denom y * σ₀ d d +
    (7-2*y-y^2)/((1+y)^2*denom y) * (σ₀ (B c p) d)^2 -
    (σ₂ (B c p) d)^2 / denom y

private theorem length_algebra (y h i j k : ℝ) (hy : 0 ≤ y) :
    (2 * (1 / (1+y) * h))^2 + k^2 + y*(y+4)/denom y*i^2 + (4*y+1)/denom y*j^2 =
    (1 - y*(y+4)/denom y) * (k^2 + j^2) +
    (y+4)/denom y * (h^2 + y*(i^2 + j^2 + k^2)) +
    (7-2*y-y^2)/((1+y)^2*denom y) * (y*h^2) -
    (y*j)^2 / denom y := by
  have hd := denom_pos hy
  field_simp
  unfold denom
  poly_close

private theorem spinor_algebra (q v : E) (x h : ℝ) (hq : σ₀ q q = 1) (hv : σ₀ q v = 0) :
    let d := x • v + h • q
    σ₀ d d = h^2 + x^2 * (σ₁ q v ^ 2 + σ₂ q v ^ 2 + σ₃ q v ^ 2) ∧
    σ₀ (x • q) d ^ 2 = x^2 * h^2 ∧ σ₂ (x • q) d = x^2 * σ₂ q v := by
  have he := σ_norm q v
  rw [hv,hq,zero_pow (by decide : 2 ≠ 0),zero_add,one_mul] at he
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (simp [σ₀]; poly_close)) h^2*hq + 2*x*h*hv
  · have hh : σ₀ (x • q) (x • v + h • q) = x*h := by
      linear_combination (norm := (simp [σ₀]; poly_close)) x*h*hq + x^2*hv
    rw [hh,mul_pow]
  · simp [σ₂]; poly_close

theorem cart_eq (c : Chart) {p : E} (hw : w p ≠ 0) (hl : chartDepth c p < 1) (u : E) :
    eval roundCylinder c p u u = cart c p u := by
  have hz : Gauge9.z (chartDepth c p) = r c p ^ 2 := by
    simp [Gauge9.z,Hopf.ρ,chartDepth,r,Real.tan_arctan]
  have ht : regular (chartDepth c p) := by
    rw [chartDepth_eq c hw]
    split
    · exact Gauge9.reflected_regular (time_regular c hw)
    · exact time_regular c hw
  obtain ⟨hd,ht'⟩ := radial_derivatives c hw u
  have hq : σ₀ (labelValue c p) (labelValue c p) = 1 := σ₀_unit (label c p hw)
  obtain ⟨ha,hb,hc⟩ := spinor_algebra _ _ (r c p) (fderiv ℝ (r c) p u) hq
    (ambient_tangent hw u)
  rw [length_regular c hw hl,cart]
  rw [Gauge9.f₁sq_eq ht,Gauge9.f₂sq_eq ht,hz,ht',hd,B_eq,ha,hb,hc,← base_length c hw,
    ← r_sq c p]
  exact length_algebra _ _ _ _ _ (sq_nonneg _)

theorem cart_smooth (c : Chart) (u : E) : ContDiff ℝ ∞ (fun p => cart c p u) := by
  have hs := B_smooth c
  have hd := (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))
  have ha : ContDiff ℝ ∞ (fun p => fderiv ℝ (B c) p u) := hd
  have hy := fiberSquare_smooth c
  have he := D_smooth c
  have hg : ContDiff ℝ ∞ (fun p => denom (fiberSquare c p)) := by unfold denom; fun_prop
  have hn (p : E) := denom_pos (fiberSquare_nonneg c p)
  have hm (p : E) := fiberSquare_nonneg c p
  have hj (p : E) := D_pos c p
  unfold cart σ₀ σ₂
  dsimp only
  fun_prop (disch := intro p; specialize hn p; specialize hm p; specialize hj p; positivity)
end Twisted.RoundAtlas

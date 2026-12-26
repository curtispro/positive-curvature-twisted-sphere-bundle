import FamCoreBackLength

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2400000

/- Joint dependence on amplitude and affine point, up to second derivatives. -/
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
section
open CoreRow (Param joint_partial)
variable {a : ℝ} (ha : 0 < a) (c : Chart)

lemma omega_smooth (v : X) : ContDiff ℝ ∞ (fun y => omega c y v) := by
  have h := Core.section_smooth c
  have hd : ContDiff ℝ ∞ (fun y => qvel c y v) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  unfold omega σ₁
  fun_prop

include ha
lemma W_joint (v : X) : ContDiff ℝ ∞ (fun t : Param => W a t.1 c t.2 v) :=
  contDiff_const.mul (((omega_smooth c v).comp contDiff_snd).sub (CoreRow.spin_joint ha c v))

lemma tr_joint (v : X) : ContDiff ℝ ∞ (fun t : Param => tr a t.1 c v t.2) := by
  have h := W_joint ha c v
  have hl := radial_smooth c v
  have hs := scale_smooth c
  have hk := lam_smooth c
  have he := CoreRow.stretch_joint ha c v
  have hn := smNorm
  have hi := smInner v
  have hj := smArea v
  have hr : ContDiff ℝ ∞ (fun x => round c x v) :=
    contDiff_const.div ((Core.D_smooth c).pow 4) fun x => pow_ne_zero _ (Core.D_pos c x).ne'
  unfold tr coupling horiz
  fun_prop

lemma pol_joint (i j : I4) : ContDiff ℝ ∞ (fun t : Param => pol a t.1 c t.2 i j) :=
  (((tr_joint ha c _).sub (tr_joint ha c _)).sub (tr_joint ha c _)).div_const _

lemma first_joint (i j k : I4) : ContDiff ℝ ∞ (fun t : Param => dg (pol a t.1) c t.2 i j k) :=
  joint_partial (f:=fun p x => pol a p c x i j) (pol_joint ha c i j) k

lemma second_joint (i j k l : I4) :
    Continuous (fun t : Param => ddg (pol a t.1) c t.2 i j k l) :=
  (joint_partial (f:=fun p x => dg (pol a p) c x i j k) (first_joint ha c i j k) l).continuous

lemma tensor_cont {t : Param} (hx : Atlas.w t.2 = 0) (i j k l : I4) :
    ContinuousAt (fun t : Param => tensor a t.1 c t.2 i j k l) t := by
  let M := fun t : Param => matrixAt (pol a t.1) c t.2
  have hh : ∀ i j, ContDiffAt ℝ 0 (fun z => M z i j) t :=
    fun i j => (contDiff_infty.mp (pol_joint ha c i j) 0).contDiffAt
  have hd : (M t).det ≠ 0 := (pos _ _ c hx).det_pos.ne'
  have hi (i j : I4) :
      ContinuousAt (fun z : Param => inverseField (pol a z.1) c z.2 i j) t :=
    (inverse_contDiffAt hh hd i j).continuousAt
  have hg (i j k : I4) : Continuous (fun z : Param => christoffel (pol a z.1) c z.2 i j k) :=
    ((((first_joint ha c j k i).add (first_joint ha c i k j)).sub
      (first_joint ha c i j k)).div_const 2).continuous
  have hc (i j k l : I4) : ContinuousAt (fun z : Param =>
      contract (pol a z.1) (inverseField (pol a z.1)) c z.2 i j k l) t := by
    unfold contract
    have hg' (r s b : I4) : ContinuousAt (fun z : Param => christoffel (pol a z.1) c z.2 r s b) t := (hg r s b).continuousAt
    fun_prop
  have h₂ := second_joint ha c
  exact ((((((h₂ j k i l).add (h₂ i l j k)).sub (h₂ j l i k)).sub (h₂ i k j l)).div_const 2).continuousAt.add
    (hc i l j k)).sub (hc i k j l)

lemma curl_cont (i j : I4) : Continuous (fun t : Param => curl a t.1 c i j t.2) := by
  have hs := scale_smooth c
  have hc (i j : I4) : Continuous (fun t : Param => partialD i (Q a t.1 c j) t.2) :=
    (joint_partial (f:=fun p x => Q a p c j x)
      ((hs.comp contDiff_snd).mul (W_joint ha c (Atlas.e j))) i).continuous
  have hw (v : X) := (W_joint ha c v).continuous
  have hl (v : X) := (radial_smooth c v).continuous
  have hh : Continuous (fun t : Param => U a t.1 c i j t.2) :=
    (hs.continuous.comp continuous_snd).mul
      (((hw _).mul ((hl _).comp continuous_snd)).sub (((hl _).comp continuous_snd).mul (hw _)))
  exact ((hc i j).sub (hc j i)).add (continuous_const.mul hh)

lemma disc_cont {t : Param} (hx : Atlas.w t.2 = 0) :
    ContinuousAt (fun z : Param => disc a z.1 c z.2) t := by
  have hh (i : I4) := (CoreRow.horiz_joint ha c (Atlas.e i)).continuous
  have hb : Continuous (fun z : Param => detB a z.1 c z.2) := by
    unfold detB area
    simp only [baseLinear,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have hl : Continuous (fun z : Param => left c z.2) := by
    simp only [left_eq]
    exact continuous_const.mul (((scale_smooth c).continuous.comp continuous_snd).pow 2)
  have hr := (tensor_cont ha c hx 0 1 0 1).sub
    ((continuousAt_const (y:=kappa)).mul (hb.continuousAt.pow 2))
  exact (((continuousAt_const.mul hl.continuousAt).mul hr).sub
    (continuousAt_const.mul ((curl_cont ha c 0 1).continuousAt.pow 2)))
end

/- The strict center inequality persists simultaneously in every chart
   point and for every choice of cutoff widths. -/
section
open ScaledBlocks (Vec)

def Safe (a p : ℝ) (c : Chart) (x : X) :=
  0 < disc a p c x ∧ detB a p c x ≠ 0

theorem safe_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
      Atlas.w x=0 → Safe a (amplitude n) c x := by
  apply eventually_all.mpr
  intro c
  have hk : IsCompact (Metric.closedBall (0:X) 1 ∩ {x | Atlas.w x=0}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq w_smooth.continuous continuous_const)
  have he : ∀ᶠ p in 𝓝 (0:ℝ), ∀ x ∈ Metric.closedBall (0:X) 1 ∩ {x | Atlas.w x=0},
      Safe a p c x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hz : Atlas.w x=0 := hx.2
    have hh (i : I4) := (CoreRow.horiz_joint ha c (Atlas.e i)).continuous
    have hb : Continuous (fun z : ℝ × X => detB a z.1 c z.2) := by
      unfold detB area
      simp only [baseLinear,LinearMap.coe_mk,AddHom.coe_mk]
      fun_prop
    have hn : detB a 0 c x ≠ 0 := by
      intro h
      have h' := det_sq a c x
      rw [h] at h'
      nlinarith [sq_pos_of_pos (fpos x)]
    exact ((disc_cont ha c (t:=(0,x)) hz).eventually (lt_mem_nhds (disc_pos ha c hz))).and
      ((hb.continuousAt (x:=(0,x))).eventually_ne hn)
  filter_upwards [decays.eventually he] with n hn x hx hw
  exact hn x ⟨hx,hw⟩

def chartForm (a p : ℝ) (c : Chart) (x : X) (M N : ℝ) :=
  37*K c x*N^2 + tensor a p c x 0 1 0 1*M^2 - 3*curl a p c 0 1 x*M*N

def block (a p : ℝ) (c : Chart) (x : X) (ξ : Vec) :=
  chartForm a p c x (ξ 1/detB a p c x) (ξ 0/scale c x)

lemma form_positive {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (M N : ℝ) :
    kappa*((scale c x*N)^2 + (detB a p c x*M)^2) ≤ chartForm a p c x M N := by
  have hd := h.1
  have hu : 0 ≤ (2*left c x*N - 3*curl a p c 0 1 x*M)^2 + disc a p c x*M^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ)<4 by norm_num) (left_pos c x))
  have he : chartForm a p c x M N-kappa*((scale c x*N)^2+(detB a p c x*M)^2) =
    left c x*N^2 + right a p c x*M^2 -3*curl a p c 0 1 x*M*N := by
    unfold chartForm left right;poly_close
  unfold disc at hu
  rw [← sub_nonneg,← mul_sub,he]
  linear_combination hu

lemma block_positive {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (ξ : Vec) :
    kappa*((ξ 0)^2+(ξ 1)^2) ≤ block a p c x ξ := by
  have hh := form_positive h (ξ 1/detB a p c x) (ξ 0/scale c x)
  rwa [mul_div_cancel₀ _ (scale_pos c x).ne',mul_div_cancel₀ _ h.2] at hh
end

/- The two oriented minors, in the actual orthonormal basis at a core. -/

lemma baseLinear_zero (a p : ℝ) (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    baseLinear a p c x (Atlas.e i) = 0 := by
  have hv : Atlas.e i 0=0 ∧ Atlas.e i 1=0 := by fin_cases i <;> simp [Atlas.e] at *
  have ht := baseLinear_norm a p c x (Atlas.e i)
  simp only [hv.1,hv.2,stretchTerm,baseZ_zero c x hi] at ht
  norm_num at ht
  ext k
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (baseLinear a p c x (Atlas.e i) 0),
    sq_nonneg (baseLinear a p c x (Atlas.e i) 1)]

lemma base_linear (a p : ℝ) (c : Chart) (x v : X) :
    baseLinear a p c x v =
      v 0 • baseLinear a p c x (Atlas.e 0) + v 1 • baseLinear a p c x (Atlas.e 1) := by
  have h : (∑ i, v i • Atlas.e i) = v := by ext; simp [Finset.sum_apply,Atlas.e]
  conv_lhs => rw [← h,map_sum]
  simp [Fin.sum_univ_four,baseLinear_zero a p c x (i:=2) (by decide),
    baseLinear_zero a p c x (i:=3) (by decide)]

lemma minor1 (a p : ℝ) (c : Chart) (x v w : X) :
    wedge (coreBasis a p c x v) (coreBasis a p c x w) 1 =
      detB a p c x * PureTrace.normalMinor v w := by
  change baseLinear a p c x v 0 * baseLinear a p c x w 1 -
    baseLinear a p c x v 1 * baseLinear a p c x w 0 = _
  rw [base_linear _ _ _ _ v,base_linear _ _ _ _ w]
  simp [detB,area,PureTrace.normalMinor]
  poly_close

lemma minor0 (a p : ℝ) (c : Chart) (x v w : X) :
    wedge (coreBasis a p c x v) (coreBasis a p c x w) 0 =
      scale c x * PureTrace.baseMinor v w := by
  simp [wedge,coreBasis,PureTrace.normalMinor,PureTrace.baseMinor,← scale_eq]
  linear_combination (v 2*w 3-v 3*w 2) * Real.sq_sqrt (scale_pos c x).le

lemma block_chart {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (v w : X) :
    block a p c x (transverse (wedge (coreBasis a p c x v) (coreBasis a p c x w))) =
      chartForm a p c x (PureTrace.normalMinor v w) (PureTrace.baseMinor v w) := by
  rw [block]
  simp only [Weighted.transverse,Matrix.cons_val_zero,Matrix.cons_val_one,minor1,minor0]
  rw [mul_div_cancel_left₀ _ h.2,mul_div_cancel_left₀ _ (scale_pos c x).ne']

/- The six by six matrix of the unperturbed tensor in affine coordinates. -/
section
open CoreRow (sign Four lead tail quad)

def grid (T : Four) (i j : Six) := T (lead i) (tail i) (lead j) (tail j)

lemma as_grid {T : Four} (hl : ∀ i j k l, T j i k l = -T i j k l)
    (hr : ∀ i j k l, T i j l k = -T i j k l) (v w : X) :
    quad T v w v w = Weighted.form (grid T) (wedge v w) := by
  have he : CoreRow.matrix T LinearMap.id = grid T := by
    ext i j; simp [CoreRow.matrix,quad,Atlas.e,mul_ite,grid]
  rw [← he]
  exact CoreRow.quad_wedge hl hr LinearMap.id v w

def EvenAt (T : Four) : Prop :=
  ∀ i j k l, T i j k l = sign i * sign j * sign k * sign l * T i j k l

lemma parity {g h : Atlas.Tensor} {c : Chart} {x : X} (d : CoreRow.Parity g h c x) :
    EvenAt (curvature g (inverseField g) c x) := by
  have hz : CoreRow.Parity g 0 c x :=
    ⟨d.metric,zero_variation,d.core,d.fixed,Eventually.of_forall (by simp [CoreRow.reflT]),by simp⟩
  have he (s : ℝ) : family g 0 0 s = g := by ext;simp [family]
  intro i j k l
  simpa only [CoreRow.R,he] using hz.R_pm i j k l

lemma mixed_off {T : Four} (hp : EvenAt T) (i j : Six) (hi : i.val<2) (hj : 2 ≤ j.val) :
    grid T i j = 0 := by
  have h := hp (lead i) (tail i) (lead j) (tail j)
  have he : sign (lead i)*sign (tail i)=1 := by
    fin_cases i <;> simp [lead,tail,sign] at *
  have hf := CoreRow.mixed_sign j hj
  rw [neg_mul_neg] at hf
  rw [he,one_mul,hf] at h
  unfold grid; linarith

lemma left_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    tensor a p c x j i k l = -tensor a p c x i j k l :=
  curvature_swap_first _ (sym_inv a p c x) i j k l
lemma right_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    tensor a p c x i j l k = -tensor a p c x i j k l :=
  curvature_swap_last _ _ _ _ i j k l

def entries (b f t : ℝ) : Six → Six → ℝ :=
  ![![b,-t,0,0,0,0],![-t,f,0,0,0,0],![0,0,0,0,t/2,0],![0,0,0,0,0,t/2],
    ![0,0,t/2,0,0,0],![0,0,0,t/2,0,0]]

private lemma mixedIndices (P : Six → Prop) (a : P 2) (b : P 3) (c : P 4) (d : P 5) :
    ∀ i : Six, 2 ≤ i.val → P i := by
  intro i hi
  fin_cases i <;> first | assumption | exact absurd hi (by decide)

private lemma pureIndices (P : Six → Prop) (a : P 0) (b : P 1) :
    ∀ i : Six, i.val < 2 → P i := by
  intro i hi
  fin_cases i <;> first | assumption | exact absurd hi (by decide)

lemma mixed_grid {a : ℝ} (ha : 0<a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    grid (tensor a p c x) i j =
      entries (tensor a p c x 0 1 0 1) (37*K c x) (curl a p c 0 1 x) i j := by
  have hz (i : I4) : curl a p c i i x=0 := by linarith [curl_swap a p c i i x]
  have ht {i j m n : I4} (hi : i.val<2) (hj : j.val<2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :=
    mixed ha p c hx hi hj hm hn
  revert j
  revert i
  apply mixedIndices <;> apply mixedIndices <;>
    (simp (disch:=decide) [grid,lead,tail,entries,left_swap a p c x 1 3,
      right_swap a p c x _ _ 1 3,ht,hz,curl_swap a p c 0 1 x,A,areaF,Atlas.e] <;> poly_close)
end

/- The Plücker identity turns the skew mixed block into a single
   off-diagonal coefficient on the two pure minors. -/
section
open CoreRow (lead tail quad)
variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)

include ha hx in
lemma grid_eq (h : EvenAt (tensor a p c x)) :
    grid (tensor a p c x) = entries (tensor a p c x 0 1 0 1) (37*K c x) (curl a p c 0 1 x) := by
  have hs (i j : Six) : grid (tensor a p c x) j i = grid (tensor a p c x) i j :=
    interchange ha p c x _ _ _ _
  have he : tensor a p c x 0 1 2 3 = -curl a p c 0 1 x := by
    rw [mixed_pure ha p c hx (by decide) (by decide) (by decide) (by decide)]
    simp [A,areaF,Atlas.e]
  have hr : tensor a p c x 2 3 0 1 = -curl a p c 0 1 x := by
    rw [interchange ha p c x 0 1 2 3,he]
  ext i j
  rcases lt_or_ge i.val 2 with hi|hi <;> rcases lt_or_ge j.val 2 with hj|hj
  · revert j
    revert i
    apply pureIndices <;> apply pureIndices <;>
      simp [grid,lead,tail,entries,he,hr,pure_normal ha p c hx]
  · rw [mixed_off h i j hi hj]
    revert j
    revert i
    apply pureIndices <;> apply mixedIndices <;> rfl
  · rw [hs j i,mixed_off h j i hj hi]
    revert j
    revert i
    apply mixedIndices <;> apply pureIndices <;> rfl
  · exact mixed_grid ha p c hx i j hi hj

lemma plucker (v w : X) :
    let ξ := wedge v w
    ξ 2*ξ 4 + ξ 3*ξ 5 = -ξ 0*ξ 1 := by
  simp [wedge,PureTrace.normalMinor,PureTrace.baseMinor];poly_close

lemma reduced_entries (b f t : ℝ) (v w : X) :
    Weighted.form (entries b f t) (wedge v w) =
      f*(PureTrace.baseMinor v w)^2 + b*(PureTrace.normalMinor v w)^2 -
        3*t*PureTrace.normalMinor v w*PureTrace.baseMinor v w := by
  change Weighted.form (entries b f t) (wedge v w) =
    f*(wedge v w 1)^2 + b*(wedge v w 0)^2 - 3*t*wedge v w 0*wedge v w 1
  simp [Weighted.form,Six,Fin.sum_univ_succ,entries]
  linear_combination t*plucker v w

include ha hx in
lemma center_expression (h : EvenAt (tensor a p c x)) (v w : X) :
    quad (tensor a p c x) v w v w =
      chartForm a p c x (PureTrace.normalMinor v w) (PureTrace.baseMinor v w) := by
  rw [as_grid (left_swap a p c x) (right_swap a p c x),grid_eq ha p c hx h,reduced_entries]
  rfl
end

/- The complete core coframe theorem. One threshold works at both zero
   sections and for every positive pair of flattening parameters. -/

open Schedule.Spin

variable {u ρ B₀ ε b C κ : ℝ} {Q₀ : ℕ → ℝ → Prop} {Y : Adaptive u ρ B₀ Q₀}

theorem coframe {e : Y.Active} (hC : CoreRow.Certified e C) (hk : κ ≤ 1/100)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hx : x ∈ Metric.closedBall (0:X) 1) (hw : Atlas.w x=0)
    (hs : Safe (u^2) (amplitude n) c x) :
    Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  apply hC.coframe n hε hb c hx hw (block (u^2) (amplitude n) c x)
  · intro ξ
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (block_positive hs _)
  have ha := sq_pos_of_pos Y.hu
  have hi := (e.diffeo n).2
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg := plan_strict (Y.x n) (Adaptive.Active.bound Y n)
  have hm : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets ha hi he hg hε hb c hw
  have ht := pol_jets ha hi he hg hε hb c hw
  have hr : EvenAt (tensor (u^2) (amplitude n) c x) := by
    unfold tensor
    rw [← ht.curvature_eq,← hm.curvature_eq]
    exact parity (CoreRow.chosen e n hε hb c hw)
  intro v w hv
  have harea : areaSquared (e.background n ε b) c x v w = 1 := by
    obtain ⟨_,h1,h2,h3⟩ := hv
    change eval (e.background n ε b) c x v v = 1 at h1
    change eval (e.background n ε b) c x w w = 1 at h2
    change eval (e.background n ε b) c x v w = 0 at h3
    rw [areaSquared,h1,h2,h3]
    norm_num
  have harea' : areaSquared (conn (u^2) (amplitude n)) c x v w = 1 := by
    simpa only [areaSquared,eval,hm.matrices.1] using harea
  rw [block_chart hs,frameSection,family_at_zero]
  change sectionalAt (conn _ _) (inverseField (conn _ _)) c x v w = _
  rw [sectionalAt,harea',div_one]
  simp only [ht.curvature_eq]
  exact center_expression ha _ _ hw hr v w

/-- The bound is chosen before the budget and the sequence of angular
    diffeomorphisms. No radial cutoff width enters the frequency threshold. -/
theorem uniform {u : ℝ} (hu : 0 < u) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n in atTop,
      ∀ {ρ B : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P} (e : Y.Active)
        {κ C ε b : ℝ}, κ ≤ 1/100 → C₀ ≤ C → 0 < ε → 0 < b →
        ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1, Atlas.w x=0 →
          Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  obtain ⟨C₀,hC,h⟩ := CoreRow.center_uniform hu
  refine ⟨C₀,hC,?_⟩
  filter_upwards [safe_eventually (sq_pos_of_pos hu)] with n hn ρ B P Y e κ C ε b hk hc hε hb c x hx hw
  exact coframe ((h e).enlarge hc) hk n hε hb c hx hw (hn c x hx hw)
end Twisted.Metric10.CoreBack

/- Every correction to the physical Cartesian end tensor vanishes in
   the same open strip, at every return index. -/
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
section
variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

lemma correction_zero {φ : SpinFlow} {f g : Label → ℝ} (U : Solution φ f)
    (V : Solution φ g) {t : ℝ} (ht : t < 1/4 ∨ Real.pi-t < 1/4)
    (q : Label) : Return7.correction U V t q = 0 := by
  rcases ht with ht|ht
  · obtain ⟨_,_,hl,hr⟩ := left_profiles ht
    simp [Return7.correction,hl,hr]
  · obtain ⟨_,_,hl,hr⟩ := right_profiles (t:=t) (by linarith)
    simp [Return7.correction,hl,hr]

lemma end_time {c : Chart} {x : X} (hw : Atlas.w x ≠ 0)
    (hx : chartDepth c x ≤ First9.width) :
    time c x ≤ First9.width ∨ Real.pi - time c x ≤ First9.width := by
  rw [chartDepth_eq c hw] at hx
  split at hx
  · exact Or.inr hx
  · exact Or.inl hx

lemma extra_zero (a p : ℝ) (A : ℝ → Label ≃ Label) (c : Chart) {x : X}
    (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    Mix.extra a p A c x i j = 0 := by
  by_cases hw : Atlas.w x = 0
  · simp [Mix.extra,Mix.pullback,hw]
  have hv := Mix.value_zero a p First9.width_spec.1 First9.width_spec.2.1
    (time_regular c hw) (end_time hw hx) (inverseLabel A c x hw)
  simp only [Mix.extra,Mix.pullback,if_neg hw,inverseMap_eq A c hw,hv,LinearMap.zero_apply]

lemma fill_on (G : Gluing a p) {d : ℝ}
    (h : Return (flow a p) (τ a p) (δ a p) d) (c : Chart) {x : X}
    (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    G.first ha hf hi h c x i j = Lift.tangential a p c x i j := by
  by_cases hw : Atlas.w x = 0
  · exact (G.first_germ ha hf hi h c x hw).self_of_nhds i j
  have ht : time c x < 1/4 ∨ Real.pi-time c x < 1/4 :=
    (end_time hw hx).imp (fun h => h.trans_lt First9.width_spec.2.1)
      (fun h => h.trans_lt First9.width_spec.2.1)
  have hc := correction_zero (G.solL h) (G.solR h) ht (inverseLabel A c x hw)
  simp only [Gluing.first,fill,Pi.add_apply,OrbitCoordinates.square,coords,
    (angular ha p hf hi).read_known c hw,OrbitCoordinates.inChart,OrbitPoint.move,hc,zero_mul,add_zero]

open Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem chosen (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x ≤ First9.width) (i j : I4) :
    e.first n c x i j = Lift.tangential (u^2) (amplitude n) c x i j := by
  have h := fill_on (sq_pos_of_pos (Y.x n).hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (returns (sq_pos_of_pos (Y.x n).hu) (Glide.large n)) c hx i j
  rw [Adaptive.Active.first,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,extra_zero _ _ _ c hx,add_zero]
  exact h

theorem window (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j = Lift.tangential (u^2) (amplitude n) c y i j := by
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact chosen e n c hy.le
end

/- In physical Cartesian normal coordinates the first variation is linear.
   Its covectors depend only on the point of the zero section and on the
   two base components of the test vectors. -/

open Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem tang_germ (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j = CoreRow.tang (u^2) (amplitude n) c y i j := by
  filter_upwards [window e n c hx,(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y h hy i j
  rw [h]
  exact Lift.local_eq _ _ c (hy.trans First9.width_spec.2.1) (Pi.single i 1) (Pi.single j 1)
end Twisted.Metric10.PolarFirst

/- The actual derivative of covariant curvature only requires a first
jet of the background. No second derivative of a moving cutoff appears. -/
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
section
open CoreRow (R Four tang Param sign)

abbrev M := I4 → I4 → ℝ
abbrev D := I4 → I4 → I4 → ℝ
abbrev J := M × D

def jet (g : Atlas.Tensor) (c : Chart) (x : X) : J := (g c x, dg g c x)
def Γ (d : D) (i j k : I4) := (d j k i + d i k j - d i j k)/2

def mat (g h : J) (s : ℝ) : Matrix I4 I4 ℝ :=
  Matrix.of fun i j => g.1 i j + s*h.1 i j

def gamma (g h : J) (s : ℝ) (i j k : I4) := Γ g.2 i j k + s*Γ h.2 i j k

def paired (g h : J) (s : ℝ) (i j k l : I4) :=
  ∑ a : I4, ∑ b : I4, gamma g h s i j a * (mat g h s)⁻¹ a b * gamma g h s k l b

def lin (d : Four) (i j k l : I4) :=
  (d j k i l + d i l j k - d j l i k - d i k j l)/2

def entry (g h : J) (d : Four) (s : ℝ) (i j k l : I4) :=
  s * lin d i j k l + paired g h s i l j k - paired g h s i k j l

def H (g h : Atlas.Tensor) (c : Chart) (x : X) : Four :=
  fun i j k l => deriv (fun s => R g h c x s i j k l) 0

variable {g h : Atlas.Tensor} (hg : Variation g) (hh : Variation h) (c : Chart) (x : X)

include hg hh in
theorem contract_formula (s : ℝ) (i j k l : I4) :
    contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l =
      paired (jet g c x) (jet h c x) s i j k l := by
  have hm : matrixAt (family g h 0 s) c x = mat (jet g c x) (jet h c x) s := by
    ext a b
    simp [matrixAt,family,mat,jet]
  have hz (i j k : I4) : christoffel 0 c x i j k = 0 := by simp [christoffel,dg,partialD]
  simp only [contract,christoffel_family hg hh zero_variation,hz,mul_zero,add_zero,inverseField,hm]
  rfl

include hg hh in
theorem curvature_formula (s : ℝ) (i j k l : I4) :
    R g h c x s i j k l = lin (ddg g c x) i j k l +
      entry (jet g c x) (jet h c x) (ddg h c x) s i j k l := by
  have hz (i j k l : I4) : ddg 0 c x i j k l = 0 := by simp [ddg,dg,partialD]
  simp only [R,curvature,ddg_family hg hh zero_variation,hz,mul_zero,add_zero,
    contract_formula hg hh,entry,lin]
  poly_close

include hg hh in
theorem derivative_formula (i j k l : I4) :
    H g h c x i j k l =
      deriv (fun s => entry (jet g c x) (jet h c x) (ddg h c x) s i j k l) 0 := by
  simp only [H,curvature_formula hg hh,deriv_const_add]

theorem germ_jets {h k : Atlas.Tensor} {c : Chart} {x : X}
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = k c y i j) :
    jet h c x = jet k c x ∧ ddg h c x = ddg k c x := by
  have hd (i j k' : I4) : (fun y => dg h c y i j k') =ᶠ[𝓝 x] (fun y => dg k c y i j k') := by
    have hi : (fun y => h c y i j) =ᶠ[𝓝 x] (fun y => k c y i j) := he.mono fun _ hy => hy i j
    filter_upwards [hi.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L (Atlas.e k')) hy
  refine ⟨Prod.ext (funext fun i => funext (he.self_of_nhds i)) ?_,?_⟩
  · exact funext fun i => funext fun j => funext fun k' => (hd i j k').eq_of_nhds
  funext i j k' l
  exact congrArg (fun L : X →L[ℝ] ℝ => L (Atlas.e l)) ((hd i j k').fderiv_eq (𝕜:=ℝ))
end

/- Uniform estimates on a fixed compact parameter set at zero radius. -/
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_bound {K : Set E} (hK : IsCompact K) (f : ℝ × E → F)
    (hf : ∀ y ∈ K, ContDiffAt ℝ 1 f (0,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ r : ℝ, |r| < δ →
      ‖f (r,y)‖ ≤ C ∧ ‖f (r,y) - f (0,y)‖ ≤ C * |r| := by
  let q := fun z : ℝ × E => (f z, fderiv ℝ f z)
  have hq (y : E) (hy : y ∈ K) : ContinuousAt q (0,y) :=
    ((hf y hy).continuousAt).prodMk (((hf y hy).fderiv_right (m:=0) (by simp)).continuousAt)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (f:=fun y => q (0,y)) fun y hy => ((hq y hy).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let C := max D 0 + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ K,
      DifferentiableAt ℝ f (s,y) ∧ ‖q (s,y)‖ ≤ C := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have h : ‖q (0,y)‖ < C := (hD y hy).trans_lt
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    filter_upwards [(hf y hy).eventually (by simp),
      (hq y hy).norm.eventually (gt_mem_nhds h)] with z hz h'
    exact ⟨hz.differentiableAt le_rfl,h'.le⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hu
  refine ⟨C,hc,δ,hδ,?_⟩
  intro y hy r hr
  let P := fun s : ℝ => (s,y)
  have ha (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      DifferentiableAt ℝ f (P s) ∧ ‖f (P s)‖ ≤ C ∧ ‖fderiv ℝ f (P s)‖ ≤ C :=
    ⟨(h hs y hy).1, (show max ‖f (P s)‖ ‖fderiv ℝ f (P s)‖ ≤ C from (h hs y hy).2) |>
      max_le_iff.mp⟩
  have h₀ := Metric.mem_ball_self hδ
    (x:=(0:ℝ))
  have hr' : r ∈ Metric.ball (0:ℝ) δ := by simpa [Metric.mem_ball] using hr
  refine ⟨(ha r hr').2.1,?_⟩
  have hd (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      HasDerivWithinAt (f ∘ P) (fderiv ℝ f (P s) (1,0)) (Metric.ball (0:ℝ) δ) s :=
    (((ha s hs).1.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
      ‖fderiv ℝ f (P s) (1,0)‖ ≤ C := by
    apply le_trans ((fderiv ℝ f (P s)).le_opNorm (1,0))
    simpa [Prod.norm_def] using (ha s hs).2.2
  simpa [P] using (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb h₀ hr'

lemma partial_smooth {f : ℝ × E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (0,x)) :
    ContDiffAt ℝ 1 (fun z => deriv (fun s => f (s,z)) 0) x := by
  let P : E → ℝ × E := fun z => (0,z)
  have hp : ContDiffAt ℝ 1 P x := contDiffAt_const.prodMk contDiffAt_id
  have h := ((hf.fderiv_right (m:=1) (by norm_num)).comp x hp).clm_apply
    (contDiffAt_const (c:=(1,(0:E))))
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hf.eventually (by simp))] with z hz
  have hd := (hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z))
  exact hd.deriv
end

/- Smooth parameterized jets. The error variables describe precisely
the first jet of the flattening correction divided by the radius. -/
section
open CoreRow (Param Four tang joint_partial)

abbrev T := Param × X × J
abbrev Z := ℝ × T

def path (z : Z) : Param := (z.2.1.1,z.2.1.2 + z.1 • z.2.2.1)

def gjet (a : ℝ) (c : Chart) (z : Z) : J :=
  jet (conn a (path z).1) c (path z).2 + z.1 • z.2.2.2
def hjet (a : ℝ) (c : Chart) (z : Z) : J := jet (tang a (path z).1) c (path z).2
def hdd (a : ℝ) (c : Chart) (z : Z) : Four := ddg (tang a (path z).1) c (path z).2

def model (a : ℝ) (c : Chart) (z : Z) : Four :=
  fun i j k l => deriv (fun s => entry (gjet a c z) (hjet a c z) (hdd a c z) s i j k l) 0

lemma path_smooth : ContDiff ℝ ∞ path := by unfold path; fun_prop

lemma jet_joint {f : ℝ → Atlas.Tensor} {c : Chart}
    (hf : ∀ i j, ContDiff ℝ ∞ (fun t : Param => f t.1 c t.2 i j)) :
    ContDiff ℝ ∞ (fun t : Param => jet (f t.1) c t.2) := by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hf i j
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    joint_partial (f:=fun p x => f p c x i j) (hf i j) k

variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma g_smooth : ContDiff ℝ ∞ (gjet a c) :=
  ((jet_joint (f:=conn a) (CoreRow.conn_joint ha c)).comp path_smooth).add
    (contDiff_fst.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

lemma h_smooth : ContDiff ℝ ∞ (hjet a c) :=
  (jet_joint (f:=tang a) (CoreRow.tang_joint ha c)).comp path_smooth

lemma dd_smooth (i j k l : I4) :
    ContDiff ℝ ∞ (fun z => hdd a c z i j k l) :=
  (joint_partial (f:=fun p x => dg (tang a p) c x i j k)
    (joint_partial (f:=fun p x => tang a p c x i j) (CoreRow.tang_joint ha c i j) k) l).comp path_smooth

lemma conn_pos {x : X} (hx : Atlas.w x=0) (p : ℝ) :
    (matrixAt (conn a p) c x).PosDef := by
  have he (v : X) : connLength a p c v x = CoreBack.tr a p c v x := by
    have hc : ContDiff ℝ ∞ (connLength a p c v) :=
      (CoreRow.connLength_joint ha c v).comp (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)
    exact (CoreBack.taylor ha p c v hx hc).eq
  have hm : matrixAt (conn a p) c x = matrixAt (CoreBack.pol a p) c x := by
    ext i j
    have h : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
    simp only [matrixAt,Matrix.of_apply,conn,CoreBack.pol,he,h]
  rw [hm]
  exact CoreBack.pos _ _ c hx

lemma determinant {t : T} (hx : Atlas.w t.1.2=0) :
    (mat (gjet a c (0,t)) (hjet a c (0,t)) 0).det ≠ 0 := by
  have h : mat (gjet a c (0,t)) (hjet a c (0,t)) 0 = matrixAt (conn a t.1.1) c t.1.2 := by
    ext i j
    simp [mat,matrixAt,gjet,path,jet]
  rw [h]
  exact (conn_pos ha c hx _).det_pos.ne'
end

/- Joint regularity of the derivative in all compact jet parameters. -/
section
variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma mat_smooth (i j : I4) :
    ContDiff ℝ 2 (fun q : ℝ × Z => mat (gjet a c q.2) (hjet a c q.2) q.1 i j) := by
  have h (f : Z → J) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ 2 (fun q : ℝ × Z => (f q.2).1 i j) :=
    (contDiff_infty.mp ((contDiff_pi.mp (contDiff_pi.mp hf.fst i) j).comp contDiff_snd) 2)
  exact (h _ (g_smooth ha c)).add (contDiff_fst.mul (h _ (h_smooth ha c)))

lemma gamma_smooth (i j k : I4) :
    ContDiff ℝ 2 (fun q : ℝ × Z => gamma (gjet a c q.2) (hjet a c q.2) q.1 i j k) := by
  have h (f : Z → J) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ 2 (fun q : ℝ × Z => Γ (f q.2).2 i j k) := by
    have hd (r s t : I4) : ContDiff ℝ ∞ (fun q : ℝ × Z => (f q.2).2 r s t) :=
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hf.snd r) s) t).comp contDiff_snd
    exact contDiff_infty.mp ((((hd j k i).add (hd i k j)).sub (hd i j k)).div_const 2) 2
  exact (h _ (g_smooth ha c)).add (contDiff_fst.mul (h _ (h_smooth ha c)))

variable {t : T} (hx : Atlas.w t.1.2 = 0)
include hx

lemma paired_smooth (i j k l : I4) :
    ContDiffAt ℝ 2 (fun q : ℝ × Z =>
      paired (gjet a c q.2) (hjet a c q.2) q.1 i j k l) (0,0,t) := by
  let A (q : ℝ × Z) := mat (gjet a c q.2) (hjet a c q.2) q.1
  have h (r s : I4) : ContDiffAt ℝ 2 (fun q => (A q)⁻¹ r s) (0,0,t) :=
    inverse_contDiffAt (M:=A) (n:=2) (x:=(0,0,t)) (fun i j => (mat_smooth ha c i j).contDiffAt)
      (determinant (t:=t) ha c hx) r s
  unfold paired
  exact ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
    (((gamma_smooth ha c i j r).contDiffAt).mul (h r s)).mul
      (gamma_smooth ha c k l s).contDiffAt

lemma model_smooth : ContDiffAt ℝ 1 (model a c) (0,t) := by
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  apply contDiffAt_pi.mpr; intro k
  apply contDiffAt_pi.mpr; intro l
  let f := fun q : ℝ × Z => entry (gjet a c q.2) (hjet a c q.2) (hdd a c q.2) q.1 i j k l
  apply partial_smooth (f:=f)
  have h (i j k l : I4) : ContDiff ℝ 2 (fun q : ℝ × Z => hdd a c q.2 i j k l) :=
    contDiff_infty.mp ((dd_smooth ha c i j k l).comp contDiff_snd) 2
  have hl := ((((h j k i l).add (h i l j k)).sub (h j l i k)).sub (h i k j l)).div_const 2
  exact (((contDiff_fst.mul hl).contDiffAt).add
    (paired_smooth (t:=t) ha c hx i l j k)).sub (paired_smooth (t:=t) ha c hx i k j l)
end

/- Direction-dependent Cartesian axes may move by any bounded multiple of
the radius. Their limiting frame only needs to respect the normal splitting. -/
section
open CoreRow (Param Four Axes sign flip lead tail quad)
open Weighted (Six)

abbrev Matrix6 := Six → Six → ℝ
abbrev Source := T × Axes × Axes
abbrev Domain := ℝ × Source

def coordinates (W : Four) (A : Axes) : Matrix6 :=
  fun i j => quad W (A (lead i)) (A (tail i)) (A (lead j)) (A (tail j))

def CompatibleAxes (A : Axes) := ∀ i, flip (A i) = (-sign i) • A i

lemma mixed_zero {W : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * W i j k l = -W i j k l)
    {A : Axes} (ha : CompatibleAxes A)
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) : coordinates W A i j = 0 := by
  have he := CoreRow.quad_odd ht (A (lead i)) (A (tail i)) (A (lead j)) (A (tail j))
  rw [ha,ha,ha,ha,CoreRow.quad_scalar,mul_assoc _ (-sign (lead j)),
    CoreRow.mixed_sign i hi,CoreRow.mixed_sign j hj] at he
  unfold coordinates
  linarith

def axesPath (q : Domain) := q.2.2.1 + q.1 • q.2.2.2

def rows (a : ℝ) (c : Chart) (q : Domain) : Matrix6 :=
  coordinates (model a c (q.1,q.2.1)) (axesPath q)

lemma coordinates_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {W : E → Four} {A : E → Axes}
    (hw : ContDiffAt ℝ 1 W x) (ha : ContDiffAt ℝ 1 A x) :
    ContDiffAt ℝ 1 (fun z => coordinates (W z) (A z)) x := by
  have he (i j : I4) := contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j
  have hd (i j k l : I4) := contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp (contDiffAt_pi.mp hw i) j) k) l
  apply contDiffAt_pi.mpr; intro r
  apply contDiffAt_pi.mpr; intro s
  unfold coordinates quad
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ContDiffAt.sum fun l _ =>
      ((((hd i j k l).mul (he (lead r) i)).mul (he (tail r) j)).mul (he (lead s) k)).mul
        (he (tail s) l)

lemma rows_smooth {a : ℝ} (ha : 0 < a) (c : Chart) {t : Source}
    (hx : Atlas.w t.1.1.2=0) : ContDiffAt ℝ 1 (rows a c) (0,t) := by
  have h : ContDiff ℝ 1 axesPath := by unfold axesPath; fun_prop
  have hq : ContDiff ℝ 1 (fun q : Domain => (q.1,q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact coordinates_smooth ((model_smooth (t:=t.1) ha c hx).comp
    (f:=fun q : Domain => (q.1,q.2.1)) (0,t) hq.contDiffAt) h.contDiffAt

def domain (L : ℝ) : Set Source :=
  ((Set.Icc 0 1 ×ˢ (Metric.closedBall 0 1 ∩ {x | Atlas.w x = 0})) ×ˢ
    (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)) ×ˢ
      (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)

theorem domain_compact (L : ℝ) : IsCompact (domain L) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_eq w_smooth.continuous continuous_const)) |>.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem bound {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ domain L, ∀ r : ℝ, |r| < δ →
      ∀ c : Chart, ∀ i j, |rows a c (r,t) i j| ≤ C ∧
        |rows a c (r,t) i j - rows a c (0,t) i j| ≤ C * |r| := by
  let f := fun q : Domain => fun c => rows a c q
  have hf (t : Source) (ht : t ∈ domain L) : ContDiffAt ℝ 1 f (0,t) :=
    contDiffAt_pi.mpr fun c => rows_smooth (t:=t) ha c ht.1.1.2.2
  obtain ⟨C,hC,δ,hδ,he⟩ := compact_bound (domain_compact L) f hf
  refine ⟨C,hC,δ,hδ,?_⟩
  intro t ht r hr c i j
  have hb {g : Chart → Matrix6} {B : ℝ} (h : ‖g‖ ≤ B) : |g c i j| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (g c i) j).trans ((norm_le_pi_norm (g c) i).trans
      ((norm_le_pi_norm g c).trans h))
  exact ⟨hb (he t ht r hr).1,hb (he t ht r hr).2⟩
end

/- The model is exactly the derivative of covariant curvature in the
physical affine chart, with no limiting or formal jet hypothesis. -/
section
open Schedule.Spin
open CoreRow (Axes)

variable {u ρ B ε b : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart)
include e hε hb

lemma exact_model {x v y : X} {r : ℝ} {E : J} (hy : y = x + r • v)
    (hd : chartDepth c y < First9.width)
    (he : jet (e.background n ε b) c y = jet (conn (u^2) (amplitude n)) c y + r • E) :
    model (u^2) c (r,(amplitude n,x),v,E) =
      H (e.background n ε b) (e.first n) c y := by
  obtain ⟨h₁,h₂⟩ := germ_jets (PolarFirst.tang_germ e n c hd)
  funext i j k l
  rw [derivative_formula (e.background_metric n hε hb).variation (e.variation n),he,h₁,h₂,hy]
  rfl

lemma center_model {x : X} (hw : Atlas.w x=0) (v : X) (E : J) :
    model (u^2) c (0,(amplitude n,x),v,E) =
      CoreRow.changeR (e.background n ε b) (e.first n) c x := by
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets (sq_pos_of_pos Y.hu) (e.diffeo n).2 he
      (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb c hw
  have hd : chartDepth c x < First9.width := by
    rw [chartDepth_zero c hw]; exact First9.width_spec.1
  have ht : jet (e.background n ε b) c x = jet (conn (u^2) (amplitude n)) c x + (0:ℝ) • E := by
    rw [zero_smul,add_zero]
    exact Prod.ext hg.matrices.1 hg.matrices.2.1
  rw [exact_model e n hε hb c (v:=v) (by simp) hd ht]
  funext i j k l
  exact ((CoreRow.chosen e n hε hb c hw).R_derivative i j k l).deriv

lemma center_zero {x : X} (hw : Atlas.w x=0) (v : X) (E : J)
    {A : Axes} (ha : CompatibleAxes A) (D : Axes)
    (i j : Weighted.Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    rows (u^2) c (0,((amplitude n,x),v,E),A,D) i j = 0 := by
  simp only [rows,axesPath,zero_smul,add_zero,center_model e n hε hb c hw]
  exact mixed_zero (CoreRow.chosen e n hε hb c hw).change_odd ha i j hi hj
end

/- Compact bound for every moving frame in the affine charts. -/

open CoreRow (Axes)
open Schedule.Spin

structure Ordinary (C r : ℝ) (W : Matrix6) : Prop where
  all : ∀ i j, |W i j| ≤ C
  mixed : ∀ i j, 2 ≤ i.val → 2 ≤ j.val → |W i j| ≤ C*r

lemma Ordinary.increase {C D r : ℝ} {W : Matrix6} (h : Ordinary C r W)
    (hc : C ≤ D) (hr : 0 ≤ r) : Ordinary D r W :=
  ⟨fun i j => (h.all i j).trans hc,
   fun i j hi hj => (h.mixed i j hi hj).trans (mul_le_mul_of_nonneg_right hc hr)⟩

lemma Ordinary.complete {C r w : ℝ} {W : Matrix6} (h : Ordinary C r W)
    (rad : ∀ i j, 4 ≤ i.val → 4 ≤ j.val → |W i j| ≤ C*r^3*w)
    (flat : W 5 5 = 0) : Weighted.Rows C r w W := ⟨h.all,h.mixed,rad,flat⟩

lemma factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r L : ℝ} (hr : 0 < r) {x y : E} (h : ‖y-x‖ ≤ L*r) :
    ∃ D ∈ Metric.closedBall (0:E) L, y = x + r • D := by
  refine ⟨r⁻¹ • (y-x),?_,by rw [smul_inv_smul₀ hr.ne',add_sub_cancel]⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm r]
  exact h

theorem jet_estimate {u : ℝ} (hu : 0 < u) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
      (n : ℕ) {ε b r : ℝ}, 0 < ε → 0 < b → 0 < r → r < δ →
    ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1, Atlas.w x = 0 →
    ∀ y, chartDepth c y < First9.width → ‖y-x‖ ≤ L*r →
    ‖jet (e.background n ε b) c y - jet (conn (u^2) (amplitude n)) c y‖ ≤ L*r →
    ∀ A₀ : Axes, CompatibleAxes A₀ → ‖A₀‖ ≤ L → ∀ A : Axes, ‖A-A₀‖ ≤ L*r →
      Ordinary C r (coordinates (H (e.background n ε b) (e.first n) c y) A) := by
  obtain ⟨C,hC,δ,hδ,he⟩ := bound (sq_pos_of_pos hu) L
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ρ B Q Y e n ε b r hε hb hr hr' c x hx hw y hd hy hj A₀ ha hA A h'
  obtain ⟨v,hv,eqv⟩ := factor hr hy
  obtain ⟨E,hE,eqE⟩ := factor hr hj
  obtain ⟨D,hD,rfl⟩ := factor hr h'
  let t : Source := (((amplitude n,x),v,E),A₀,D)
  have ht : t ∈ domain L := by
    refine ⟨⟨⟨CoreRow.amplitude_unit n,hx,hw⟩,hv,hE⟩,?_,hD⟩
    simpa [Metric.mem_closedBall] using hA
  have hh := he t ht r (by rwa [abs_of_pos hr]) c
  have hrows : rows (u^2) c (r,t) =
      coordinates (H (e.background n ε b) (e.first n) c y) (A₀ + r • D) := by
    unfold rows
    rw [← exact_model e n hε hb c eqv hd eqE]
    rfl
  rw [← hrows]
  refine ⟨fun i j => (hh i j).1,?_⟩
  intro i j hi hj
  have z : rows (u^2) c (0,t) i j = 0 := center_zero e n hε hb c hw v E ha D i j hi hj
  simpa only [z,sub_zero,abs_of_pos hr] using (hh i j).2
end Twisted.Metric10.PolarRows

/-! First and second derivatives of the induced metric on a parameterized
surface. The map can have rank two. No extension to a change of chart
or inverse map is required. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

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
  poly_close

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
  poly_close

end Twisted.Atlas.Leaf

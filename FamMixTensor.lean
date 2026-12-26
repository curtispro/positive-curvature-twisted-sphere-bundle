import FamMetric

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The mixed correction on the physical atlas. The four interior
coefficients are fixed before changing any of the angular maps. -/
namespace Twisted.Glide.Mix
open Atlas Hopf.AngularCharts Kernel9 Filter Topology
variable {a : ℝ} (ha : 0 < a) (p : ℝ) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)

include ha in
theorem smooth_value (δ : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun z : Args => value a p δ z.1 z.2.1 z.2.2) valid := by
  have ht := T_smooth ha p n
  have hk := K_smooth ha p n
  have hu := I_smooth ha p n
  have hv := J_smooth ha p n
  have h₁ := (coefficient First9.ti_regular n).mul (symPair n ht hu)
  have h₂ := (coefficient First9.tj_regular n).mul (symPair n ht hv)
  have h₃ := (coefficient (ki_regular δ) n).mul (symPair n hk hu)
  have h₄ := (coefficient (kj_regular δ) n).mul (symPair n hk hv)
  simp only [value_apply]
  exact ((h₁.add h₂).add h₃).add h₄

theorem supported (a p : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → value a p First9.width (t,q.val) = 0 :=
  value_germs a p First9.width_spec.1 First9.width_spec.2.1

def extra (a p : ℝ) (A : ℝ → Label ≃ Label) :=
  pullback A (value a p First9.width)

include ha hi in
theorem extra_variation : Variation (extra a p A) :=
  ⟨pullback_smooth hi (smooth_value ha p _) (supported a p),
   pullback_symmetric A (fun _ _ _ => value_symm a p _ _),
   pullback_compatible hi _⟩

local notation "B" => Glide.cylinder ha p hf hi

theorem extra_eval {t : ℝ} (ht : regular t) (q : Label) (u v : Atlas.X) :
    Atlas.eval (extra a p A) ((B).chart t q) ((B).point t q) u v =
      value a p First9.width (t,q.val) (Glide.pull A t q u) (Glide.pull A t q v) := by
  have hc := angular ha p hf hi
  have hw : Atlas.w ((B).point t q) ≠ 0 := hc.nonzero (q:=q) ht (.refl _ _)
  rw [extra,eval_pullback _ _ _ hw, hc.inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem augmented {k : Tensor} {f g : Label → ℝ}
    {U : Return7.Solution (B).φ f} {V : Return7.Solution (B).φ g}
    (hk : Return7.Entries (B) k U V) :
    Return7.Entries (B) (k + extra a p A) U V := by
  constructor
  · intro t q ht
    rw [← hk.xx t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readX ha p hf hi ht q,
      value_XX,add_zero]
  · intro t q ht
    rw [← hk.tx t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readT ha p hf hi ht q,
      readX ha p hf hi ht q,value_TX,add_zero]
  · intro t q ht
    rw [← hk.tt t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readT ha p hf hi ht q,value_TT,add_zero]

end Twisted.Glide.Mix

/-! A joint angular family and first variation. No curvature or moment
hypothesis is used for its smoothness, kernel equation or end germs. -/
namespace Twisted.Schedule.Spin
open Glide Weighted Filter Topology Hopf LabelExtension

variable {u ρ B : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P}

namespace Adaptive.Active
variable (e : Y.Active) (n : ℕ)

def rot (i : Side) : TiltFamily ((Y.x n).normShift i (Y.τ n)) :=
  Classical.choice (e n i)

theorem bound (Y : Adaptive u ρ B P) (n : ℕ) : |Y.τ n| < 1 :=
  by rw [abs_of_pos (Y.pos n)]; exact (lt_min_iff.mp (Y.small n).1).1

def A := (Y.x n).tiltAtlas (e.rot n .minus) (e.rot n .plus)

theorem diffeo : AngularCharts.SmoothForward (e.A n) ∧ AngularCharts.SmoothInverse (e.A n) :=
  (Y.x n).tiltAtlas_smooth (e.rot n .minus) (e.rot n .plus)

def chart : Cylinder := (Y.x n).tiltCylinder (e.rot n .minus) (e.rot n .plus)

def first : Atlas.Tensor :=
  (Y.x n).tiltFirst (bound Y n) (e.rot n .minus) (e.rot n .plus) +
    Mix.extra (u^2) (amplitude n) (e.A n)

theorem variation : Atlas.Variation (e.first n) := by
  have h := (Y.x n).tilt_variation (bound Y n) (e.rot n .minus) (e.rot n .plus)
  have k := Mix.extra_variation (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).2
  exact ⟨fun c i j l => (h.smooth c i j l).add (k.smooth c i j l),
    fun c x i j => congrArg₂ (· + ·) (h.symmetry c x i j) (k.symmetry c x i j),
    Kernel9.compatible_add h.transition k.transition⟩

theorem kernel (t : ℝ) (q : Label) (ht : regular t) :
    (e.chart n).lin (e.first n) t q = 0 := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
  exact (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).kernel t q ht

theorem core (c : Atlas.Chart) (w : Atlas.X) (hw : Atlas.w w = 0) :
    ∀ᶠ y in 𝓝 w, ∀ i j, e.first n c y i j =
      Glide.Lift.tangential (u^2) (amplitude n) c y i j := by
  filter_upwards [(Y.x n).tilt_core (bound Y n) (e.rot n .minus) (e.rot n .plus) c w hw,
    Mix.core_zero (e.A n) (Mix.supported (u^2) (amplitude n)) c w hw] with y h k i j
  simp only [first,Pi.add_apply,Mix.extra,h i j,k i j,add_zero]

end Adaptive.Active

end Twisted.Schedule.Spin

/-! Remaining geometric estimates with the charts and first variation fixed.
No chart, inverse, first variation or kernel identity is an input here. -/
namespace Twisted.Schedule.Spin
open Atlas Glide Weighted Filter Topology LabelExtension

structure Tensors where
  g : ℕ → Atlas.Tensor
  k : ℕ → Atlas.Tensor
  P : ℕ → Probe.Domain → Probe

variable {u ρ κ C R B : ℝ} {P : ℕ → ℝ → Prop}

def datum {Y : Adaptive u ρ B P} (e : Y.Active) (T : Tensors) (n : ℕ) : Data :=
  { initial n Y.hu Y.hρ Y.hs with
    b := e.chart n
    g := T.g n
    kBand := T.k n
    h₁ := e.first n
    Q := Probe.source (T.P n) }

end Twisted.Schedule.Spin

/-! Homogeneous extensions of angular data in the physical four-vector.
    The ambient norms on Fin 4 → ℝ are sup norms, so the radial variable
    here is defined by its coordinate polynomial. -/
namespace Twisted.Metric10
open Atlas Hopf Filter Topology

def d (x : X) := σ₀ x x
def len (x : X) := Real.sqrt (d x)
def dir (x : X) := (len x)⁻¹ • x
def hom (n : ℕ) (F : X → ℝ) (x : X) := (len x)^(n+2)*F (dir x)
def Angular (F : X → ℝ) : Prop := ∀ q : Label, ContDiffAt ℝ ∞ F q.val

theorem d_pos {x : X} (hx : x ≠ 0) : 0 < d x := by
  by_contra! h
  apply hx
  unfold d σ₀ at h
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),
    sq_nonneg (x 2),sq_nonneg (x 3)]

theorem d_smooth : ContDiff ℝ ∞ d := by unfold d σ₀; fun_prop

theorem len_cont : Continuous len := Real.continuous_sqrt.comp d_smooth.continuous

theorem len_pos {x : X} (hx : x ≠ 0) : 0 < len x := Real.sqrt_pos.mpr (d_pos hx)

@[simp] theorem len_zero : len 0 = 0 := by simp [len,d,σ₀]

theorem len_sq (x : X) : len x ^ 2 = d x := by
  by_cases hx : x = 0
  · simp [hx,d,σ₀]
  exact Real.sq_sqrt (d_pos hx).le

theorem dir_unit {x : X} (hx : x ≠ 0) : (∑ i, dir x i ^ 2) = 1 := by
  have hp := len_pos hx
  rw [← div_self hp.ne']
  simp only [dir,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  have he : (∑ i, x i ^ 2) = len x ^ 2 := by
    simp [len_sq,Fin.sum_univ_succ,d,σ₀]; poly_close
  rw [he]; field_simp

theorem hom_zero (n : ℕ) (F : X → ℝ) : hom n F 0 = 0 := by simp [hom]

theorem d_zero : HasFDerivAt (𝕜:=ℝ) d 0 0 := by
  have he : fderiv ℝ d 0 = 0 := by
    apply ContinuousLinearMap.ext; intro v
    have h := (d_smooth.differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t : ℝ => t • v) 0 ((hasDerivAt_id' (0:ℝ)).smul_const v)
    have hh := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (d v))
    have h' := h.unique (hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [d,σ₀]; poly_close))
    simpa using h'
  rw [← he]
  exact (d_smooth.differentiable (by simp) 0).hasFDerivAt

theorem hom_deriv_zero (n : ℕ) {F : X → ℝ} (hF : Angular F) :
    HasFDerivAt (𝕜:=ℝ) (hom n F) 0 0 := by
  let S : Set X := {q | (∑ i, q i ^ 2) = 1}
  have hc : IsCompact S := isCompact_iff_compactSpace.mpr compact_labels
  have hs : ContinuousOn F S := fun x hx => (hF ⟨x,hx⟩).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs
  have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp d_zero
  simp only [zero_add,show d 0 = 0 by simp [d,σ₀],ContinuousLinearMap.zero_apply,sub_zero] at h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hom_zero,zero_add,ContinuousLinearMap.zero_apply,sub_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ h
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [len_cont.continuousAt.eventually
    (gt_mem_nhds (show len 0 < 1 by simp))] with x hx
  by_cases hz : x = 0
  · simp [hz,hom_zero,d,σ₀]
  have hp := len_pos hz
  have hb := hC (dir x) (dir_unit hz)
  rw [hom,norm_mul,pow_add,norm_mul,len_sq]
  calc
    _ ≤ (1*‖d x‖)*C :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (by rw [Real.norm_of_nonneg (pow_nonneg hp.le n)]; exact pow_le_one₀ hp.le hx.le)
        (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
    _ = _ := by poly_close

theorem len_diff {x : X} (hx : x ≠ 0) : DifferentiableAt ℝ len x :=
  (d_smooth.differentiable (by simp) x).sqrt (d_pos hx).ne'

theorem dir_diff {x : X} (hx : x ≠ 0) : DifferentiableAt ℝ dir x :=
  ((len_diff hx).inv (len_pos hx).ne').smul differentiableAt_id

theorem hom_diff (n : ℕ) {F : X → ℝ} (hF : Angular F) : Differentiable ℝ (hom n F) := by
  intro x
  by_cases hx : x = 0
  · exact hx.symm ▸ (hom_deriv_zero n hF).differentiableAt
  exact ((len_diff hx).pow _).mul (((hF ⟨dir x,dir_unit hx⟩).differentiableAt
    (by simp)).comp x (dir_diff hx))

def nextHom (n : ℕ) (F : X → ℝ) (v q : X) : ℝ :=
  ((n:ℝ)+3)*σ₀ q v*F q + fderiv ℝ F q (v - σ₀ q v • q)

theorem next_smooth (n : ℕ) {F : X → ℝ} (hF : Angular F) (v : X) :
    Angular (nextHom n F v) := by
  intro q
  have hs : ContDiff ℝ ∞ (fun x => σ₀ x v) := by unfold σ₀; fun_prop
  exact ((contDiffAt_const.mul hs.contDiffAt).mul (hF q)).add
    (((hF q).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const.sub (hs.contDiffAt.smul contDiffAt_id)))

theorem hom_deriv (n : ℕ) {F : X → ℝ} (hF : Angular F) (v x : X) :
    fderiv ℝ (hom (n+1) F) x v = hom n (nextHom n F v) x := by
  by_cases hx : x = 0
  · rw [hx,(hom_deriv_zero _ hF).fderiv,hom_zero]; rfl
  let γ : ℝ → X := fun t => x + t • v
  have h0 : γ 0 = x := by simp [γ]
  have hp := len_pos hx
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hh : HasDerivAt (fun t => d (γ t)) (2*σ₀ x v) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (d v)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (2 * σ₀ x v))).add_const (d x)
    apply (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [d,σ₀,γ]; poly_close)).congr_deriv
    norm_num
  have hl : HasDerivAt (fun t => len (γ t)) (σ₀ (dir x) v) 0 := by
    apply (hh.sqrt (by rw [h0]; exact (d_pos hx).ne')).congr_deriv
    rw [h0,show √(d x) = len x from rfl]
    simp [dir,σ₀]; field_simp
  have hr : HasDerivAt (fun t => dir (γ t))
      ((len x)⁻¹ • (v - σ₀ (dir x) v • dir x)) 0 := by
    apply ((hl.inv (by rw [h0]; exact hp.ne')).fun_smul hγ).congr_deriv
    rw [h0]; funext i; simp [dir,h0]; field_simp; poly_close
  have hdf := (hF ⟨dir x,dir_unit hx⟩).differentiableAt (by simp)
  have hdf' : DifferentiableAt ℝ F (dir (γ 0)) := by rw [h0]; exact hdf
  have h₁ := (hl.fun_pow (n+1+2)).fun_mul (hdf'.hasFDerivAt.comp_hasDerivAt 0 hr)
  have h₂ := (hom_diff (n+1) hF (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have he := h₂.unique h₁
  simp only [h0,Function.comp_apply,map_smul,smul_eq_mul] at he
  rw [he,hom,nextHom]
  rw [show n+1+2-1 = n+2 by omega,show n+1+2 = n+2+1 by omega,pow_succ _ (n+2)]
  push_cast
  field_simp
  poly_close

theorem hom_smooth (n : ℕ) {F : X → ℝ} (hF : Angular F) : ContDiff ℝ n (hom n F) := by
  induction n generalizing F with
  | zero => simpa using (hom_diff 0 hF).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨hom_diff (n+1) hF,by simp,fun v => ?_⟩
    simp only [hom_deriv n hF v]
    exact ih (next_smooth n hF v)

/-! Multiplication by the logarithmic cutoff makes an arbitrary smooth
    function of the spin label smooth in the physical affine charts.
    No Fourier truncation or uniform higher derivative bound is used. -/
open RoundAtlas (B B_eq B_smooth r r_sq)
open FamCollar (χ)
def ray (c : Chart) (x : X) := (2 * atanFactor (fiberSquare c x)) • B c x

theorem ray_smooth (c : Chart) : ContDiff ℝ ∞ (ray c) :=
  (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp
    (fiberSquare_smooth c))).smul (B_smooth c)

theorem ray_eq (c : Chart) (x : X) : ray c x = chartDepth c x • labelValue c x := by
  rw [ray,B_eq,smul_smul,chartDepth,arctan_factor,Real.sq_sqrt (fiberSquare_nonneg c x)]
  rw [show Real.sqrt (fiberSquare c x) = r c x from rfl]
  ring_nf

theorem depth_cont (c : Chart) : Continuous (chartDepth c) := continuous_const.mul
  (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))

theorem depth_reg (c : Chart) {x : X} (hw : w x ≠ 0) : regular (chartDepth c x) := by
  rw [chartDepth_eq c hw]
  split
  · exact Gauge9.reflected_regular (time_regular c hw)
  · exact time_regular c hw

theorem ray_length (c : Chart) {x : X} (hw : w x ≠ 0) :
    len (ray c x) = chartDepth c x ∧ dir (ray c x) = labelValue c x := by
  have h := (depth_reg c hw).1
  have hs : d (ray c x) = chartDepth c x ^ 2 := by
    have he : σ₀ (labelValue c x) (labelValue c x) = 1 := σ₀_unit (label c x hw)
    rw [d,ray_eq]
    linear_combination (norm:= (simp [σ₀]; poly_close)) chartDepth c x ^ 2 * he
  have hlen : len (ray c x) = chartDepth c x := by rw [len,hs,Real.sqrt_sq h.le]
  exact ⟨hlen,by rw [dir,hlen,ray_eq,inv_smul_smul₀ h.ne']⟩

def turn (ε b : ℝ) (F : X → ℝ) (c : Chart) (x : X) : ℝ :=
  χ ε b (chartDepth c x) * F (labelValue c x)

theorem tail_div {ε b t : ℝ} (hb : 0 < b) (ht : 0 < t) (j : ℕ) :
    Profile.tail ε b 0 1 t =
      Profile.tail ε b j 1 t / b^j * t^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih]
    simp only [Profile.tail,if_neg ht.not_ge]
    rw [Profile.tail_step ε hb ht j,pow_succ b,pow_succ t]
    field_simp

theorem depth_sq (c : Chart) : ContDiff ℝ ∞ (fun x => chartDepth c x ^ 2) := by
  apply contDiff_infty.mpr
  intro n
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  exact contDiffAt_atanSquare ((contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt)
    (Eventually.of_forall (fiberSquare_nonneg c))

theorem turn_smooth {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    {F : X → ℝ} (hf : Angular F) (c : Chart) : ContDiff ℝ ∞ (turn ε b F c) := by
  apply contDiff_infty.mpr
  intro n
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hw : w x = 0
  · have hg := Profile.psi_admissible.extend_germ (half_pos hε) (sq_pos_of_pos hb)
    have ha := (Profile.tail_smooth (half_pos hε) (sq_pos_of_pos hb) (n+1) 1).comp (depth_sq c)
    have hm : ContDiff ℝ n (hom (2*n) F) :=
      (hom_smooth (2*n) hf).of_le (by exact_mod_cast (show n ≤ 2*n by omega))
    have hu := ((contDiff_infty.mp ha n).div_const ((b^2)^(n+1))).mul
      (hm.comp (contDiff_infty.mp (ray_smooth c) n))
    apply hu.contDiffAt.congr_of_eventuallyEq
    have hz : Tendsto (fun y => chartDepth c y ^ 2) (𝓝 x) (𝓝 0) := by
      simpa [chartDepth_zero c hw] using (depth_sq c).continuous.continuousAt (x:=x) |>.tendsto
    filter_upwards [hz.eventually hg] with y hy
    by_cases h : w y = 0
    · simp [turn,χ,Profile.extend,Function.comp_apply,chartDepth_zero c h,ray_eq,hom_zero]
    have hh := (depth_reg c h).1
    obtain ⟨hr,hd⟩ := ray_length c h
    change χ (ε/2) (b^2) (chartDepth c y ^ 2) = _ at hy
    rw [turn,RoundAtlas.χ_square ε b hh.le,hy,tail_div (sq_pos_of_pos hb) (sq_pos_of_pos hh) (n+1)]
    simp only [Function.comp_apply,hom,hr,hd,mul_assoc,← pow_mul,
      show 2*(n+1) = 2*n+2 by omega]
  · have hs : ContDiffAt ℝ ∞ F (labelValue c x) := hf (label c x hw)
    exact contDiffAt_infty.mp (((RoundAtlas.χ_depth_smooth hε hb c).contDiffAt).mul
      (hs.comp x (labelValue_smooth c hw))) n

/-! Bilinear form in the nonround atlas. The right two covectors
    are pulled through the complete contact gluing. -/
open Atlas Hopf Hopf.AngularCharts Glide Background Filter Topology
open FamCollar (χ χ_smooth)
abbrev Line := Params →ₗ[ℝ] ℝ
abbrev Form := Params →ₗ[ℝ] Line
private def square (f : Line) : Form where
  toFun v := f v • f
  map_add' u v := by rw [map_add,add_smul]
  map_smul' c u := by simp [mul_smul]

variable {a p ε b : ℝ}

def gamma (a p : ℝ) (l : X → ℝ) (x : X) : Line where
  toFun v := vert a p l x v.2
  map_add' u v := by
    simp [vert,omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]
    poly_close
  map_smul' s u := (forms_smul a p x u.2 l s).2.2

def forward (G : Gluing a p) (x : X) : Params →ₗ[ℝ] Params where
  toFun v := (v.1,fderiv ℝ G.R x v.2)
  map_add' u v := by simp
  map_smul' s u := by simp

def tran (G : Gluing a p) (x : X) : Line :=
  (Mix.J a p (0,G.R x)).comp (forward G x)

def vertical (G : Gluing a p) (x : X) : Line :=
  (gamma a p G.r (G.R x)).comp (forward G x)

def coeff (ε b t : ℝ) := 1 - defect t * χ ε b t

def forms (G : Gluing a p) (ε b : ℝ) (z : Params) : Form :=
  square (Mix.T a p z) + square (Mix.K a p z) +
  (1-ramp z.1) • (coeff ε b z.1 • square (Mix.J a p z) +
    fSquared z.1 • square (gamma a p G.l z.2)) +
  ramp z.1 • (coeff ε b (Real.pi-z.1) • square (tran G z.2) +
    fSquared (Real.pi-z.1) • square (vertical G z.2))

theorem forms_apply (G : Gluing a p) (ε b : ℝ) (z u v : Params) :
    forms G ε b z u v =
    u.1 * v.1 + alpha a p z.2 u.2 * alpha a p z.2 v.2 +
    (1-ramp z.1) * (coeff ε b z.1 * (beta a p z.2 u.2 * beta a p z.2 v.2) +
      fSquared z.1 * (vert a p G.l z.2 u.2 * vert a p G.l z.2 v.2)) +
    ramp z.1 * (coeff ε b (Real.pi-z.1) *
      (beta a p (G.R z.2) (fderiv ℝ G.R z.2 u.2) *
       beta a p (G.R z.2) (fderiv ℝ G.R z.2 v.2)) +
      fSquared (Real.pi-z.1) *
      (vert a p G.r (G.R z.2) (fderiv ℝ G.R z.2 u.2) *
       vert a p G.r (G.R z.2) (fderiv ℝ G.R z.2 v.2))) := rfl

theorem forms_symm (G : Gluing a p) (ε b : ℝ) (z u v : Params) :
    forms G ε b z u v = forms G ε b z v u := by rw [forms_apply,forms_apply]; poly_close

theorem forms_T (G : Gluing a p) (ε b t : ℝ) (q : Label) (v : Params) :
    forms G ε b (t,q.val) (1,0) v = v.1 := by
  simp [forms_apply,alpha,beta,vert,omega,Coframe.i,Coframe.j,Coframe.k,radialZ]

theorem forms_X (ha : 0 < a) (G : Gluing a p) (ε b t : ℝ) (q : Label) (v : Params) :
    forms G ε b (t,q.val) (0,field a p q.val) v = alpha a p q.val v.2 := by
  simp [forms_apply,G.restrict,G.field_map ha,alpha_field ha,beta_field,vert,omega_field,
    flow_invariant_deriv ha (G.leftSmooth 1) G.leftInv,
    flow_invariant_deriv ha (G.rightSmooth 1) G.rightInv]

theorem forms_squared (G : Gluing a p) (ε b : ℝ) {t : ℝ} (ht : regular t)
    (q : Label) (v : Params) :
    forms G ε b (t,q.val) v v =
      squared (flatten Profile.psi ε b) ramp t (G.components q v) := by
  have hr := Gauge9.reflected_regular ht
  simp only [forms_apply,G.restrict,squared,orbit,Gluing.components,coeff,χ,
    Profile.extend_pos _ _ _ ht.1,Profile.extend_pos _ _ _ hr.1]
  poly_close

theorem f_smooth : ContDiff ℝ ∞ fSquared := by
  unfold fSquared
  fun_prop (disch := intro x; positivity)

theorem coeff_smooth (hε : 0 < ε) (hb : 0 < b) :
    ContDiff ℝ ∞ (coeff ε b) :=
  contDiff_const.sub ((contDiff_const.sub
    (f_smooth.comp (contDiff_const.sub contDiff_id))).mul (χ_smooth hε hb))

theorem forms_smooth (ha : 0 < a) (G : Gluing a p) (hε : 0 < ε) (hb : 0 < b) :
    ContDiff ℝ ∞ (fun z : Mix.Args => forms G ε b z.1 z.2.1 z.2.2) := by
  have hK : ContDiff ℝ ∞ (fun r : ℝ × X × X => alpha a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_alpha ha)
  have hJ : ContDiff ℝ ∞ (fun r : ℝ × X × X => beta a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_beta ha)
  have ho : ContDiff ℝ ∞ (fun r : ℝ × X × X => omega a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_omega ha)
  have hL := (contDiff_infty.mpr G.leftSmooth).fderiv_right (m:=∞) (by simp)
  have hR := (contDiff_infty.mpr G.rightSmooth).fderiv_right (m:=∞) (by simp)
  have hP := contDiff_infty.mpr G.mapSmooth
  have hD := hP.fderiv_right (m:=∞) (by simp)
  have f := f_smooth
  have g := coeff_smooth hε hb
  have h := ramp_smooth
  have k := hK.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have j := hJ.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have i := ho.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  simp only [Function.comp_def] at k j i
  simp only [forms_apply,vert]
  fun_prop

end Twisted.Metric10

/-! The metric in all four affine charts. At the poles the latitude
    stretch contributes a rank one term to the tangent block. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology End8
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label}

def latitude (a p : ℝ) (x : X) :=
  2*(p^2*quotient a (1-Glide.z x^2)) + (p^2*quotient a (1-Glide.z x^2))^2*(1-Glide.z x^2)

def baseZ (c : Chart) (x : X) : X →ₗ[ℝ] ℝ where
  toFun v := axisPair (Core.sectionValue c x) ⬝ᵥ Core.horizontal c x v
  map_add' u v := by
    have h : Core.horizontal c x (u+v) = Core.horizontal c x u + Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> poly_close
    rw [h,dotProduct_add]
  map_smul' r v := by
    have h : Core.horizontal c x (r • v) = r • Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> poly_close
    rw [h,dotProduct_smul]; rfl

def stretchTerm (a p : ℝ) (c : Chart) (x v : X) :=
  latitude a p (Core.sectionValue c x) * (baseZ c x v)^2

def core (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  RoundAtlas.extended c x i j +
  latitude a p (Core.sectionValue c x) * (baseZ c x (Atlas.e i) * baseZ c x (Atlas.e j))

def metric (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ) : Atlas.Tensor :=
  fun c x => if Atlas.w x = 0 then core a p c x else Mix.pullback A (forms G ε b) c x

theorem eval_regular (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (u v : X) :
    Atlas.eval (metric G A ε b) c x u v = forms G ε b (inverseMap A c x)
      (fderiv ℝ (inverseMap A c) x u) (fderiv ℝ (inverseMap A c) x v) := by
  rw [← Mix.eval_pullback A _ c hw]
  simp only [Atlas.eval,metric,if_neg hw]

theorem eval_core (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    Atlas.eval (metric G A ε b) c x v v =
      Atlas.eval RoundAtlas.extended c x v v + stretchTerm a p c x v := by
  have he : (∑ i, v i • Atlas.e i) = v := by funext j; simp [Finset.sum_apply,Atlas.e]
  simp only [Atlas.eval,metric,if_pos hw,core,add_mul,Finset.sum_add_distrib]
  congr 1
  unfold stretchTerm
  conv_rhs => rw [← he]
  simp only [sq,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  poly_close

theorem stretch_nonneg (a p : ℝ) (c : Chart) (x v : X) : 0 ≤ stretchTerm a p c x v := by
  have hu : 1 - Glide.z (Core.sectionValue c x)^2 = Glide.W (Core.sectionValue c x) :=
    one_sub_z (Core.sectionLabel c x)
  have hc : 0 ≤ cap a (Glide.W (Core.sectionValue c x)) := Real.smoothTransition.nonneg _
  have hw : 0 ≤ Glide.W (Core.sectionValue c x) := by unfold Glide.W; positivity
  rw [stretchTerm,latitude,hu,quotient]
  positivity

theorem symmetric (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (x : X) (i j : I4) :
    metric G A ε b c x i j = metric G A ε b c x j i := by
  by_cases hw : Atlas.w x = 0
  · simp only [metric,if_pos hw,core,RoundAtlas.symmetric c x i j,
      mul_comm (baseZ c x (Atlas.e i))]
  · simp only [metric,if_neg hw,Mix.pullback]
    exact forms_symm G ε b _ _ _

theorem regular_smooth (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (i j : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun y => metric G A ε b c y i j) x := by
  have hh := Mix.regular_pullback (F:=forms G ε b) hi (fun m =>
    (contDiff_infty.mp (forms_smooth ha G hε hb) m).contDiffOn) c hw i j n
  apply hh.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  simp [metric,hy]

variable (ha : 0 < a) (G : Gluing a p) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => Glide.cylinder ha p hf hi

theorem read (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u v : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) u v =
      forms G ε b (t,q.val) (Glide.pull A t q u) (Glide.pull A t q v) := by
  have h := Glide.angular ha p hf hi
  have hw : Atlas.w ((Cyl).point t q) ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  rw [eval_regular G A ε b _ hw,h.inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem T_dual (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) u =
      (Glide.pull A t q u).1 := by rw [read ha G hf hi ε b ht q,readT ha p hf hi ht q,forms_T]

theorem X_dual (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (u : X) :
    Atlas.eval (metric G A ε b) ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).X t q) u =
      alpha a p q.val (Glide.pull A t q u).2 := by
  rw [read ha G hf hi ε b ht q,readX ha p hf hi ht q,forms_X ha]

end Twisted.Metric10

/-! The first integral changes only the spin angle. The distorted base
    norm and the correction to its connection descend through that change. -/
namespace Twisted.Metric10
open Atlas Hopf Glide Filter Topology End8
open Pole (Pair)
variable {a p ε b : ℝ}

def area (u v : Pair) : ℝ := u 0*v 1 - u 1*v 0

theorem area_rotate (s : ℝ) (u v : Pair) :
    area (Pole.rotate s u) (Pole.rotate s v) = area u v := by
  calc
    _ = (Real.sin s ^ 2 + Real.cos s ^ 2)*area u v := by
      simp [area,Pole.rotate,-Real.sin_sq_add_cos_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

def addSpin (a p : ℝ) (x : X) (v : Pair) :=
  p^2 * quotient a (1-Glide.z x^2) * Glide.z x / (1+p^2*cap a (1-Glide.z x^2)) *
    area (axisPair x) v

theorem spin_rotate (a p θ : ℝ) (x : X) (v : Pair) :
    addSpin a p (rotateI θ x) (Pole.rotate (-(2*θ)) v) = addSpin a p x v := by
  rw [addSpin,z_I,axis_I,area_rotate]; rfl

theorem spin_vert (a p : ℝ) (q : Label) (v : X) (l : X → ℝ) :
    vert a p l q.val v =
    -σ₁ q.val v + addSpin a p q.val (Core.tangent q.val v) + fderiv ℝ l q.val v := by
  rw [vert,addSpin,one_sub_z,omega]
  simp [σ₁,area,Core.tangent,axisPair,Coframe.i,Coframe.j,Coframe.k,dotProduct,
    Fin.sum_univ_succ,σ₂,σ₃,Gauge9.generatorJ]
  poly_close

theorem warp_norm (a p : ℝ) (q : Label) (v : Pair) :
    warp a p q.val v ⬝ᵥ warp a p q.val v = v ⬝ᵥ v +
    latitude a p q.val * (axisPair q.val ⬝ᵥ v)^2 := by
  rw [warp,latitude,one_sub_z]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm v (axisPair q.val)]
  have he : axisPair q.val ⬝ᵥ axisPair q.val = Glide.W q.val := by
    simp [axisPair,dotProduct,Fin.sum_univ_succ,Glide.W]; poly_close
  rw [he]; poly_close

def rotD (θ k : ℝ) (x v : X) :=
  Real.cos θ • v + (-Real.sin θ*k) • x +
    (Real.sin θ • generatorI v + (Real.cos θ*k) • generatorI x)

theorem rotD_path {f : ℝ → X} {v : X} (h : HasDerivAt f v 0)
    {θ : ℝ → ℝ} {k : ℝ} (hθ : HasDerivAt θ k 0) :
    HasDerivAt (fun t => rotateI (θ t) (f t)) (rotD (θ 0) k (f 0) v) 0 := by
  have hh := hasDerivAt_pi.mp h
  have hg : HasDerivAt (fun r => generatorI (f r)) (generatorI v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hh 1).neg
    · exact hh 0
    · exact hh 3
    · exact (hh 2).neg
  apply ((hθ.cos.fun_smul h).fun_add (hθ.sin.fun_smul hg)).congr_deriv
  simp [rotD,neg_mul]

theorem rotD_base (θ k : ℝ) (x v : X) :
    Core.tangent (rotateI θ x) (rotD θ k x v) =
      Pole.rotate (-(2*θ)) (Core.tangent x v) := by
  rw [← tangent_rotateI]
  funext i
  fin_cases i <;> simp [rotD,Core.tangent,rotateI,σ₂,σ₃] <;> poly_close

theorem rotD_spin (θ k : ℝ) (q : Label) (v : X) :
    σ₁ (rotateI θ q.val) (rotD θ k q.val v) = σ₁ q.val v + k := by
  calc
    _ = (Real.sin θ^2 + Real.cos θ^2) * (σ₁ q.val v + k*σ₀ q.val q.val) := by
      simp [rotD,rotateI,σ₁,σ₀,-Real.sin_sq_add_cos_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,σ₀_unit]; poly_close

theorem shifted_form (a p : ℝ) (l : X → ℝ) (q : Label) (v : X)
    (hv : q.val ⬝ᵥ v = 0) :
    let θ := -l q.val
    let y := rotateI θ q.val
    let u := rotD θ (-(fderiv ℝ l q.val v)) q.val v
    warp a p y (Core.tangent y u) =
      Pole.rotate (-(2*θ)) ![alpha a p q.val v,beta a p q.val v] ∧
    vert a p l q.val v = -σ₁ y u + addSpin a p y (Core.tangent y u) := by
  dsimp only
  rw [rotD_base,warp_frame,warp_tangent _ _ _ _ hv,spin_vert,spin_rotate,rotD_spin]
  exact ⟨rfl,by ring⟩

theorem warped_inj (a p : ℝ) (q : Label) (v : Pair) (hv : warp a p q.val v = 0) : v = 0 := by
  have h := warp_norm a p q v
  rw [hv,zero_dotProduct] at h
  have hu : 0 ≤ latitude a p q.val := by
    have hc : 0 ≤ cap a (Glide.W q.val) := Real.smoothTransition.nonneg _
    have hw : 0 ≤ Glide.W q.val := by unfold Glide.W; positivity
    rw [latitude,one_sub_z,quotient]; positivity
  have h' := mul_nonneg hu (sq_nonneg (axisPair q.val ⬝ᵥ v))
  have hd : v ⬝ᵥ v ≤ 0 := by linarith only [h,h']
  simp [dotProduct,Fin.sum_univ_succ] at hd
  funext i
  fin_cases i <;> simp <;> nlinarith only [hd,sq_nonneg (v 0),sq_nonneg (v 1)]

end Twisted.Metric10

/-! Path lifting at both spin ends, including the inverse of the
    normal rotation. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
variable {a p : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

def Strict (G : Gluing a p) : Prop := ∀ (s : ℝ → Label) (v : X),
    HasDerivAt (fun t => (s t).val) v 0 →
    alpha a p (G.Q (s 0)).val (fderiv ℝ G.R (s 0).val v) = alpha a p (s 0).val v

theorem Q_path (G : Gluing a p) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (G.Q (s t)).val) (fderiv ℝ G.R (s 0).val v) 0 := by
  have hh := ((G.mapSmooth 1).differentiable (by simp) (s 0).val).hasFDerivAt.comp_hasDerivAt 0 hs
  simpa only [Function.comp_def,G.restrict] using hh

theorem plan_strict {n : ℕ} {u ρ C : ℝ} {p : Schedule.Choice}
    (x : Schedule.Spin.Plan n u ρ C p) {s : ℝ} (hs : |s| < 1) :
    Strict (x.tiltData hs) := by
  intro γ v h
  have hh := Q_path (x.tiltData hs) h
  change HasDerivAt (fun r => (x.glue 2 (γ r)).val) _ 0 at hh
  obtain ⟨w,hw,he⟩ := x.strict_shift (γ:=γ) (1/x.L) (Real.pi/4) h
  have hv : HasDerivAt (fun r => (x.glue 2 (γ r)).val) w 0 := by
    simp only [x.glue_right (t:=2) le_rfl]
    exact hw
  change alpha (u^2) (Glide.amplitude n) (x.glue 2 (γ 0)).val (fderiv ℝ (x.tiltData hs).R (γ 0).val v) = _
  rw [hh.unique hv,x.glue_right le_rfl]
  exact he

def Q (G : Gluing a p) (j : Bool) (q : Label) := if j then G.Q q else q
def l (G : Gluing a p) (j : Bool) : X → ℝ := if j then G.r else G.l
def dQ (G : Gluing a p) (j : Bool) (q : Label) (v : X) :=
  if j then fderiv ℝ G.R q.val v else v

def time₀ (j : Bool) : ℝ := if j then Real.pi-1/4 else 1/4
def shift (G : Gluing a p) (j : Bool) (q : Label) := -l G j (Q G j q).val
def pushV (G : Gluing a p) (j : Bool) (q : Label) (v : X) :=
  rotD (shift G j q) (-(fderiv ℝ (l G j) (Q G j q).val (dQ G j q v)))
    (Q G j q).val (dQ G j q v)
def undo (A : ℝ → Label ≃ Label) (j : Bool) :=
  labelExt (fun t => (A t).symm) (time₀ j)
def angle (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (x : X) :=
  if j then -G.r (G.R (undo A j x)) else -G.l (undo A j x)

theorem time₀_reg (j : Bool) : regular (time₀ j) := by
  unfold time₀
  split <;> constructor <;> linarith [Real.pi_gt_three]

theorem turn_at (he : Ends A G) (j : Bool) (q : Label) :
    A (time₀ j) q = spinI (shift G j q) (Q G j q) := by
  cases j
  · exact he.left _ (time₀_reg false) (by norm_num [time₀]) q
  · exact he.right _ (time₀_reg true) (by simp [time₀]; norm_num) q

theorem undo_smooth (hi : SmoothInverse A) (j : Bool) :
    ContDiff ℝ ∞ (undo A j) :=
  contDiff_infty.mpr (labelExt_smooth (A:=fun t => (A t).symm) hi (time₀_reg j))

theorem undo_eq (A : ℝ → Label ≃ Label) (j : Bool) (q : Label) :
    undo A j (A (time₀ j) q).val = q.val := by rw [undo,labelExt_eq,Equiv.symm_apply_apply]

theorem angle_smooth (G : Gluing a p) (hi : SmoothInverse A) (j : Bool) :
    ContDiff ℝ ∞ (angle G A j) := by
  cases j
  · exact ((contDiff_infty.mpr G.leftSmooth).comp (undo_smooth hi false)).neg
  · exact ((contDiff_infty.mpr G.rightSmooth).comp
      ((contDiff_infty.mpr G.mapSmooth).comp (undo_smooth hi true))).neg

theorem angle_eq (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (q : Label) :
    angle G A j (A (time₀ j) q).val = shift G j q := by
  simp only [angle,undo_eq,G.restrict,shift,Q,l]
  split <;> rfl

theorem path_tangent {s : ℝ → Label} {v : X} (hs : HasDerivAt (fun t => (s t).val) v 0) :
    (s 0).val ⬝ᵥ v = 0 := by
  have h := σ₀_tangent hs (Eventually.of_forall fun r => σ₀_unit (s r))
  simpa [σ₀,dotProduct,Fin.sum_univ_succ,add_assoc] using h

theorem dQ_path (G : Gluing a p) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (Q G j (s t)).val) (dQ G j (s 0) v) 0 := by
  cases j
  · exact hs
  · exact Q_path G hs

theorem push_path (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (A (time₀ j) (s t)).val) (pushV G j (s 0) v) 0 := by
  have h := dQ_path G j hs
  have hh : ContDiff ℝ 1 (l G j) := by
    cases j
    · exact G.leftSmooth 1
    · exact G.rightSmooth 1
  have hd := (hh.differentiable le_rfl (Q G j (s 0)).val).hasFDerivAt.comp_hasDerivAt 0 h
  apply (rotD_path h hd.neg).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg Subtype.val (turn_at he j (s t))

theorem push_inj (hi : SmoothInverse A) (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) (hz : pushV G j (s 0) v = 0) :
    v = 0 := by
  have ht := push_path he j hs
  rw [hz] at ht
  have hd := ((undo_smooth hi j).differentiable (by simp)
    (A (time₀ j) (s 0)).val).hasFDerivAt.comp_hasDerivAt 0 ht
  simp only [map_zero,Function.comp_def,undo_eq] at hd
  exact hs.unique hd

theorem read_path (hi : SmoothInverse A) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    ∃ s : ℝ → Label, s 0 = inverseLabel A c x hw ∧
      HasDerivAt (fun t => (s t).val) (fderiv ℝ (inverseMap A c) x v).2 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∃ h : Atlas.w (x + t • v) ≠ 0, s t = inverseLabel A c (x+t • v) h := by
  let γ : ℝ → X := fun t => x + t • v
  let s := fun t => if h : Atlas.w (γ t) ≠ 0 then inverseLabel A c (γ t) h else inverseLabel A c x hw
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he := hγ.continuousAt.eventually (w_smooth.continuous.continuousAt.eventually_ne
    (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw))
  refine ⟨s,by simp [s,h0],?_,?_⟩
  · have h := ((inverseMap_smooth hi c (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw)).differentiableAt
      (by simp)).hasFDerivAt.snd.comp_hasDerivAt 0 hγ
    rw [h0] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp [s,ht,inverseMap_eq A c ht]
  · filter_upwards [he] with t ht
    exact ⟨ht,dif_pos ht⟩
end Twisted.Metric10

/-! Instantiation of the background record for the untilted reference
flow, using a smooth interpolation between the two orbit formulas. -/

namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped Topology ComplexConjugate
local notation "E" => Atlas.X

open Background (Components fSquared squared orbit flatten defect)
open FamCollar (left right χ)
open PolarCalculation (reflected)
open First9 (readFrame)
variable {ε a t : ℝ}

theorem right_squared (ε a : ℝ) (ht : regular t) :
    1 - defect t * flatten Profile.psi ε a t = right ε a t ^ 2 := by
  change _ = Real.sqrt (RadialBlock.collar (χ ε a) t) ^ 2
  rw [Real.sq_sqrt (FamCollar.positive_square ε a ht).le,
    RadialBlock.collar,χ,Profile.extend_pos _ _ _ ht.1,
    RadialBlock.deficit_eq,defect,fSquared,sub_sub_cancel]

theorem fSquared_eq (ht : regular t) : fSquared t = Gauge9.f₁sq t :=
  (PolarCalculation.f₁_orbit ht).symm.trans (PolarCalculation.f₁_sq ht)

end Twisted.RoundAtlas

/-! Positive definiteness of the two deformed orbit forms and of
    the interpolation, proved directly on chart vectors. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem push_forms (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    let q := Q G j (s 0)
    let w := dQ G j (s 0) v
    let y := (A (time₀ j) (s 0)).val
    let u := pushV G j (s 0) v
    warp a p y (Core.tangent y u) =
      Pole.rotate (-(2*shift G j (s 0))) ![alpha a p q.val w,beta a p q.val w] ∧
    vert a p (l G j) q.val w = -σ₁ y u + addSpin a p y (Core.tangent y u) := by
  dsimp only
  rw [turn_at he]
  exact shifted_form a p (l G j) (Q G j (s 0)) (dQ G j (s 0) v)
    (path_tangent (s:=fun t => Q G j (s t)) (dQ_path G j hs))

theorem forms_sep (hi : SmoothInverse A) (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0)
    (hK : alpha a p (Q G j (s 0)).val (dQ G j (s 0) v) = 0)
    (hJ : beta a p (Q G j (s 0)).val (dQ G j (s 0) v) = 0)
    (hI : vert a p (l G j) (Q G j (s 0)).val (dQ G j (s 0) v) = 0) : v = 0 := by
  obtain ⟨h₁,h₂⟩ := push_forms he j hs
  rw [hK,hJ] at h₁
  let q := A (time₀ j) (s 0)
  let u := pushV G j (s 0) v
  have hh : Core.tangent q.val u = 0 :=
    warped_inj a p q _ (h₁.trans (by funext i; fin_cases i <;> simp [Pole.rotate]))
  have h2 : σ₂ q.val u = 0 := congrFun hh 1
  have h3 : σ₃ q.val u = 0 := congrFun hh 0
  have h1 : σ₁ q.val u = 0 := by
    rw [hI,show Core.tangent (A (time₀ j) (s 0)).val _ = 0 from hh] at h₂
    simpa [addSpin,area,eq_comm,q,u] using h₂
  have h0 : σ₀ q.val u = 0 :=
    σ₀_tangent (push_path he j hs) (Eventually.of_forall fun _ => σ₀_unit _)
  have hn := σ_norm q.val u
  rw [h0,h1,h2,h3,σ₀_unit] at hn
  apply push_inj hi he j hs
  change u = 0
  unfold σ₀ at hn
  funext i
  fin_cases i <;> simp <;> nlinarith only [hn,sq_nonneg (u 0),sq_nonneg (u 1),
    sq_nonneg (u 2),sq_nonneg (u 3)]

theorem coeff_pos (ε b : ℝ) {t : ℝ} (ht : regular t) :
    0 < coeff ε b t := by
  rw [coeff,FamCollar.χ,Profile.extend_pos _ _ _ ht.1,RoundAtlas.right_squared ε b ht]
  change 0 < Real.sqrt (RadialBlock.collar _ _) ^ 2
  exact sq_pos_of_pos (Real.sqrt_pos.mpr (FamCollar.positive_square ε b ht))

def energy (a p ε b t : ℝ) (l : X → ℝ) (q : Label) (v : Params) :=
  v.1^2 + alpha a p q.val v.2^2 + coeff ε b t * beta a p q.val v.2^2 +
    fSquared t * vert a p l q.val v.2^2

theorem energy_pos (hi : SmoothInverse A) (he : Ends A G) (ε b : ℝ)
    (j : Bool) {s : ℝ → Label} {v : Params}
    (hs : HasDerivAt (fun t => (s t).val) v.2 0)
    {t : ℝ} (ht : regular t) (hv : v ≠ 0) :
    0 < energy a p ε b t (l G j) (Q G j (s 0)) (v.1,dQ G j (s 0) v.2) := by
  have hf : 0 < fSquared t := by rw [RoundAtlas.fSquared_eq ht]; exact Gauge9.f₁sq_pos ht
  have hc := coeff_pos ε b ht
  let w := dQ G j (s 0) v.2
  let q := Q G j (s 0)
  by_contra! h
  apply hv
  dsimp only [energy] at h
  have hk := sq_nonneg (alpha a p q.val w)
  have hx := sq_nonneg v.1
  have hj := mul_nonneg hc.le (sq_nonneg (beta a p q.val w))
  have hu := mul_nonneg hf.le (sq_nonneg (vert a p (l G j) q.val w))
  have heq : v.1 = 0 := by nlinarith only [h,hk,hx,hj,hu]
  refine Prod.ext heq (forms_sep hi he j hs ?_ ?_ ?_)
  · nlinarith only [h,hk,hx,hj,hu]
  · by_contra hh
    have hpos := mul_pos hc (sq_pos_of_ne_zero hh)
    linarith only [h,hk,hx,hpos,hu]
  · by_contra hh
    have hpos := mul_pos hf (sq_pos_of_ne_zero hh)
    linarith only [h,hk,hx,hj,hpos]

theorem split (hg : Strict G) (ε b t : ℝ)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    forms G ε b (t,(s 0).val) v v =
    (1-ramp t) * energy a p ε b t G.l (s 0) v +
      ramp t * energy a p ε b (Real.pi-t) G.r (G.Q (s 0)) (v.1,fderiv ℝ G.R (s 0).val v.2) := by
  simp only [forms_apply,energy,G.restrict,hg s _ hs]
  poly_close

theorem forms_pos (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G) (ε b : ℝ)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0)
    {t : ℝ} (ht : regular t) (hv : v ≠ 0) :
    0 < forms G ε b (t,(s 0).val) v v := by
  rw [split hg ε b t hs]
  have hl := energy_pos hi he ε b false hs ht hv
  have hr := energy_pos hi he ε b true hs (Gauge9.reflected_regular ht) hv
  have h0 : 0 ≤ ramp t := Real.smoothTransition.nonneg _
  have h1 : ramp t ≤ 1 := Real.smoothTransition.le_one _
  rcases h0.eq_or_lt with h|h
  · rw [← h,sub_zero,zero_mul,add_zero,one_mul]
    exact hl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hl.le) (mul_pos h hr)

theorem definite (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
    (he : Ends A G) (hg : Strict G) (ε b : ℝ)
    (c : Chart) (x v : X) (hv : v ≠ 0) :
    0 < eval (metric G A ε b) c x v v := by
  by_cases hw : Atlas.w x = 0
  · rw [eval_core G A ε b c hw]
    exact add_pos_of_pos_of_nonneg (RoundAtlas.definite c x v hv) (stretch_nonneg _ _ _ _ _)
  rw [eval_regular G A ε b c hw,inverseMap_eq A c hw]
  obtain ⟨s,hs,hv',_⟩ := read_path hi c hw v
  rw [← hs]
  apply forms_pos hi he hg ε b (s:=s) hv' (time_regular c hw)
  intro hh
  apply hv
  apply (Glide.angular ha p hf hi).inverseMap_fderiv_injective hf hi c hw
  rw [hh,map_zero]

end Twisted.Metric10

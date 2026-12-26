import StepCommute

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# First-order metric data on the shrinking collar

Extract the positive square roots after removing the vanishing factor.
The combination defining λ₃ is reduced to a continuous quotient before
estimating the five remainders on a common interval.
-/

namespace Twisted.Factor9
open Gauge9 PolarCalculation Filter Topology

private theorem sqrt_factor {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ∃ r : ℝ → ℝ, ContDiffAt ℝ ∞ r 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sqrt (1+t^2*h t) = 1+t^2*r t := by
  have hc : ContDiffAt ℝ ∞ (fun t => 1+t^2*h t) 0 := by fun_prop
  have hs := hc.sqrt (by norm_num)
  refine ⟨fun t => h t / (Real.sqrt (1+t^2*h t)+1),
    hh.div (hs.add contDiffAt_const) (by norm_num),?_⟩
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t^2*h t :=
    hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
  have hn := Real.sqrt_nonneg (1+t^2*h t)
  field_simp
  nlinarith only [Real.sq_sqrt ht.le]

theorem f₁_factor : ∃ l : ℝ → ℝ, ContDiffAt ℝ ∞ l 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁ t = t*(1+t^2*l t) := by
  obtain ⟨L,hL,he⟩ := f₁sq_factor
  obtain ⟨l,hl,hf⟩ := sqrt_factor hL
  refine ⟨l,hl,?_⟩
  filter_upwards [near_regular,he,hf] with t ht he' hf'
  change Real.sqrt (f₁sq t) = _
  rw [he',show t^2 + t^4*L t = t^2*(1+t^2*L t) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.1.le,hf']

theorem f₂_factor : ∃ m : ℝ → ℝ, ContDiffAt ℝ ∞ m 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂ t = 1+t^2*m t := by
  obtain ⟨M,hM,he⟩ := f₂sq_factor
  obtain ⟨m,hm,hf⟩ := sqrt_factor
    (show ContDiffAt ℝ ∞ (fun t : ℝ => t^2*M t) 0 by fun_prop)
  refine ⟨m,hm,?_⟩
  filter_upwards [he,hf] with t he' hf'
  change Real.sqrt (f₂sq t) = _
  rw [he',show t^4*M t = t^2*(t^2*M t) by ring,hf']

private theorem diff_near {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt h (deriv h t) t := by
  have he := (hh.of_le (m:=1) (by norm_num)).eventually (by norm_num)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht using
    (ht.differentiableAt le_rfl).hasDerivAt

private theorem continuous_deriv {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) :
    ContinuousAt (deriv h) 0 := by
  exact ((hh.fderiv_right (m:=0) (by norm_num)).clm_apply
    (contDiffAt_const (c:=(1:ℝ)))).continuousAt

private theorem to_interior {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), p t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝 t, p u := by
  filter_upwards [near_regular,eventually_eventually_nhdsWithin.mpr hp] with t ht he
  rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht.1)] at he

theorem f₁_jet : ∃ l l' : ℝ → ℝ, ContDiffAt ℝ ∞ l 0 ∧ ContinuousAt l' 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₁ t = t*(1+t^2*l t) ∧ deriv f₁ t = 1+t^2*l' t := by
  obtain ⟨l,hl,he⟩ := f₁_factor
  refine ⟨l,fun t => 3*l t + t*deriv l t,hl,?_,?_⟩
  · exact (continuousAt_const.mul hl.continuousAt).add
      (continuousAt_id.mul (continuous_deriv hl))
  filter_upwards [he,to_interior he,diff_near hl] with t ht hne hd
  refine ⟨ht,?_⟩
  have hi := hasDerivAt_id' t
  have h := hi.fun_mul ((((hi.fun_pow 2).fun_mul hd)).const_add 1)
  rw [(h.congr_of_eventuallyEq hne).deriv]
  poly_close

theorem f₂_jet : ∃ m m' : ℝ → ℝ, ContDiffAt ℝ ∞ m 0 ∧ ContinuousAt m' 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f₂ t = 1+t^2*m t ∧ deriv f₂ t = t*m' t := by
  obtain ⟨m,hm,he⟩ := f₂_factor
  refine ⟨m,fun t => 2*m t + t*deriv m t,hm,?_,?_⟩
  · exact (continuousAt_const.mul hm.continuousAt).add
      (continuousAt_id.mul (continuous_deriv hm))
  filter_upwards [he,to_interior he,diff_near hm] with t ht hne hd
  refine ⟨ht,?_⟩
  have hi := hasDerivAt_id' t
  have h := ((hi.fun_pow 2).fun_mul hd).const_add 1
  rw [(h.congr_of_eventuallyEq hne).deriv]
  poly_close

theorem lam₃_factor : ∃ n : ℝ → ℝ, ContDiffAt ℝ ∞ n 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), lam₃ t = t*n t := by
  obtain ⟨l,hl,h₁⟩ := f₁_factor
  obtain ⟨m,hm,h₂⟩ := f₂_factor
  refine ⟨fun t => ((1+t^2*l t)^2 + 2*m t + t^2*(m t)^2) /
    ((1+t^2*l t)*(1+t^2*m t)),?_,?_⟩
  · fun_prop (disch := norm_num)
  filter_upwards [near_regular,h₁,h₂] with t ht he₁ he₂
  have ht' := ht.1
  have h₁' : 0 < 1+t^2*l t := by
    have hpos := f₁_pos ht
    rw [he₁] at hpos
    exact pos_of_mul_pos_right hpos ht'.le
  have h₂' : 0 < 1+t^2*m t := he₂ ▸ f₂_pos ht
  unfold lam₃ d₁ d₂ d₃
  rw [he₁,he₂]
  field_simp
  poly_close

/-- A single bound for all five metric remainders on one punctured collar. -/
theorem metricJet : ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
    ∀ t, 0 < t → t < ε → PolarCalculation.MetricJet D t := by
  obtain ⟨l,l',hl,hl',h₁⟩ := f₁_jet
  obtain ⟨m,m',hm,hm',h₂⟩ := f₂_jet
  obtain ⟨n,hn,h₃⟩ := lam₃_factor
  let b := fun t => max |l t| (max |l' t| (max |m t| (max |m' t| |n t|)))
  have hc : ContinuousAt b 0 := hl.continuousAt.abs.max
    (hl'.abs.max (hm.continuousAt.abs.max (hm'.abs.max hn.continuousAt.abs)))
  let D := b 0 + 1
  have hd : b 0 < D := lt_add_one _
  have hpos : 0 < D := lt_of_le_of_lt ((abs_nonneg (l 0)).trans
    (le_max_left _ _)) hd
  have hbound := hc.eventually (gt_mem_nhds hd)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), MetricJet D t := by
    filter_upwards [h₁,h₂,h₃,hbound.filter_mono nhdsWithin_le_nhds]
      with t he₁ he₂ he₃ hb
    refine ⟨l t,l' t,m t,m' t,n t,he₁.1,he₁.2,he₂.1,he₂.2,he₃,?_⟩
    simpa only [b,max_le_iff] using hb.le
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨D,ε,hpos,hε,fun _ h₀ ht => h ⟨h₀,ht⟩⟩

end Twisted.Factor9

/-! A single width controls the changing cutoff derivatives in both blocks. -/

namespace Twisted.Rescale9
open Filter Topology Set First9 PolarCalculation

theorem Fits.small {U V : Family} (h : Fits U V) : Small U V := by
  obtain ⟨a,b,k,F,G,ha,hb,hF,hG,heq⟩ := h
  obtain ⟨h₀,hh₀,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp heq
  obtain ⟨da,hda,hA⟩ := circle ha k
  obtain ⟨db,hdb,hB⟩ := circle hb k
  obtain ⟨df,ef,hdf,hef,hf⟩ := bound hF
  obtain ⟨dg,eg,hdg,heg,hg⟩ := bound hG
  obtain ⟨dm,em,hdm,hem,hm⟩ := Factor9.metricJet
  let D := da+db+df+dg+dm
  obtain ⟨ε,C,he,hC,hcost⟩ := matched_bound D
  let ε₀ := min h₀ (min ef (min eg (min em (min ε (1/4)))))
  refine ⟨C,ε₀/3,hC,by unfold ε₀; apply div_pos _ (by norm_num); simp only [lt_min_iff]; exact ⟨hh₀,hef,heg,hem,he,by norm_num⟩,?_⟩
  intro δ hδ hd q σ hσ t ht ht'
  have ht0 : t < ε₀ := by linarith
  obtain ⟨h0,htf,htg,htm,hte,hts⟩ :
      t < h₀ ∧ t < ef ∧ t < eg ∧ t < em ∧ t < ε ∧ t < 1/4 := by
    simpa only [ε₀,lt_min_iff] using ht0
  have hds : δ < 1/4 := by
    have hr : ε₀ ≤ 1/4 := by unfold ε₀; simp only [min_le_iff]; simp
    linarith
  have hu : ∀ᶠ y in 𝓝 t, ∀ s, U δ q s y = leftW₁ (orbit a k q) (atWidth F δ q) s y := by
    filter_upwards [Ioo_mem_nhds ht h0] with y hy using fun s => (hh hy δ hδ hds q s).1
  have hv : ∀ᶠ y in 𝓝 t, ∀ s, V δ q s y = leftW₂ (orbit b k q) (atWidth G δ q) s y := by
    filter_upwards [Ioo_mem_nhds ht h0] with y hy using fun s => (hh hy δ hδ hds q s).2
  have inside (e : ℝ) (he : t < e) : point δ q σ t ∈ box e :=
    ⟨hσ,⟨ht.le,he.le⟩,⟨div_nonneg ht.le hδ.le,(div_le_iff₀ hδ).mpr ht'⟩,q,rfl⟩
  obtain ⟨hf₁,hf₂⟩ := hf _ (inside ef htf)
  obtain ⟨hg₁,hg₂⟩ := hg _ (inside eg htg)
  rw [spinQ_congr hu hv σ]
  exact hcost σ t _ _ _ _ ⟨ht,by linarith [Real.pi_gt_three]⟩ hte.le
    ((hm t ht htm).mono (by unfold D; linarith))
    (hA D (by unfold D; linarith) q σ hσ) (hB D (by unfold D; linarith) q σ hσ)
    (remainder hf₁ (hf₂.trans (by unfold D; linarith)))
    (remainder hg₁ (hg₂.trans (by unfold D; linarith)))

end Twisted.Rescale9

/-!
# The regular cylinder with interpolated right translation

A product label q at time t is represented in the original Hopf atlas by
q exp(θ(t) k). The radial vector in that atlas is therefore T + θ' K. To
write a tensor in the original atlas one must apply the inverse translation
to its argument and transform the coframe by the differential of that inverse.
-/
namespace Twisted.Relabel

open Kernel9 Atlas Filter
open scoped Topology ContDiff
open Hopf (spin rotate spin_add spin_zero generator σ₀ σ₁ σ₂ σ₃)

def θ (t : ℝ) : ℝ := Real.pi / 4 * Real.smoothTransition (t - 1)

theorem θ_smooth : ContDiff ℝ ∞ θ :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem θ_left {t : ℝ} (ht : t ≤ 1) : θ t = 0 := by
  rw [θ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),mul_zero]

theorem θ_right {t : ℝ} (ht : 2 ≤ t) : θ t = Real.pi/4 := by
  rw [θ,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1),mul_one]

theorem dθ_left {t : ℝ} (ht : t < 1) : deriv θ t = 0 := by
  have h : θ =ᶠ[𝓝 t] fun _ => 0 := (gt_mem_nhds ht).mono fun _ hx => θ_left (le_of_lt hx)
  rw [h.deriv_eq,deriv_const]

theorem dθ_right {t : ℝ} (ht : 2 < t) : deriv θ t = 0 := by
  have h : θ =ᶠ[𝓝 t] fun _ => Real.pi/4 := (lt_mem_nhds ht).mono fun _ hx => θ_right (le_of_lt hx)
  rw [h.deriv_eq,deriv_const]

def shift (t : ℝ) (q : Label) : Label := spin (θ t) q
def unshift (t : ℝ) (q : Label) : Label := spin (-θ t) q

@[simp] theorem unshift_shift (t : ℝ) (q : Label) : unshift t (shift t q) = q := by
  rw [unshift,shift,← spin_add,neg_add_cancel,spin_zero]

@[simp] theorem shift_unshift (t : ℝ) (q : Label) : shift t (unshift t q) = q := by
  rw [shift,unshift,← spin_add,add_neg_cancel,spin_zero]

theorem shear_independent (u v : X) (s : ℝ)
    (h : ∃ i j, u i * v j ≠ u j * v i) :
    ∃ i j, (u + s • v) i * v j ≠ (u + s • v) j * v i := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i,j,fun he => h ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  linear_combination he

def cylinder : Cylinder where
  φ := spin
  chart := fun t q => Hopf.cylinder.chart t (shift t q)
  point := fun t q => Hopf.cylinder.point t (shift t q)
  T := fun t q => Hopf.cylinder.T t (shift t q) + deriv θ t • Hopf.cylinder.X t (shift t q)
  X := fun t q => Hopf.cylinder.X t (shift t q)
  clairaut := roundClairaut
  start := spin_zero
  flow := spin_add
  conserved := Hopf.spin_conserved
  continuousFlow := Hopf.spin_continuous
  smoothFlow := Hopf.cylinder.smoothFlow
  independent := fun t q ht =>
    shear_independent _ _ _ (Hopf.cylinder.independent t (shift t q) ht)

def reindex (f : FieldOnCylinder) : FieldOnCylinder := fun t p => f t (unshift t p)
def rate : FieldOnCylinder := fun t _ => deriv θ t
def C : FieldOnCylinder := fun t _ => Real.cos (2*θ t)
def S : FieldOnCylinder := fun t _ => Real.sin (2*θ t)

/-- Coefficients in the original Hopf atlas. The inverse sends T to T−θ'K,
K to K, I to CI+SJ, and J to −SI+CJ. -/
def pullback (a : Coeffs) : Coeffs where
  tt := reindex a.tt - rate * reindex a.tk - rate * (reindex a.tk - rate * reindex a.kk)
  tk := reindex a.tk - rate * reindex a.kk
  ti := C * (reindex a.ti - rate * reindex a.ki) + S * (reindex a.tj - rate * reindex a.kj)
  tj := C * (reindex a.tj - rate * reindex a.kj) - S * (reindex a.ti - rate * reindex a.ki)
  kk := reindex a.kk
  ki := C * reindex a.ki + S * reindex a.kj
  kj := C * reindex a.kj - S * reindex a.ki
  ii := C * (C * reindex a.ii + S * reindex a.ij) + S * (C * reindex a.ij + S * reindex a.jj)
  ij := C * (C * reindex a.ij + S * reindex a.jj) - S * (C * reindex a.ii + S * reindex a.ij)
  jj := C * (C * reindex a.jj - S * reindex a.ij) - S * (C * reindex a.ij - S * reindex a.ii)

theorem relabel_smooth {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : ℝ × X => (p.1,rotate (φ p.1) p.2)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × X => (φ p.1,p.2)) :=
    (hf.comp contDiff_fst).prodMk contDiff_snd
  have h' : ContDiff ℝ ∞ (fun p : ℝ × X => rotate (φ p.1) p.2) := by
    simpa only [Function.comp_def] using (contDiff_infty.mpr Hopf.rotate_smooth).comp h
  exact contDiff_fst.prodMk h'

theorem shift_smooth : ContDiff ℝ ∞ (fun p : ℝ × X => (p.1,rotate (θ p.1) p.2)) :=
  relabel_smooth θ_smooth

theorem unshift_smooth : ContDiff ℝ ∞ (fun p : ℝ × X => (p.1,rotate (-θ p.1) p.2)) :=
  relabel_smooth (φ := fun t => -θ t) θ_smooth.neg

theorem smooth_rate : SmoothField rate :=
  ⟨fun p => deriv θ p.1, contDiff_infty.mp
    ((contDiff_infty_iff_deriv.mp θ_smooth).2.comp contDiff_fst),fun _ _ => rfl⟩

theorem smooth_C : SmoothField C :=
  ⟨fun p => Real.cos (2*θ p.1),contDiff_infty.mp
    ((contDiff_const.mul (θ_smooth.comp contDiff_fst)).cos),fun _ _ => rfl⟩

theorem smooth_S : SmoothField S :=
  ⟨fun p => Real.sin (2*θ p.1),contDiff_infty.mp
    ((contDiff_const.mul (θ_smooth.comp contDiff_fst)).sin),fun _ _ => rfl⟩

open Hopf (source ρ slope angular radial)

def angularEquiv (t : ℝ) : Label ≃ Label :=
  ⟨shift t, unshift t, unshift_shift t, shift_unshift t⟩

theorem smoothForward : Hopf.AngularCharts.SmoothForward angularEquiv := by
  intro n
  apply (contDiff_infty.mp shift_smooth.snd n).contDiffOn.congr
  intro p hp
  exact Hopf.AngularCharts.onSphere_eq (fun t q => (angularEquiv t q).val) p.1 ⟨p.2,hp.2⟩

theorem smoothInverse : Hopf.AngularCharts.SmoothInverse angularEquiv := by
  intro n
  apply (contDiff_infty.mp unshift_smooth.snd n).contDiffOn.congr
  intro p hp
  exact Hopf.AngularCharts.onSphere_eq (fun t q => ((angularEquiv t).symm q).val) p.1 ⟨p.2,hp.2⟩

/-! ## The full differential of the inverse
The following computation also checks the four off-diagonal signs in
the pullback, which cannot be detected from the flat entries alone. -/

def inverse (x : ℝ × X) : ℝ × X := (x.1,rotate (-θ x.1) x.2)

theorem inverse_fderiv (t : ℝ) (p : Label) (u : ℝ × X) :
    fderiv ℝ inverse (t,p.val) u =
      (u.1,rotate (-θ t) u.2 - (deriv θ t * u.1) • generator (unshift t p).val) := by
  have hf : DifferentiableAt ℝ inverse (t,p.val) :=
    unshift_smooth.differentiable (by simp) _
  have h₁ := (hasDerivAt_id' t).prodMk (hasDerivAt_const t p.val)
  have h₁' := (hasDerivAt_id' t).prodMk
    ((Hopf.spin_hasDerivAt p (-θ t)).scomp t (θ_smooth.differentiable (by simp) t).hasDerivAt.neg)
  have ht : fderiv ℝ inverse (t,p.val) (1,0) =
      (1,(-deriv θ t) • generator (unshift t p).val) := by
    have ha := hf.hasFDerivAt.comp_hasDerivAt t h₁
    exact ha.unique h₁'
  have hp : HasDerivAt (fun s : ℝ => p.val + s • u.2) u.2 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u.2).const_add p.val
  have hq := (hasDerivAt_const (0:ℝ) t).prodMk hp
  have hf' : DifferentiableAt ℝ inverse (t,p.val + (0:ℝ) • u.2) := by simpa using hf
  have hd : fderiv ℝ inverse (t,p.val + (0:ℝ) • u.2) (0,u.2) = (0,rotate (-θ t) u.2) :=
    (hf'.hasFDerivAt.comp_hasDerivAt 0 hq).unique
      ((hasDerivAt_const (0:ℝ) t).prodMk (Hopf.rotate_deriv hp (-θ t)))
  simp only [zero_smul,add_zero] at hd
  have hu : u = u.1 • ((1,0) : ℝ × X) + (0,u.2) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add,map_smul,ht,hd]
  ext <;> simp
  poly_close

theorem σ₁_unshift (t : ℝ) (p : Label) (v : X) :
    σ₁ (unshift t p).val (rotate (-θ t) v) =
      C t p * σ₁ p.val v - S t p * σ₂ p.val v := by
  simp only [σ₁,σ₂,C,S,unshift,spin,rotate,Real.cos_neg,Real.sin_neg,Real.sin_two_mul,
    Real.cos_two_mul', Pi.add_apply,Pi.smul_apply,smul_eq_mul,Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  poly_close

theorem σ₂_unshift (t : ℝ) (p : Label) (v : X) :
    σ₂ (unshift t p).val (rotate (-θ t) v) =
      S t p * σ₁ p.val v + C t p * σ₂ p.val v := by
  simp only [σ₁,σ₂,C,S,unshift,spin,rotate,Real.cos_neg,Real.sin_neg,Real.sin_two_mul,
    Real.cos_two_mul', Pi.add_apply,Pi.smul_apply,smul_eq_mul,Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  poly_close

theorem σ₃_unshift (t : ℝ) (p : Label) (v : X) :
    σ₃ (unshift t p).val (rotate (-θ t) v) = σ₃ p.val v := by
  simp only [σ₃,unshift,spin,rotate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  linear_combination (norm := (simp only [σ₃]; poly_close)) σ₃ p.val v * Real.sin_sq_add_cos_sq (-θ t)

structure Frame where
  dt : ℝ
  k : ℝ
  i : ℝ
  j : ℝ

def frame (p : Label) (u : ℝ × X) : Frame :=
  ⟨u.1,σ₃ p.val u.2,σ₁ p.val u.2,σ₂ p.val u.2⟩

def transform (t : ℝ) (p : Label) (v : Frame) : Frame :=
  ⟨v.dt, v.k - rate t p * v.dt, C t p * v.i - S t p * v.j, S t p * v.i + C t p * v.j⟩

private theorem frame_sub (q : Label) (s : ℝ) (u : ℝ × X) :
    frame q (u.1, u.2 - s • generator q.val) =
      ⟨u.1,σ₃ q.val u.2 - s,σ₁ q.val u.2,σ₂ q.val u.2⟩ := by
  simp only [frame,Frame.mk.injEq,σ₁,σ₂,σ₃,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3,true_and]
  refine ⟨?_,by poly_close,by poly_close⟩
  linear_combination (norm := (simp only [σ₀]; poly_close)) -s * Hopf.σ₀_unit q

theorem inverse_frame (t : ℝ) (p : Label) (u : ℝ × X) :
    frame (unshift t p) (fderiv ℝ inverse (t,p.val) u) = transform t p (frame p u) := by
  rw [inverse_fderiv,frame_sub _ _ (u.1,rotate (-θ t) u.2)]
  simp only [σ₁_unshift,σ₂_unshift,σ₃_unshift]
  rfl

/-- Bilinear evaluation in the four unit quaternion directions. -/
def bilinear (a : Coeffs) (t : ℝ) (p : Label) (x y : Frame) : ℝ :=
  a.tt t p*x.dt*y.dt + (a.tk t p*x.dt*y.k + a.tk t p*x.k*y.dt) +
  (a.ti t p*x.dt*y.i + a.ti t p*x.i*y.dt) + (a.tj t p*x.dt*y.j + a.tj t p*x.j*y.dt) +
  a.kk t p*x.k*y.k + (a.ki t p*x.k*y.i + a.ki t p*x.i*y.k) +
  (a.kj t p*x.k*y.j + a.kj t p*x.j*y.k) + a.ii t p*x.i*y.i +
  (a.ij t p*x.i*y.j + a.ij t p*x.j*y.i) + a.jj t p*x.j*y.j

set_option maxHeartbeats 1000000 in
theorem bilinear_pullback (a : Coeffs) (t : ℝ) (p : Label) (x y : Frame) :
    bilinear (pullback a) t p x y =
      bilinear a t (unshift t p) (transform t p x) (transform t p y) := by
  simp only [bilinear,transform,pullback,reindex,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  poly_close

theorem eval_bilinear (a : Coeffs) (c : Chart) {x : X} (hx : w x ≠ 0) (u v : X) :
    eval a.tensor c x u v = bilinear a (Hopf.time c x) (Hopf.label c x hx)
      (frame (Hopf.label c x hx) (fderiv ℝ (Hopf.ambientCoords c) x u))
      (frame (Hopf.label c x hx) (fderiv ℝ (Hopf.ambientCoords c) x v)) := by
  simp only [Coeffs.tensor,cross,eval_add,eval_pair,value,dif_pos hx,form,LinearMap.coe_mk,
    AddHom.coe_mk,Hopf.chartComponent,Hopf.coframe,neg_neg,bilinear,frame]
  rfl

theorem eval_pullback (a : Coeffs) (c : Chart) {x : X} (hx : w x ≠ 0) (u v : X) :
    let t := Hopf.time c x
    let p := Hopf.label c x hx
    let q := unshift t p
    let L := fderiv ℝ (inverse ∘ Hopf.ambientCoords c) x
    eval (pullback a).tensor c x u v = bilinear a t q (frame q (L u)) (frame q (L v)) := by
  have hf : DifferentiableAt ℝ inverse (Hopf.ambientCoords c x) :=
    unshift_smooth.differentiable (by simp) _
  have hg : DifferentiableAt ℝ (Hopf.ambientCoords c) x :=
    (Hopf.coord_smooth c hx).differentiableAt (by simp)
  dsimp only
  rw [eval_bilinear _ c hx,bilinear_pullback,← inverse_frame,← inverse_frame,
    fderiv_comp x hf hg]
  rfl

/-!
# Regularity of the moving Hopf tensor
The gauge terms may have poles outside the regular open cylinder. Thus we
only use ambient smoothness at regular times for those coefficients.
-/
open Kernel9 Atlas

theorem regular_reindex {f : FieldOnCylinder} (hf : RegularField f) :
    RegularField (reindex f) := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨fun p => F (p.1,Hopf.rotate (-θ p.1) p.2), ?_, fun t p ht => h t (unshift t p) ht⟩
  intro p hp
  exact (hF (p.1,Hopf.rotate (-θ p.1) p.2) hp).comp p unshift_smooth.contDiffAt

theorem pullback_regular {a : Coeffs} (h : a.Regular) : (pullback a).Regular := by
  have htk := regular_reindex h.tk
  have hkk := regular_reindex h.kk
  have hki := regular_reindex h.ki
  have hkj := regular_reindex h.kj
  have hii := regular_reindex h.ii
  have hij := regular_reindex h.ij
  have hjj := regular_reindex h.jj
  have hr := RegularField.of_smooth smooth_rate
  have hc := RegularField.of_smooth smooth_C
  have hs := RegularField.of_smooth smooth_S
  have hk := htk.sub (hr.mul hkk)
  have hi := (regular_reindex h.ti).sub (hr.mul hki)
  have hj := (regular_reindex h.tj).sub (hr.mul hkj)
  have hci := (hc.mul hii).add (hs.mul hij)
  have hcj := (hc.mul hij).add (hs.mul hjj)
  have hsi := (hc.mul hij).sub (hs.mul hii)
  have hsj := (hc.mul hjj).sub (hs.mul hij)
  exact ⟨((regular_reindex h.tt).sub (hr.mul htk)).sub (hr.mul hk), hk,
    (hc.mul hi).add (hs.mul hj), (hc.mul hj).sub (hs.mul hi), hkk,
    (hc.mul hki).add (hs.mul hkj), (hc.mul hkj).sub (hs.mul hki),
    (hc.mul hci).add (hs.mul hcj), (hc.mul hcj).sub (hs.mul hci),
    (hc.mul hsj).sub (hs.mul hsi)⟩

end Twisted.Relabel

namespace Twisted.First9

/-- The first variation on the chart atlas with the right pole relabelled. -/
def h₁ (δ : ℝ) : Atlas.Tensor := (Relabel.pullback (coeffs δ)).tensor

end Twisted.First9

/-! Cartesian extension of the trace-free term at the two poles.

In either affine base patch, set the finite fiber coordinate to one to
obtain a smooth section. The spin phase relates the usual punctured chart
to this section. Its argument need not be chosen continuously. Only its
real and imaginary parts enter the differential calculation. -/
namespace Twisted.End8.Core
open Atlas Hopf Pole Filter
open scoped Topology ComplexConjugate

def base (p : X) : X := pack (z p) 1

theorem base_smooth : ContDiff ℝ ∞ base := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [base, pack, z] <;> fun_prop

private theorem base_nonzero (p : X) : w (base p) ≠ 0 := by simp [base, pack_w]

def sectionLabel (c : Chart) (p : X) : Label :=
  label (c.1,false) (base p) (base_nonzero p)

def sectionValue (c : Chart) (p : X) := (sectionLabel c p).val

def D (c : Chart) (p : X) : ℝ := radius (c.1,false) (base p)

theorem section_smooth (c : Chart) : ContDiff ℝ ∞ (sectionValue c) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (labelValue_smooth (c.1,false) (base_nonzero p)).comp (f := base) p base_smooth.contDiffAt

theorem D_smooth (c : Chart) : ContDiff ℝ ∞ (D c) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (radius_smooth (c.1,false) (base_nonzero p)).comp (f := base) p base_smooth.contDiffAt

theorem D_pos (c : Chart) (p : X) : 0 < D c p :=
  radius_pos _ (base_nonzero p)

theorem D_sq (c : Chart) (p : X) : (D c p)^2 = 1 + Complex.normSq (z p) := by
  rw [D, radius_sq_finite, base, pack_z, pack_w]
  simp

private theorem affine_z (c : Chart) (p : X) : z (affine c p) = z p := by
  cases c with | mk i j => cases j <;> simp [affine, changeFiber, pack_z]

def phase (c : Chart) (p : X) : ℂ := (D c p : ℂ) * w (affine c p) / radius c p

theorem phase_smooth (c : Chart) {p : X} (hw : w p ≠ 0) :
    ContDiffAt ℝ ∞ (phase c) p := by
  have hd := Complex.ofRealCLM.contDiff.comp (D_smooth c)
  have ha := w_smooth.contDiffAt.comp p (affine_smooth c hw)
  have hr : ContDiffAt ℝ ∞ (fun y => (radius c y : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (radius_smooth c hw)
  unfold phase
  simp only [div_eq_mul_inv]
  exact (hd.contDiffAt.mul ha).mul (hr.inv (Complex.ofReal_ne_zero.mpr (radius_pos c hw).ne'))

theorem phase_norm (c : Chart) {p : X} (hw : w p ≠ 0) : ‖phase c p‖ = 1 := by
  have hr := radius_pos c hw
  have hs : ‖phase c p‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, phase, Complex.normSq_div, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq,
      div_eq_iff (sq_pos_of_pos hr).ne', D_sq, radius_sq, affine_z, one_mul]
  nlinarith only [hs,norm_nonneg (phase c p)]

def angle (c : Chart) (p : X) := (phase c p).arg

theorem angle_cos (c : Chart) {p : X} (hw : w p ≠ 0) :
    Real.cos (angle c p) = (phase c p).re := by
  have hn : phase c p ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm c hw]; norm_num)
  rw [angle, Complex.cos_arg hn, phase_norm c hw, div_one]

theorem angle_sin (c : Chart) {p : X} (hw : w p ≠ 0) :
    Real.sin (angle c p) = (phase c p).im := by
  rw [angle, Complex.sin_arg, phase_norm c hw, div_one]

private theorem unspin_mul (a b t : ℂ) :
    unspin (t*a) (t*b) = t.re • unspin a b + t.im • generatorI (unspin a b) := by
  funext i
  fin_cases i <;> simp [unspin, Complex.mul_re, Complex.mul_im] <;> poly_close

private theorem phase_product (c : Chart) (p : X) :
    let y := vector (c.1,false) (base p)
    phase c p * (y.1 / D c p) = (vector c p).1 / radius c p ∧
    phase c p * (y.2 / D c p) = (vector c p).2 / radius c p := by
  have hd : (D c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D_pos c p).ne'
  have he (x : ℂ) :
      phase c p * (x / D c p) = (w (affine c p)*x) / radius c p := by
    unfold phase
    rw [div_mul_div_comm, mul_right_comm _ (w (affine c p)) x]
    field_simp
  dsimp only
  rw [he, he]
  have ha (a : Bool) (x : X) : affine (a,false) x = x := rfl
  simp only [vector, blowdown, ha, affine_z, base, pack_z, pack_w]
  cases c.1 <;> simp [mul_comm]

theorem label_split (c : Chart) (p : X) :
    labelValue c p = (phase c p).re • sectionValue c p +
      (phase c p).im • generatorI (sectionValue c p) := by
  have he := phase_product c p
  change unspin _ _ = _
  rw [← he.1, ← he.2, unspin_mul]
  rfl

theorem label_spin (c : Chart) {p : X} (hw : w p ≠ 0) :
    label c p hw = spinI (angle c p) (sectionLabel c p) := by
  apply Subtype.ext
  change labelValue c p = rotateI (angle c p) (sectionValue c p)
  rw [label_split, rotateI, angle_cos c hw, angle_sin c hw]

/-- Normal coordinate, with the reversed phase of a reciprocal fiber patch. -/
def fiber (c : Chart) (p : X) : ℂ :=
  if c.2 then conj (w p) / D c p else (D c p : ℂ) * w p

theorem fiber_smooth (c : Chart) : ContDiff ℝ ∞ (fiber c) := by
  have hd := Complex.ofRealCLM.contDiff.comp (D_smooth c)
  unfold fiber
  by_cases h : c.2 = true
  · simp only [if_pos h, div_eq_mul_inv]
    exact (Complex.conjCLE.contDiff.comp w_smooth).mul
      (hd.inv fun p => Complex.ofReal_ne_zero.mpr (D_pos c p).ne')
  · simp only [if_neg h]
    exact hd.mul w_smooth

theorem fiber_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    (Real.sqrt (fiberSquare c p) : ℂ) * phase c p = fiber c p := by
  have hr := radius_pos c hw
  have hd : (D c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D_pos c p).ne'
  have hw' : (Complex.normSq (w p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw).ne'
  rcases c with ⟨b,_|_⟩
  · have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [fiberSquare, Bool.false_eq_true, if_false, ← radius_sq_finite b p,
      Real.sqrt_sq hr.le, phase, fiber]
    have ha : affine (b,false) p = p := rfl
    rw [ha]
    field_simp
  · let r := radius (b,true) p
    have he : ((r : ℂ)⁻¹)^2 = (Complex.normSq (w p) : ℂ) / (D (b,true) p : ℂ)^2 := by
      have hh : (r⁻¹)^2 = Complex.normSq (w p) / (D (b,true) p)^2 := by
        rw [D_sq, radius_inv_sq_recip]
      exact_mod_cast hh
    simp only [fiberSquare, if_true, ← radius_inv_sq_recip b p,
      Real.sqrt_sq (inv_nonneg.mpr hr.le), phase, fiber, Complex.ofReal_inv,
      affine, changeFiber, pack_w]
    calc
      _ = (r : ℂ)⁻¹ ^ 2 * (D (b,true) p : ℂ) * (w p)⁻¹ := by unfold r; poly_close
      _ = _ := by
        rw [he, Complex.inv_def (w p), Complex.ofReal_inv]
        field_simp

def normal (c : Chart) (p : X) : Pair :=
  (2 * atanFactor (fiberSquare c p)) • ![(fiber c p).re, -(fiber c p).im]

theorem normal_smooth (c : Chart) : ContDiff ℝ ∞ (normal c) := by
  have hf : ContDiff ℝ ∞ (fun p => (![(fiber c p).re, -(fiber c p).im] : Pair)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (fiber_smooth c)
    · exact (Complex.imCLM.contDiff.comp (fiber_smooth c)).neg
  exact (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp
    (fiberSquare_smooth c))).smul hf

theorem normal_zero (c : Chart) {p : X} (hw : w p = 0) : normal c p = 0 := by
  funext i
  fin_cases i <;> simp [normal, fiber, hw]

theorem normal_eq (c : Chart) {p : X} (hw : w p ≠ 0) :
    normal c p = chartDepth c p • Pole.rotate (angle c p) axis := by
  funext i
  fin_cases i <;> simp [normal, ← fiber_eq c hw, chartDepth, arctan_factor,
    Real.sq_sqrt (fiberSquare_nonneg c p), Pole.rotate, axis, angle_cos c hw, angle_sin c hw]
    <;> poly_close

/-- The tangent coordinates seen by the base tensor. -/
def tangent (q v : X) : Pair := ![σ₃ q v, σ₂ q v]

def horizontal (c : Chart) (p v : X) : Pair :=
  tangent (sectionValue c p) (fderiv ℝ (sectionValue c) p v)

def angular (c : Chart) (p v : X) : Pair :=
  ![(chartComponent c p v).α, (chartComponent c p v).βL]

theorem horizontal_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun p => horizontal c p v) := by
  have hs := section_smooth c
  have hd := (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  have h₁ (i : I4) := (contDiff_apply ℝ ℝ i).comp hs
  have h₂ (i : I4) := (contDiff_apply ℝ ℝ i).comp hd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (((((h₁ 3).neg.mul (h₂ 0)).add ((h₁ 2).mul (h₂ 1))).sub
      ((h₁ 1).mul (h₂ 2))).add ((h₁ 0).mul (h₂ 3)))
  · exact (((((h₁ 2).neg.mul (h₂ 0)).sub ((h₁ 3).mul (h₂ 1))).add
      ((h₁ 0).mul (h₂ 2))).add ((h₁ 1).mul (h₂ 3)))

/-- Derivatives of the real and imaginary parts of the phase drop out:
the two horizontal forms annihilate both the radial and spin-I directions. -/
private theorem tangent_rotate (u : ℝ) (q v : X) (a b : ℝ) :
    tangent (rotateI u q) ((Real.cos u • v + a • q) +
      (Real.sin u • generatorI v + b • generatorI q)) =
    Pole.rotate (-(2*u)) (tangent q v) := by
  funext i
  fin_cases i <;> simp [tangent, Pole.rotate, σ₂, σ₃, rotateI, Real.cos_two_mul',
    Real.sin_two_mul] <;> poly_close

private theorem generator_deriv {s : ℝ → X} {v : X} (h : HasDerivAt s v 0) :
    HasDerivAt (fun t => generatorI (s t)) (generatorI v) 0 := by
  have hv := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hv 1).neg
  · exact hv 0
  · exact hv 3
  · exact (hv 2).neg

private theorem label_derivative (c : Chart) {p : X} (hw : w p ≠ 0) (v : X) :
    let q := sectionValue c p
    let d := fderiv ℝ (sectionValue c) p v
    let z := fderiv ℝ (phase c) p v
    (fderiv ℝ (ambientCoords c) p v).2 =
      ((phase c p).re • d + z.re • q) +
      ((phase c p).im • generatorI d + z.im • generatorI q) := by
  let γ : ℝ → X := fun t => p + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h0 : γ 0 = p := by simp [γ]
  have hn : w (γ 0) ≠ 0 := by rw [h0]; exact hw
  have hs := ((section_smooth c).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt
    0 hγ
  have hd := ((phase_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hA := ((coord_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hl := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 hA
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (hre.smul hs).add (him.smul (generator_deriv hs))
  have he : HasDerivAt (fun t => labelValue c (γ t))
      ((((phase c (γ 0)).re • fderiv ℝ (sectionValue c) (γ 0) v) +
        ((fderiv ℝ (phase c) (γ 0) v).re • sectionValue c (γ 0))) +
       (((phase c (γ 0)).im • generatorI (fderiv ℝ (sectionValue c) (γ 0) v)) +
        ((fderiv ℝ (phase c) (γ 0) v).im • generatorI (sectionValue c (γ 0))))) 0 := by
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t => label_split c (γ t))
  rw [h0] at hl he
  exact hl.unique he

theorem rotate_angular (c : Chart) {p : X} (hw : w p ≠ 0) (v : X) :
    Pole.rotate (2 * angle c p) (angular c p v) = horizontal c p v := by
  have he : angular c p v = Pole.rotate (-(2*angle c p)) (horizontal c p v) := by
    change tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = _
    have hq : labelValue c p = rotateI (angle c p) (sectionValue c p) :=
      congrArg Subtype.val (label_spin c hw)
    dsimp only [horizontal]
    rw [hq, label_derivative c hw v, ← angle_cos c hw, ← angle_sin c hw]
    exact tangent_rotate _ _ _ _ _
  rw [he, Pole.rotate_add, add_neg_cancel, Pole.rotate_zero]

open Kernel9

end Twisted.End8.Core

/-! Exact matching of both transverse entries before cutting off the pole jets.
The remainders are finite sums with scalar polynomial coefficients. -/
namespace Twisted.First9
open Kernel9 Gauge9
open End8 (minus plus Hm Hp)

/-- Coefficient of the cubic error in the quadratically vanishing component. -/
def quadCoeff (t L N O D E W : ℝ) :=
  (N-L+t^2*L*N)*D + 2*(O-1-t^2*(L+O)-t^4*L*O)*E - t*L*W

/-- Coefficient of the cubic error in the linearly vanishing component. -/
def linCoeff (t M N O B H C : ℝ) :=
  (O+t^2*M+t^4*M*O)*B + 2*M*(-1+t^2*N)*H - 2*t*M*C

variable {t L M N O : ℝ}

theorem quad_alg (ht : 0 < t) (h₁ : f₁sq t = t^2+t^4*L)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O)
    {P D E : ℝ} (h : P-D+2*E = 0) (W : ℝ) :
    -(-t*P + f₁sq t * (-G₁ t*D + W) + 2*(1-f₁sq t)*(-G₂ t*E)) =
      t^2*(-W) + t^3*quadCoeff t L N O D E W := by
  rw [show P = D - 2*E by linarith, h₁,h₃,h₄,quadCoeff]
  field_simp
  poly_close

theorem lin_alg (ht : 0 < t) (h₂ : f₂sq t = 1+t^4*M)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O)
    {Y F B P : ℝ} (h : 2*Y = F+B+P) (H C : ℝ) :
    t*F - (-t*P + f₂sq t * (-G₂ t*B) - 2*(1-f₂sq t)*(-G₁ t*H+C)) =
      t*(2*Y) + t^3*linCoeff t M N O B H C := by
  rw [h,h₂,h₃,h₄,linCoeff]
  field_simp
  poly_close

theorem along_scale (φ : SpinFlow) (a : ℝ) (F : Label → ℝ) :
    along φ (fun q => a * F q) = fun q => a * along φ F q := by
  funext q
  simp only [along,deriv_const_mul_field]

theorem I_scale (a : ℝ) (F : Label → ℝ) :
    I (fun q => a * F q) = fun q => a * I F q := along_scale _ _ _
theorem J_scale (a : ℝ) (F : Label → ℝ) :
    J (fun q => a * F q) = fun q => a * J F q := along_scale _ _ _
theorem K_scale (a : ℝ) (F : Label → ℝ) :
    K (fun q => a * F q) = fun q => a * K F q := along_scale _ _ _

theorem K_A {F : Label → ℝ} (hc : Continuous F) (ho : Kernel9.Odd F) :
    K (A F) = fun q => -primitive F q / 2 := by
  funext q
  rw [← along_U hc ho]
  simp only [K,A,along,deriv_div_const,deriv.fun_neg]

theorem K_diff {F : Label → ℝ} (h : SmoothLabel F) (q : Label) :
    HasDerivAt (fun s => F (Hopf.spin s q)) (K F q) 0 := by
  apply DifferentiableAt.hasDerivAt
  obtain ⟨f,hf,he⟩ := h
  simp_rw [← he]
  exact ((hf 1).differentiable le_rfl _).comp 0 (Hopf.spin_hasDerivAt q 0).differentiableAt

theorem K_affine {F G : Label → ℝ} (a : ℝ) (h : SmoothLabel F)
    (k : SmoothLabel G) :
    K (fun q => a*F q + G q) = fun q => a*K F q + K G q := by
  funext q
  exact (((K_diff h q).const_mul a).fun_add (K_diff k q)).deriv

theorem smooth_A {F : Label → ℝ} (hF : SmoothLabel F) : SmoothLabel (A F) := by
  obtain ⟨f,hf,he⟩ := hF.U_smooth
  exact ⟨fun x => -f x / 2,fun n => (hf n).neg.div_const 2, fun q => by simp only [A,he]⟩

theorem A_minus_smooth : SmoothLabel (A minus) := by
  obtain ⟨f,hf,he⟩ := End8.minus_smooth
  exact smooth_A ⟨f,contDiff_infty.mp hf,he⟩

theorem A_plus_smooth : SmoothLabel (A plus) := by
  obtain ⟨f,hf,he⟩ := End8.plus_smooth
  exact smooth_A ⟨f,contDiff_infty.mp hf,he⟩

def Ru (t L _M N O : ℝ) (q : Label) :=
  quadCoeff t L N O (K (I (A minus)) q) (J (A minus) q) (18/5 * y₁ q)

def Rv (t _L M N O : ℝ) (q : Label) :=
  linCoeff t M N O (K (J (A minus)) q) (I (A minus) q) (c₀ y₁ q)

theorem left_expansion (ht : 0 < t) (hl : t < 1/4)
    (h₁ : f₁sq t = t^2+t^4*L) (h₂ : f₂sq t = 1+t^4*M)
    (h₃ : G₁ t = -1/t+t*N) (h₄ : G₂ t = t+t^3*O) (q : Label) :
    -li t q = t^2*(-18/5 * y₁ q) + t^3*Ru t L M N O q ∧
    t*Hm q - lj t q = t*(2*y₂ q) + t^3*Rv t L M N O q := by
  have hb : b minus Fp t = fun p => -t * K (A minus) p := by
    funext p
    rw [b,(left_profiles hl).1,(left_profiles hl).2.1,K_A End8.minus_continuous fm_odd]
    poly_close
  have hc := funext (c_left minus Fp y₁ y₂ hl)
  have hd := funext (d_left minus Fp y₁ y₂ hl)
  have hw : K (c₀ y₁) q = 18/5 * y₁ q := by
    have he : -K (c₀ y₁) q = Radial.Scaled.slope 0 * y₁ q :=
      (RealMoments.boundary_speeds q).1
    rw [Radial.Scaled.slope_left] at he
    linarith
  have hk : SmoothLabel (c₀ y₁) := RealMoments.leftFinite_smooth
  constructor
  · simp only [li,LKI,hb,hc,hd,K_affine _ (smooth_I A_minus_smooth) hk,hw,I_scale]
    rw [quad_alg ht h₁ h₃ h₄ (IK_minus q)]
    unfold Ru
    poly_close
  · simp only [lj,LKJ,hb,hc,hd,J_scale,K_scale]
    exact lin_alg ht h₂ h₃ h₄ (Y_minus q) _ _

end Twisted.First9

/-! The transition annulus has two independent smooth variables, the
inward distance t and the width ratio z. Only on evaluation is z set to t/δ. -/
namespace Twisted.Rescale9
open Filter Topology First9

/-- A joint ambient representative, valid for every width. -/
def Extends (u : Family) : Prop :=
  ∃ F : E → ℝ, Good F ∧ ∀ δ q s t, atWidth F δ q s t = u δ q s t

namespace Extends

theorem angle {a : Label → ℝ} (h : Kernel9.SmoothLabel a) (k : ℝ) :
    Extends (fun _ q s _ => orbit a k q s) := by
  obtain ⟨f,hf,he⟩ := h
  let F : E → ℝ := fun p => f (Hopf.rotate (k*p.1) p.2.2.2)
  have hs : ContDiff ℝ 2 F :=
    (hf 2).comp ((Hopf.rotate_smooth 2).comp
      (f:=fun p : E => (k*p.1,p.2.2.2)) (by fun_prop))
  exact ⟨F,Eventually.of_forall (fun _ _ _ _ => hs.contDiffAt),
    fun _ q s _ => he (Hopf.spin (k*s) q)⟩

theorem radial {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    Extends (fun _ _ _ t => f t) := by
  refine ⟨fun p => f p.2.1,?_,fun _ _ _ _ => rfl⟩
  have h₂ : ContDiffAt ℝ 2 f 0 := contDiffAt_infty.mp h 2
  filter_upwards [h₂.eventually (by norm_num)] with t ht
  intro s z x
  exact ht.comp (s,t,z,x) (f := fun p : E => p.2.1) (by fun_prop)

theorem quad {l n o d e w : Family} (hl : Extends l) (hn : Extends n) (ho : Extends o)
    (hd : Extends d) (he : Extends e) (hw : Extends w) :
    Extends (fun δ q s t => quadCoeff t (l δ q s t) (n δ q s t) (o δ q s t)
      (d δ q s t) (e δ q s t) (w δ q s t)) := by
  obtain ⟨L,hL,eL⟩ := hl
  obtain ⟨N,hN,eN⟩ := hn
  obtain ⟨O,hO,eO⟩ := ho
  obtain ⟨D,hD,eD⟩ := hd
  obtain ⟨E',hE,eE⟩ := he
  obtain ⟨W,hW,eW⟩ := hw
  refine ⟨fun p => quadCoeff p.2.1 (L p) (N p) (O p) (D p) (E' p) (W p),?_,?_⟩
  · filter_upwards [hL,hN,hO,hD,hE,hW] with t h₁ h₂ h₃ h₄ h₅ h₆
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    specialize h₄ s z x
    specialize h₅ s z x
    specialize h₆ s z x
    unfold quadCoeff
    fun_prop
  · intro δ q s t
    simp only [← eL,← eN,← eO,← eD,← eE,← eW]
    rfl

theorem lin {m n o b h c : Family} (hm : Extends m) (hn : Extends n) (ho : Extends o)
    (hb : Extends b) (hh : Extends h) (hc : Extends c) :
    Extends (fun δ q s t => linCoeff t (m δ q s t) (n δ q s t) (o δ q s t)
      (b δ q s t) (h δ q s t) (c δ q s t)) := by
  obtain ⟨M,hM,eM⟩ := hm
  obtain ⟨N,hN,eN⟩ := hn
  obtain ⟨O,hO,eO⟩ := ho
  obtain ⟨B,hB,eB⟩ := hb
  obtain ⟨H,hH,eH⟩ := hh
  obtain ⟨C,hC,eC⟩ := hc
  refine ⟨fun p => linCoeff p.2.1 (M p) (N p) (O p) (B p) (H p) (C p),?_,?_⟩
  · filter_upwards [hM,hN,hO,hB,hH,hC] with t h₁ h₂ h₃ h₄ h₅ h₆
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    specialize h₄ s z x
    specialize h₅ s z x
    specialize h₆ s z x
    unfold linCoeff
    fun_prop
  · intro δ q s t
    simp only [← eM,← eN,← eO,← eB,← eH,← eC]
    rfl

theorem blend {f g h : Family} (hf : Extends f) (hg : Extends g) (hh : Extends h) :
    Extends (fun δ q s t => (1-Real.smoothTransition (t/δ-1))*f δ q s t +
      Real.smoothTransition (t/δ-1) * (2*g δ q s t*h δ q s t)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  obtain ⟨H,hH,eH⟩ := hh
  let c : E → ℝ := fun p => Real.smoothTransition (p.2.2.1-1)
  have hc : ContDiff ℝ 2 c :=
    Real.smoothTransition.contDiff.comp (f:=fun p : E => p.2.2.1-1) (by fun_prop)
  refine ⟨fun p => (1-c p)*F p + c p*(2*G p*H p),?_,?_⟩
  · filter_upwards [hF,hG,hH] with t h₁ h₂ h₃
    intro s z x
    specialize h₁ s z x
    specialize h₂ s z x
    specialize h₃ s z x
    fun_prop
  · intro δ q s t
    simp only [← eF,← eG,← eH]
    rfl

end Extends
end Twisted.Rescale9

namespace Twisted.First9
open Filter Topology Factor9 Rescale9 PolarCalculation Kernel9 Gauge9

theorem cutoff_left_ratio {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (hl : t < 1/4) :
    cutoff δ t = Real.smoothTransition (t/δ-1) := by
  have hr : 2 ≤ (Real.pi-t)/δ := (le_div_iff₀ hδ).mpr (by linarith [Real.pi_gt_three])
  rw [cutoff,Real.smoothTransition.one_of_one_le
    (show 1 ≤ (Real.pi-t)/δ-1 by linarith),mul_one]

theorem fits_left : Rescale9.Fits u v := by
  obtain ⟨L,hL,eL⟩ := f₁sq_factor
  obtain ⟨M,hM,eM⟩ := f₂sq_factor
  obtain ⟨N,hN,eN⟩ := G₁_factor
  obtain ⟨O,hO,eO⟩ := G₂_factor
  obtain ⟨U,hU,eU⟩ := targetW_factor
  obtain ⟨V,hV,eV⟩ := targetW_reflected_factor
  have hu := Extends.quad (Extends.radial hL) (Extends.radial hN) (Extends.radial hO)
    (Extends.angle A_minus_smooth.alongI.alongK 1)
    (Extends.angle A_minus_smooth.alongJ 1)
    (Extends.angle (y₁_smooth.const_mul (18/5)) 1)
  have hv := Extends.lin (Extends.radial hM) (Extends.radial hN) (Extends.radial hO)
    (Extends.angle A_minus_smooth.alongJ.alongK 1)
    (Extends.angle A_minus_smooth.alongI 1)
    (Extends.angle (c₀_smooth y₁_smooth) 1)
  obtain ⟨F,hF,eF⟩ := hu.blend (Extends.radial hU) (Extends.angle y₁_smooth 1)
  obtain ⟨G,hG,eG⟩ := hv.blend (Extends.radial hV) (Extends.angle y₂_smooth 1)
  refine ⟨_,_,1,F,G,y₁_smooth.const_mul (-18/5),y₂_smooth.const_mul 2,hF,hG,?_⟩
  filter_upwards [eL,eM,eN,eO,eU,eV,near_regular,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with t hl hm hn ho hU' hV' ht hsmall
  have hs : t < 1/4 := hsmall
  intro δ hδ hd q s
  obtain ⟨ha,hb⟩ := left_expansion ht.1 hs hl hm hn ho (Hopf.spin s q)
  obtain ⟨hm',hp',_⟩ := left_profiles hs
  have hr : targetW (Real.pi-t) = -(t + t^3*V t) := by linarith only [hV']
  constructor
  · simp only [u,coeffs,Coeffs.ofMixed,ki,cutoff_left_ratio hδ hd hs,hp',
      w₁,hU',leftW₁,eF,orbit,one_mul]
    unfold Ru at ha
    linear_combination (1-Real.smoothTransition (t/δ-1))*ha
  · simp only [v,coeffs,Coeffs.ofMixed,kj,cutoff_left_ratio hδ hd hs,hm',
      w₂,reflected,hr,leftW₂,eG,orbit,one_mul]
    unfold Rv at hb
    linear_combination (1-Real.smoothTransition (t/δ-1))*hb

end Twisted.First9

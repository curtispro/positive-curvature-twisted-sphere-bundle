import FamLeafLinear
import FamPassTrace

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Mixed gauge additions on the physical cylinder. The regular coefficients
are held fixed, and the actual four covectors depend on the amplitude. -/
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology

def covar (a : ℝ) (k i : Idx) (w : ℝ × Domain) :=
  let v := velocity i w.2
  ![v.1,alpha a w.1 w.2.2 v.2,-omega a w.1 w.2.2 v.2 / 2,beta a w.1 w.2.2 v.2] k

theorem covar_smooth {a : ℝ} (ha : 0 < a) (k i : Idx) :
    ContDiff ℝ ∞ (covar a k i) := by
  have hv := (contDiff_infty.mpr (velocity_all i)).comp (f:=(Prod.snd : ℝ × Domain → Domain)) contDiff_snd
  have hu := contDiff_fst.prodMk (contDiff_snd.snd.prodMk hv.snd)
  fin_cases k
  · exact hv.fst
  · exact (contDiff_infty.mpr (smooth_alpha ha)).comp hu
  · exact ((contDiff_infty.mpr (smooth_omega ha)).comp hu).neg.div_const 2
  · exact (contDiff_infty.mpr (smooth_beta ha)).comp hu

variable {a : ℝ} (ha : 0 < a)

def entry (p : ℝ) (k i : Idx) : R :=
  smoothR ((covar_smooth ha k i).comp (f:=fun z : Domain => (p,z))
    (contDiff_const.prodMk contDiff_id))

def mixForm (p δ : ℝ) : Form :=
  let f := entry ha p
  fun i j =>
    liftR First9.ti_regular * (f 0 i * f 2 j + f 2 i * f 0 j) +
    liftR First9.tj_regular * (f 0 i * f 3 j + f 3 i * f 0 j) +
    liftR (Mix.ki_regular δ) * (f 1 i * f 2 j + f 2 i * f 1 j) +
    liftR (Mix.kj_regular δ) * (f 1 i * f 3 j + f 3 i * f 1 j)

theorem mixForm_eq {t : ℝ} (ht : regular t) (q : Label) (p δ : ℝ) (i j : Idx) :
    atR ht q (mixForm ha p δ i j) =
      Mix.value a p δ (t,q.val) (frameVelocity q i) (frameVelocity q j) := by
  simp only [mixForm,map_mul,map_add,atR_lift,Mix.value_apply,LabelExtension.onLabel_eq]
  rfl

theorem mixForm_base {t : ℝ} (ht : regular t) (q : Label) (δ : ℝ) (i j : Idx) :
    atR ht q (mixForm ha 0 δ i j) =
      First9.ti t q * ((unitFrame i).dt * (unitFrame j).i + (unitFrame i).i * (unitFrame j).dt) +
      First9.tj t q * ((unitFrame i).dt * (unitFrame j).j + (unitFrame i).j * (unitFrame j).dt) +
      Mix.ki δ t q * ((unitFrame i).k * (unitFrame j).i + (unitFrame i).i * (unitFrame j).k) +
      Mix.kj δ t q * ((unitFrame i).k * (unitFrame j).j + (unitFrame i).j * (unitFrame j).k) := by
  rw [mixForm_eq]
  simp only [Mix.value_apply,LabelExtension.onLabel_eq,Mix.T_apply,Mix.K_round,Mix.I_round,
    Mix.J_round,← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

variable {t : ℝ} (ht : regular t) (q : Label)

theorem entry_limit (k i : Idx) :
    ScalarJet ht q (fun n => entry ha (amplitude n) k i) (entry ha 0 k i) := by
  apply scalar_of_moves (G:=fun n w => covar a k i (amplitude n,w)) (g:=fun w => covar a k i (0,w))
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro r s
    have hz := moving_tangent (t:=t) q r s
    have hx := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
    exact ((moves_const (decays.comp tendsto_fst)).prod hx).map (contDiff_infty.mp (covar_smooth ha k i) 2)

theorem mix_limit (δ : ℝ) (i j : Idx) :
    ScalarJet ht q (fun n => mixForm ha (amplitude n) δ i j) (mixForm ha 0 δ i j) := by
  have h := entry_limit ha ht q
  have g (k l : Idx) := ((h k i).mul (h l j)).add ((h l i).mul (h k j))
  exact ((((fixed_scalar ht q (liftR First9.ti_regular)).mul (g 0 2)).add
      ((fixed_scalar ht q (liftR First9.tj_regular)).mul (g 0 3))).add
      ((fixed_scalar ht q (liftR (Mix.ki_regular δ))).mul (g 1 2))).add
      ((fixed_scalar ht q (liftR (Mix.kj_regular δ))).mul (g 1 3))

end Twisted.Pass

/-! Exact values of the two limiting pole lifts. The right quarter
translation produces the negative sign on the KI term. -/
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul Pole End8

theorem trace_apply {T : Pole.Tensor} (h : TraceFreeSymm T) (x y : Pair) :
    T Pole.axis x y = T Pole.axis Pole.axis Pole.axis * (x 0 * y 0 - x 1 * y 1) +
      T Pole.axis Pole.axis perp * (x 0 * y 1 + x 1 * y 0) := by
  have hd (v : Pair) : v 0 • Pole.axis + v 1 • perp = v := by
    funext i
    fin_cases i <;> simp [Pole.axis,perp]
  have hp : T Pole.axis perp perp = -T Pole.axis Pole.axis Pole.axis := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (h.2 Pole.axis))
  conv_lhs => rw [← hd x,← hd y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hp,h.1 Pole.axis perp Pole.axis]
  poly_close

theorem distorted_zero (a : ℝ) (x v : Atlas.X) :
    distorted a 0 x v = ![Hopf.σ₃ x v,Hopf.σ₂ x v] := by simp [distorted,warp,Core.tangent]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

include Y in
theorem branchBase_smooth (s : Side) : ContDiff ℝ ∞ (branchBase (u^2) s) := by
  cases s
  · exact contDiff_id
  · have hp : ContDiff ℝ ∞ projection := by
      rw [← contact_zero Y 0]
      exact contDiff_infty.mpr (contact_smooth Y 0 0)
    have hq : ContDiff ℝ ∞ (translateQuarter (u^2) 0) :=
      (contDiff_infty.mpr (flow_smooth (sq_pos_of_pos Y.hu))).comp
        (f:=fun x : Atlas.X => (Real.pi/4,(0:ℝ),x))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact hq.comp hp

include Y in
theorem liftBase_smooth (s : Side) (i j : Idx) :
    ContDiff ℝ ∞ (liftBase (u^2) s i j) :=
  lifted_smooth (sq_pos_of_pos Y.hu) 0 s (branchBase_smooth Y s) i j

theorem left_base (a t : ℝ) (q : Label) (i j : Idx) :
    liftBase a .minus i j (t,q.val) = Kernel9.bMinus t *
      (minus q * ((unitFrame i).k * (unitFrame j).k - (unitFrame i).j * (unitFrame j).j) +
        Hm q * ((unitFrame i).k * (unitFrame j).j + (unitFrame i).j * (unitFrame j).k)) := by
  simp only [liftBase,lifted,evalPole,branchBase,fderiv_id,ContinuousLinearMap.id_apply,
    id_eq,poleTensor_eq,asContinuous_apply,pole]
  rw [trace_apply (tensorMinus_trace q),tensorMinus_value]
  simp only [distorted_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

include Y in
theorem right_base (t : ℝ) (q : Label) (i j : Idx) :
    liftBase (u^2) .plus i j (t,q.val) = Kernel9.bPlus t *
      (First9.Fp q * ((unitFrame i).k * (unitFrame j).k - (unitFrame i).i * (unitFrame j).i) -
        First9.Hp' q * ((unitFrame i).k * (unitFrame j).i + (unitFrame i).i * (unitFrame j).k)) := by
  have h (k : Idx) : velocity k (t,q.val) = frameVelocity q k := rfl
  simp only [liftBase,lifted,evalPole,branchBase,h,rightBase_deriv Y,rightBase_eq,
    poleTensor_eq,asContinuous_apply,pole]
  rw [trace_apply (tensorPlus_trace _),tensorPlus_value]
  simp only [distorted_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← frameVelocity_frame q i,← frameVelocity_frame q j,First9.P,Hopf.spin,Hopf.σ₃_rotate,
    Hopf.σ₂_rotate,Relabel.frame,profile,First9.Fp,First9.Hp',Hp]
  poly_close

theorem pole_limit (s : Side) (i j : Idx) {t : ℝ} (ht : regular t) (q : Label) :
    ScalarJet ht q (fun n => smoothR (liftAt_smooth Y n s i j))
      (smoothR (liftBase_smooth Y s i j)) := by
  apply scalar_of_moves (G:=fun n => liftAt Y n s i j) (g:=liftBase (u^2) s i j)
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro k r
    exact lift_moves Y tendsto_fst (moving_tangent (t:=t) q k r) (fun z => ⟨z.2,rfl⟩) s i j

end Twisted.Pass

/-! Assembly of the entire first variation in the spin frame, including the
normal block. Both mixed pole terms cancel their profile subtractions. -/
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul
open First9 (width)

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

def firstField (n : ℕ) : Form := fun i j =>
  (smoothR (liftAt_smooth Y n .minus i j) + smoothR (liftAt_smooth Y n .plus i j)) +
    liftR (tt_reg e n) * scalar (unitFrame i).dt * scalar (unitFrame j).dt +
    mixForm (sq_pos_of_pos Y.hu) (amplitude n) width i j

def firstBase (Y : Adaptive u ρ B Q) : Form := fun i j =>
  (smoothR (liftBase_smooth Y .minus i j) + smoothR (liftBase_smooth Y .plus i j)) +
    (physical width).h * scalar (unitFrame i).dt * scalar (unitFrame j).dt +
    mixForm (sq_pos_of_pos Y.hu) 0 width i j

theorem firstBase_eq (Y : Adaptive u ρ B Q) :
    firstBase Y = variation (physical width) normalBlock := by
  funext i j
  apply extR
  intro t ht q
  simp only [firstBase,map_add,map_mul,scalar_at,read_smoothR,left_base,right_base Y,mixForm_base,
    Mix.ki,Mix.kj,physical,atR_lift]
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;>
    simp [unitFrame,variation,normalBlock,First9.ii,First9.jj,Geo.kk,Kernel9.kXX]

variable {t : ℝ} (ht : regular t) (q : Label)

theorem first_scalar (i j : Idx) :
    ScalarJet ht q (fun n => firstField e n i j) (firstBase Y i j) := by
  have hl := pole_limit Y .minus i j ht q
  have hr := pole_limit Y .plus i j ht q
  have hd (k : Idx) := fixed_scalar ht q (scalar (unitFrame k).dt)
  exact ((hl.add hr).add (((TT_limit e ht q).mul (hd i)).mul (hd j))).add
    (mix_limit (sq_pos_of_pos Y.hu) ht q width i j)

theorem first_limit : TwoJet ht q (firstField e) (variation (physical width) normalBlock) := by
  rw [← firstBase_eq Y]
  have h := first_scalar e ht q
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

end Twisted.Pass

/- Smooth spin-one normal covectors for both high longitude modes. -/
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant

def U (x : Atlas.X) : ℂ := ⟨x 0 - x 2, x 3 + x 1⟩
def V (x : Atlas.X) : ℂ := ⟨x 0 + x 2, x 3 - x 1⟩

lemma U_spin (t : ℝ) (x : Atlas.X) : U (rotateI t x) = wave t * U x := by
  apply Complex.ext <;> simp [U,rotateI,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> poly_close

lemma V_spin (t : ℝ) (x : Atlas.X) : V (rotateI t x) = wave (-t) * V x := by
  apply Complex.ext <;> simp [V,rotateI,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> poly_close

lemma U_left (t : ℝ) (x : Atlas.X) : U (left t x) = wave t * U x := by
  apply Complex.ext <;> simp [U,left,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> poly_close

lemma V_left (t : ℝ) (x : Atlas.X) : V (left t x) = wave t * V x := by
  apply Complex.ext <;> simp [V,left,wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin] <;> poly_close

lemma U_smooth : ContDiff ℝ ∞ U := by
  unfold U; simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 0 - x 2) (by fun_prop)).add ((Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 3 + x 1) (by fun_prop)).mul contDiff_const)

lemma V_smooth : ContDiff ℝ ∞ V := by
  unfold V; simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 0 + x 2) (by fun_prop)).add ((Complex.ofRealCLM.contDiff.comp (f:=fun x : Atlas.X => x 3 - x 1) (by fun_prop)).mul contDiff_const)

lemma conj_wave (t : ℝ) : conj (wave t) = wave (-t) := by
  apply Complex.ext <;> simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma wave_cancel (t : ℝ) : wave t * wave (-t) = 1 := by
  change Level8.phase t * Level8.phase (-t) = 1
  rw [← Level8.phase_add,add_neg_cancel]
  simp [Level8.phase]

def h (x : Atlas.X) := √(1 - (max (z x) 0)^2)
def g (x : Atlas.X) := √(1 + z x)
def k (x : Atlas.X) := √(1 - z x)

def lon (x : Atlas.X) : ℂ := (U x * V x) / h x
def pos (n : ℕ) (x : Atlas.X) : ℂ := U x / g x * lon x ^ (n+2)
def neg (n : ℕ) (x : Atlas.X) : ℂ := conj (V x / k x * lon x ^ (n+2))

lemma lon_spin (t : ℝ) (x : Atlas.X) : lon (rotateI t x) = lon x := by
  rw [lon,lon,U_spin,V_spin,h,h,z_I,mul_mul_mul_comm,wave_cancel,one_mul]

lemma pos_spin (n : ℕ) (t : ℝ) (x : Atlas.X) :
    pos n (rotateI t x) = wave t * pos n x := by
  rw [pos,pos,U_spin,lon_spin,g,g,z_I,mul_div_assoc,mul_assoc]

lemma neg_spin (n : ℕ) (t : ℝ) (x : Atlas.X) :
    neg n (rotateI t x) = wave t * neg n x := by
  rw [neg,neg,V_spin,lon_spin,k,k,z_I,mul_div_assoc,mul_assoc,map_mul,conj_wave,neg_neg]

lemma lon_left (t : ℝ) (x : Atlas.X) : lon (left t x) = wave t^2 * lon x := by
  rw [lon,lon,U_left,V_left,h,h,z_left,mul_mul_mul_comm,mul_div_assoc,sq (wave t)]

lemma wave_power (n : ℕ) (t : ℝ) : wave t * (wave t^2)^(n+2) = wave (order n*t) := by
  rw [← pow_mul,← pow_succ']
  have he : 2 * (n+2) + 1 = order n := by unfold order;omega
  rw [he]
  exact (Level8.phase_mul _ _).symm

lemma pos_left (n : ℕ) (t : ℝ) (x : Atlas.X) :
    pos n (left t x) = wave (order n*t) * pos n x := by
  rw [pos,pos,U_left,lon_left,g,g,z_left,mul_div_assoc,mul_pow,mul_mul_mul_comm,wave_power]

lemma neg_left (n : ℕ) (t : ℝ) (x : Atlas.X) :
    neg n (left t x) = wave (-(order n*t)) * neg n x := by
  rw [neg,neg,V_left,lon_left,k,k,z_left,mul_div_assoc,mul_pow,mul_mul_mul_comm,wave_power,
    map_mul,conj_wave]

/- Extension of the two Abel profiles by zero on all of the physical spin sphere. -/

variable {n : ℕ} {p : Choice} {ρ u : ℝ}

def field (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X) : ℂ :=
  pos n x * P.f i true (h x) + neg n x * P.f i false (h x)

lemma spin (P : Profiles (n+3) p ρ u) (i : Side) (t : ℝ) (x : Atlas.X) :
    field P i (rotateI t x) = wave t * field P i x := by
  have he : h (rotateI t x) = h x := by rw [h,h,z_I]
  rw [field,field,pos_spin,neg_spin,he,mul_add,mul_assoc,mul_assoc (wave t)]

lemma h_left (t : ℝ) (x : Atlas.X) : h (left t x) = h x := by rw [h,h,z_left]

lemma h_continuous : Continuous h := by unfold h z; fun_prop

lemma zero (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X)
    (hx : h x ∉ Set.Ioo (u/2) (1-ρ/4)) : field P i x = 0 := by
  have hz (e : Bool) : P.f i e (h x) = 0 := by
    by_contra hh
    exact hx (P.support i e (subset_tsupport _ hh))
  simp [field,hz]

lemma south (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X)
    (hx : z x ≤ 0) : field P i x = 0 := by
  apply zero
  rw [h,max_eq_right hx]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,sqrt_one]
  exact fun h => by linarith [h.2]

lemma factors {x : Atlas.X} (h₁ : 0 < z x) (h₂ : z x < 1) (n : ℕ) :
    ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ (pos n) x ∧ ContDiffAt ℝ ∞ (neg n) x := by
  have hz : ContDiffAt ℝ ∞ z x := by unfold z; fun_prop
  have hp : 0 < 1-z x ^ 2 := by nlinarith
  have hh : ContDiffAt ℝ ∞ h x := by
    apply ((contDiffAt_const.sub (hz.pow 2)).sqrt hp.ne').congr_of_eventuallyEq
    filter_upwards [hz.continuousAt.eventually (lt_mem_nhds h₁)] with r hr
    rw [h,max_eq_left (le_of_lt hr)]
  have hg : ContDiffAt ℝ ∞ g x := (contDiffAt_const.add hz).sqrt (by linarith)
  have hk : ContDiffAt ℝ ∞ k x := (contDiffAt_const.sub hz).sqrt (by linarith)
  have hu : ContDiffAt ℝ ∞ lon x  := by
    unfold lon; simp only [div_eq_mul_inv]
    exact (U_smooth.contDiffAt.mul V_smooth.contDiffAt).mul (
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x hh).inv (Complex.ofReal_ne_zero.mpr
      (by rw [h,max_eq_left h₁.le]; exact (sqrt_pos.mpr hp).ne')))
  have hf : ContDiffAt ℝ ∞ (fun t => U t / (g t : ℂ)) x :=
    by simp only [div_eq_mul_inv]; exact U_smooth.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt x hg).inv (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by linarith : 0 < 1+z x)).ne'))
  have hb : ContDiffAt ℝ ∞ (fun t => V t / (k t : ℂ)) x :=
    by simp only [div_eq_mul_inv]; exact V_smooth.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt x hk).inv (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by linarith : 0 < 1-z x)).ne'))
  exact ⟨hh,hf.mul (hu.pow _),Complex.conjCLE.contDiff.comp_contDiffAt x (hb.mul (hu.pow _))⟩

lemma smooth (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side) :
    ContDiff ℝ ∞ (field P i) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : h x ∈ Set.Icc (u/2) (1-ρ/4)
  · have h₁ : 0 < z x := by
      by_contra! hx'
      have he : h x = 1 := by simp [h,max_eq_right hx']
      linarith [hx.2]
    have h₂ : z x < 1 := by
      by_contra! hx'
      have he : h x = 0 := by rw [h,max_eq_left h₁.le,Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
      linarith [hx.1]
    obtain ⟨ha,hb,hc⟩ := factors h₁ h₂ n
    exact (hb.mul ((P.smooth i true).comp_contDiffAt x ha)).add
      (hc.mul ((P.smooth i false).comp_contDiffAt x ha))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [h_continuous.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)]
      with y hy
    exact zero P i y (fun hm => hy (Set.Ioo_subset_Icc_self hm))
end Twisted.Schedule.Spin.BandJet

/- The two base tensors and the normal covector terms are lifted
   in spin frames. The profile width is fixed for the band tensor. -/
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
open Twisted.Pole (Pair axis perp)

structure Bundle where
  F : Side → Atlas.X → ℂ
  hs : ∀ i, ContDiff ℝ ∞ (F i)
  equiv : ∀ i t q, F i (rotateI t q) = wave t * F i q

def bundle {n : ℕ} {p : Choice} {ρ u : ℝ} (hu : 0 < u) (hd : 0 < ρ)
    (P : Profiles (n+3) p ρ u) : Bundle :=
  ⟨field P, smooth hu hd P, spin P⟩

def zonal (q : Atlas.X) : Pair := ![m q,y q]

lemma zonal_rotate (s : ℝ) (x : Atlas.X) :
    zonal (rotateI s x) = Twisted.Pole.rotate (-(2*s)) (zonal x) := by
  funext i
  fin_cases i <;> simp [zonal,y,m,rotateI,Twisted.Pole.rotate,Real.cos_two_mul',Real.sin_two_mul] <;> poly_close

def width : Width := ⟨1/8,by norm_num,by linarith [Real.pi_gt_three]⟩

lemma width_smooth : ContDiff ℝ ∞ width.χ := contDiff_infty.mpr width.smoothχ

def form (L : ℝ) (q : Atlas.X) (j : ℝ) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ :=
  let d : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
  let φ := d (zonal q)
  (L • φ).smulRight φ + j • d

lemma form_eq (L : ℝ) (q : Atlas.X) (j : ℝ) (a b : Pair) :
    form L q j a b = L * (zonal q ⬝ᵥ a) * (zonal q ⬝ᵥ b) + j * (a ⬝ᵥ b) := rfl

lemma form_symm (L : ℝ) (q : Atlas.X) (j : ℝ) (a b : Pair) :
    form L q j a b = form L q j b a := by rw [form_eq,form_eq,dotProduct_comm a b]; poly_close

lemma form_rot (L : ℝ) (q : Atlas.X) (j t : ℝ) (a b : Pair) :
    form L (rotateI t q) j (Twisted.Pole.rotate (-(2*t)) a)
      (Twisted.Pole.rotate (-(2*t)) b) = form L q j a b := by
  rw [form_eq,form_eq,zonal_rotate,rot_inner,rot_inner,rot_inner]

lemma form_smooth {q : Atlas.X → Atlas.X} {j : Atlas.X → ℝ} {a b : Atlas.X → Pair}
    {x : Atlas.X} (L : ℝ) (hq : ContDiffAt ℝ ∞ q x) (hj : ContDiffAt ℝ ∞ j x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun v => form L (q v) (j v) (a v) (b v)) x := by
  have hz : ContDiff ℝ ∞ zonal := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [zonal,m,y] <;> fun_prop
  have hd {f g : Atlas.X → Pair} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
      ContDiffAt ℝ ∞ (fun r => f r ⬝ᵥ g r) x := by
    unfold dotProduct
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i)
  have hc := hz.comp_contDiffAt x hq
  exact ((contDiffAt_const.mul (hd hc ha)).mul (hd hc hb)).add (hj.mul (hd ha hb))

namespace Bundle
variable (f : Bundle) (L a p : ℝ)

def pair (t : ℝ) (q : Atlas.X) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ :=
  width.χ t • form L q (t*(f.F .minus q).re) +
  width.χ (Real.pi-t) • form L q ((Real.pi-t)*(f.F .plus q).re)

lemma pair_eval (t : ℝ) (q : Atlas.X) (u v : Pair) :
    f.pair L t q u v =
    width.χ t * form L q (t*(f.F .minus q).re) u v +
    width.χ (Real.pi-t) * form L q ((Real.pi-t)*(f.F .plus q).re) u v := rfl

def cart (c : Chart) (x u v : Atlas.X) : ℝ :=
  let q := Core.sectionValue c x
  let Z := f.F (if c.2 then .plus else .minus) q
  let w := Core.normal c x
  form L q (w 0 * Z.re + w 1 * Z.im) (Lift.horizontal a p c x u) (Lift.horizontal a p c x v)

def value (c : Chart) (x u v : Atlas.X) : ℝ :=
  if Atlas.w x = 0 then f.cart L a p c x u v
  else f.pair L (time c x) (labelValue c x) (Lift.angular a p c x u) (Lift.angular a p c x v)

def tensor : Atlas.Tensor :=
  fun c x i j => f.value L a p c x (Pi.single i 1) (Pi.single j 1)

lemma symmetric (c : Chart) (x : Atlas.X) (i j : I4) :
    f.tensor L a p c x i j = f.tensor L a p c x j i := by
  simp only [tensor,value,cart,pair_eval]
  rw [form_symm _ _ _ (Lift.horizontal a p c x (Pi.single i 1))]
  simp_rw [form_symm _ _ _ (Lift.angular a p c x (Pi.single i 1)) (Lift.angular a p c x (Pi.single j 1))]

lemma eval_regular (c : Chart) {x : Atlas.X} (hx : Atlas.w x ≠ 0) (u v : Atlas.X) :
    Atlas.eval (f.tensor L a p) c x u v =
    f.pair L (time c x) (labelValue c x) (Lift.angular a p c x u) (Lift.angular a p c x v) := by
  conv_rhs =>
    rw [← Lift.contract (Lift.angular a p c x) u,← Lift.contract (Lift.angular a p c x) v]
  simp only [Atlas.eval,tensor,value,if_neg hx,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  poly_close

end Bundle
end Twisted.Schedule.Spin.BandJet

/- Smooth extension of the actual band tensor to the core of each chart. -/
namespace Twisted.Schedule.Spin.BandJet.Bundle
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
open Twisted.Pole (Pair axis perp rotate_add rotate_zero)

variable (f : Bundle) (L : ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ)

include ha in
lemma cart_smooth (c : Chart) (u v : Atlas.X) : ContDiff ℝ ∞ (fun x => f.cart L a p c x u v) := by
  have hh (w : Atlas.X) : ContDiff ℝ ∞ (fun x => Lift.horizontal a p c x w) :=
    (warp_smooth ha p).comp (f := fun x => (Core.sectionValue c x,Core.horizontal c x w))
      ((Core.section_smooth c).prodMk (Core.horizontal_smooth c w))
  let i : Side := if c.2 then .plus else .minus
  have hz := (f.hs i).comp (Core.section_smooth c)
  have hn (j : Fin 2) := contDiff_pi.mp (Core.normal_smooth c) j
  have hm := ((hn 0).mul (Complex.reCLM.contDiff.comp hz)).add
    ((hn 1).mul (Complex.imCLM.contDiff.comp hz))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact form_smooth L (Core.section_smooth c).contDiffAt hm.contDiffAt
    (hh u).contDiffAt (hh v).contDiffAt

include ha in
lemma regular_smooth (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => f.value L a p c y u v) x := by
  have ht := time_smooth c hw
  have hl := labelValue_smooth c hw
  have h (i : Side) {d : Atlas.X → ℝ} (hd : ContDiffAt ℝ ∞ d x) :
      ContDiffAt ℝ ∞ (fun y => width.χ (d y) *
        form L (labelValue c y) (d y * (f.F i (labelValue c y)).re)
        (Lift.angular a p c y u) (Lift.angular a p c y v)) x := by
    have hj := (Complex.reCLM.contDiff.comp (f.hs i)).comp_contDiffAt x hl
    exact (width_smooth.comp_contDiffAt x hd).mul
      (form_smooth L hl (hd.mul hj) (Lift.angular_smooth ha p c hw u)
        (Lift.angular_smooth ha p c hw v))
  apply ((h .minus ht).add (h .plus (contDiffAt_const (c := Real.pi) |>.sub ht))).congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [value,if_neg hy,pair_eval]

lemma near (t : ℝ) (q : Atlas.X) (b : Bool)
    (ht : (if b then Real.pi-t else t) < 1/8) (u v : Pair) :
    f.pair L t q u v = form L q
      ((if b then Real.pi-t else t) * (f.F (if b then .plus else .minus) q).re) u v := by
  cases b
  · change t < 1/8 at ht
    rw [pair_eval,width.near (show t ≤ 1/8 from ht.le),
      width.far (show 2*(1/8) ≤ Real.pi-t from by linarith [Real.pi_gt_three]),one_mul,zero_mul,add_zero]
    rfl
  · change Real.pi-t < 1/8 at ht
    rw [pair_eval,width.near (show Real.pi-t ≤ 1/8 from ht.le),
      width.far (show 2*(1/8) ≤ t from by linarith [Real.pi_gt_three]),one_mul,zero_mul,zero_add]
    rfl

lemma cart_eq (a p : ℝ) (c : Chart) {x : Atlas.X} (hx : chartDepth c x < 1/8)
    (u v : Atlas.X) : f.value L a p c x u v = f.cart L a p c x u v := by
  by_cases hw : Atlas.w x = 0
  · rw [value,if_pos hw]
  have hq : labelValue c x = rotateI (Core.angle c x) (Core.sectionValue c x) :=
    congrArg Subtype.val (Core.label_spin c hw)
  have hu (w : Atlas.X) : Lift.angular a p c x w =
      Twisted.Pole.rotate (-(2*Core.angle c x)) (Lift.horizontal a p c x w) := by
    change warp a p (labelValue c x) (Core.angular c x w) = _
    unfold Lift.horizontal
    rw [hq,← warp_frame,← Core.rotate_angular c hw w,rotate_add,neg_add_cancel,rotate_zero]
  have he (i : Side) :
      chartDepth c x * (f.F i (rotateI (Core.angle c x) (Core.sectionValue c x))).re =
      Core.normal c x 0 * (f.F i (Core.sectionValue c x)).re +
      Core.normal c x 1 * (f.F i (Core.sectionValue c x)).im := by
    rw [f.equiv,Core.normal_eq c hw]
    simp [Twisted.Pole.rotate,Twisted.Pole.axis,wave_eq,-Complex.ofReal_cos,-Complex.ofReal_sin]
    poly_close
  have ht := chartDepth_eq c hw
  rw [value,if_neg hw,hu,hu,hq,f.near L _ _ c.2 (ht ▸ hx),← ht,form_rot,he]
  rfl

include ha in
lemma tensor_smooth (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun x => f.tensor L a p c x i j) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hw : Atlas.w x = 0
  · have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    have hh : ∀ᶠ y in 𝓝 x, chartDepth c y < 1/8 :=
      hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; norm_num))
    apply (f.cart_smooth L ha p c (Pi.single i 1) (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    exact f.cart_eq L a p c hy _ _
  · exact f.regular_smooth L ha p c hw _ _

end Twisted.Schedule.Spin.BandJet.Bundle

/- Compatibility of the band tensor on every overlap, including points
   of the two cores. -/
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
local notation "E" => Atlas.X

theorem dense_compatible {g : Tensor}
    (hg : ∀ c i j, ContDiff ℝ ∞ (fun p => g c p i j))
    (he : ∀ {c d : Chart} {x : E}, w x ≠ 0 → overlap c d x → ∀ u v,
      eval g c x u v = eval g d (chartChange c d x)
        (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v)) :
    Compatible g := by
  have hd (c : Chart) : Continuous (fun t : E × E × E => eval g c t.1 t.2.1 t.2.2) := by
    unfold eval
    refine continuous_finset_sum _ ?_
    intro i _
    refine continuous_finset_sum _ ?_
    intro j _
    exact (((hg c i j).continuous.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  constructor
  · intro a b p hz u v
    have h (x : E) (h₁ : Atlas.z x ≠ 0) (h₂ : w x ≠ 0) :
        eval g (a,b) x u v = eval g (!a,b) (changeBase b x)
          (fderiv ℝ (changeBase b) x u) (fderiv ℝ (changeBase b) x v) := by
      have ho : chartChange (a,b) (!a,b) = changeBase b := by
        funext y; cases a <;> simp [chartChange,acrossBase,acrossFiber]
      simpa only [ho] using he h₂ (samePoint_iff_change.mp (SamePoint.base a b x h₁)).1 u v
    by_cases hw : w p = 0
    · let γ : ℝ → E := fun s => p + s • Atlas.e 2
      have hγ : Continuous γ := by unfold γ; fun_prop
      have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 p) := by
        have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa [γ] using ht'
      have h₁ := changeBase_smooth b hz
      have h₂ := (h₁.fderiv_right (m := ∞) (by simp)).continuousAt
      have h₃ := (hd (a,b)).continuousAt.comp (x:=p) (f:=fun x => (x,u,v))
        (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
      have h₄ := (hd (!a,b)).continuousAt.comp (x:=p) (f:=fun x =>
        (changeBase b x,fderiv ℝ (changeBase b) x u,fderiv ℝ (changeBase b) x v))
        (h₁.continuousAt.prodMk ((h₂.clm_apply continuousAt_const).prodMk
          (h₂.clm_apply continuousAt_const)))
      apply tendsto_nhds_unique ((h₃.tendsto.comp ht).congr' _) (h₄.tendsto.comp ht)
      filter_upwards [ht.eventually (z_smooth.continuous.continuousAt.eventually_ne hz),
        self_mem_nhdsWithin] with s h' hs
      apply h _ h'
      intro hh
      have h2 : p 2 = 0 := congrArg Complex.re hw
      have hx : (γ s) 2 = 0 := congrArg Complex.re hh
      exact hs (by simpa [γ,Atlas.e,h2] using hx)
    · exact h p hz hw
  · intro a b x hw u v
    have ho : chartChange (a,b) (a,!b) = changeFiber := by
      funext y; cases b <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [ho] using he hw (samePoint_iff_change.mp (SamePoint.fiber a b x hw)).1 u v

namespace Bundle
variable (f : Bundle) (L : ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ)

include ha in
theorem variation : Atlas.Variation (f.tensor L a p) := by
  refine ⟨fun c i j => contDiff_infty.mp (f.tensor_smooth L ha p c i j),
    f.symmetric L a p, dense_compatible (f.tensor_smooth L ha p) ?_⟩
  intro c d x hw h u v
  have hx := (Hopf.regular_iff h.samePoint).mp hw
  rw [f.eval_regular L a p c hw,f.eval_regular L a p d hx,
    Lift.angular_change _ _ hw h,Lift.angular_change _ _ hw h,time_eq h.samePoint,
    labelValue_eq h.samePoint]

end Bundle
end Twisted.Schedule.Spin.BandJet

/- The first three components of the band tensor on the actual moving
   cylinder. The right endpoint is evaluated after gluing. -/
namespace Twisted.Schedule.Spin.BandJet.Bundle
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Hopf.AngularCharts Kernel9
open Twisted.Pole (Pair rotate_add rotate_zero)

variable (f : Bundle) (L : ℝ) {a p : ℝ} (G : Gluing a p)
    (ha : 0 < a) {A : ℝ → Label ≃ Label} (hf : SmoothForward A) (hi : SmoothInverse A)

def rotated (i : Side) (θ : ℝ) (x : Atlas.X) := (wave (-θ) * f.F i x).re

lemma rotated_smooth (i : Side) :
    ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => f.rotated i z.1 z.2) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => wave (-z.1)) := by
    simp_rw [wave_eq]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg.cos).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg.sin))
  exact Complex.reCLM.contDiff.comp (he.mul ((f.hs i).comp contDiff_snd))

def pole (i : Side) (r : Atlas.X → Atlas.X) (θ : Atlas.X → ℝ)
    (hr : ∀ k : ℕ, ContDiff ℝ k r) (hθ : ∀ k : ℕ, ContDiff ℝ k θ) :
    Twisted.Schedule.Pole where
  K x := L * m (r x) ^ 2
  J x := f.rotated i (θ (r x)) (r x)
  smoothK k _ := (contDiff_const.mul (((smooth_m k).comp (hr k)).pow 2)).contDiffAt
  smoothJ k _ := ((contDiff_infty.mp (f.rotated_smooth i) k).comp
    (((hθ k).comp (hr k)).prodMk (hr k))).contDiffAt

def lo := f.pole L .minus id G.l (fun _ => contDiff_id) G.leftSmooth
def hiPole := f.pole L .plus G.R G.r G.mapSmooth G.rightSmooth

lemma left_val (q : Label) : (f.lo L G).K q.val = L * roundClairaut q ^ 2 := rfl

lemma right_val (q : Label) : (f.hiPole L G).K q.val = L * roundClairaut (G.Q q) ^ 2 := by
  change L * m (G.R q.val) ^ 2 = _
  rw [G.restrict]; rfl

lemma left_jet (q : Label) : (f.lo L G).J q.val = f.rotated .minus (G.l q.val) q.val := rfl

lemma right_jet (q : Label) :
    (f.hiPole L G).J q.val = f.rotated .plus (G.r (G.Q q).val) (G.Q q).val := by
  change f.rotated .plus (G.r (G.R q.val)) (G.R q.val) = _
  rw [G.restrict]

local notation "D" => Glide.cylinder ha p hf hi

lemma pull (t : ℝ) (q : Label) (ht : regular t) (Y Z : ℝ → Label → Atlas.X) :
    (D).pull (f.tensor L a p) Y Z t q =
      f.pair L t (A t q).val
        (Lift.angular a p ((D).chart t q) ((D).point t q) (Y t q))
        (Lift.angular a p ((D).chart t q) ((D).point t q) (Z t q)) := by
  have hw : Atlas.w ((D).point t q) ≠ 0 := point_nonzero (ρ_pos ht) (A t q)
  have hr := Hopf.recover ht hw (show SamePoint (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q))
    ((D).chart t q) ((D).point t q) from .refl _ _)
  rw [Cylinder.pull,f.eval_regular _ _ _ _ hw,hr.1,
    show labelValue ((D).chart t q) ((D).point t q) = (A t q).val from congrArg Subtype.val hr.2]

lemma axis_eq (x : Atlas.X) (j : ℝ) :
    form L x j Twisted.Pole.axis Twisted.Pole.axis = L * m x ^ 2 + j := by
  simp [form_eq,dotProduct,Fin.sum_univ_succ,Twisted.Pole.axis,zonal];poly_close

lemma xx (i : Side) {t : ℝ} (ht : regular t) (x : ℝ) (q r : Label) (θ : ℝ)
    (hh : width.χ x ≠ 0 → ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    let w := Lift.angular a p ((D).chart t q) ((D).point t q) ((D).X t q)
    width.χ x * form L (A t q).val (x*(f.F i (A t q).val).re) w w =
      width.χ x * (L * roundClairaut r ^ 2 + x*f.rotated i θ r.val) := by
  dsimp only
  by_cases hz : width.χ x = 0
  · simp only [hz,zero_mul]
  have hb := hh hz 0
  rw [start,start] at hb
  rw [Lift.angular_X ha hf hi ht (hh hz)]
  rw [hb]
  simp only [spinI,form_rot,axis_eq,f.equiv]
  rfl

lemma tx (i : Side) {t : ℝ} (ht : regular t) (x : ℝ) (q : Label)
    (hh : width.χ x ≠ 0 → ∀ᶠ s in 𝓝 t, A s q = A t q) (w : Pair) :
    width.χ x * form L (A t q).val (x*(f.F i (A t q).val).re)
      (Lift.angular a p ((D).chart t q) ((D).point t q) ((D).T t q)) w = 0 := by
  by_cases hz : width.χ x = 0
  · simp only [hz,zero_mul]
  rw [Lift.angular_T ha hf hi ht q (hh hz),map_zero]
  simp

lemma supports {t : ℝ} (ht : regular t) (he : Ends A G) (q : Label) :
    (width.χ t ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-G.l q.val) (flow a p s q)) ∧
    (width.χ (Real.pi-t) ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-G.r (G.Q q).val) (flow a p s (G.Q q))) := by
  constructor
  · intro h
    have h' : t < 1/2 := by
      by_contra! h'
      exact h (width.far (show 2*(1/8) ≤ t from by linarith))
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds h'] with s hs hr
      rw [he.left s hs hr,he.left t ht h']
    · intro s
      rw [he.left t ht h',G.leftInv]
  · intro h
    have h' : Real.pi-1/2 < t := by
      by_contra! h'
      exact h (width.far (show 2*(1/8) ≤ Real.pi-t from by linarith))
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds h'] with s hs hh
      rw [he.right s hs hh,he.right t ht h']
    · intro s
      rw [he.right t ht h',G.commutes,G.rightInv]

lemma pulls {d : Data} (hb : d.b = (D)) (hk : d.kBand = f.tensor L a p)
    (he : Ends A G) : width.Pulls (f.lo L G) (f.hiPole L G) d := by
  have h (Y : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
      (D).pull (f.tensor L a p) (D).T Y t q = 0 := by
    obtain ⟨hl,hr⟩ := supports G ht he q
    rw [f.pull L ha hf hi t q ht,pair_eval,
      f.tx L ha hf hi .minus ht t q (fun h => (hl h).1),
      f.tx L ha hf hi .plus ht (Real.pi-t) q (fun h => (hr h).1),zero_add]
  constructor
  · intro t q ht
    obtain ⟨hl,hr⟩ := supports G ht he q
    rw [hb,hk,f.pull L ha hf hi t q ht,pair_eval,
      f.xx L ha hf hi .minus ht t q q (G.l q.val) (fun h => (hl h).2),
      f.xx L ha hf hi .plus ht (Real.pi-t) q (G.Q q) (G.r (G.Q q).val) (fun h => (hr h).2),
      left_val,left_jet,right_val,right_jet]
  · intro t q ht
    rw [hb,hk]; exact h _ t q ht
  · intro t q ht
    rw [hb,hk]; exact h _ t q ht

end Twisted.Schedule.Spin.BandJet.Bundle

/- A simultaneous band tensor for every member of the selected sequence. -/
namespace Twisted.Schedule.Spin
open Glide Resonant BandRealization Filter Topology

namespace Plan
variable {n : ℕ} {u ρ C : ℝ} {p : Choice} (x : Plan n u ρ C p)

def normalJet : BandJet.Bundle := BandJet.bundle x.hu x.hρ x.profile
def band := x.normalJet.tensor x.L (u^2) (amplitude n)

theorem band_variation : Atlas.Variation x.band :=
  x.normalJet.variation x.L (sq_pos_of_pos x.hu) (amplitude n)

end Plan

namespace Adaptive.Active
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active) (n : ℕ)

def band (_e : Y.Active) (n : ℕ) : Atlas.Tensor := (Y.x n).band

include e in
theorem band_variation : Atlas.Variation (e.band n) := (Y.x n).band_variation

def ends : Gluing (u^2) (amplitude n) := (Y.x n).tiltData (bound Y n)

def lower (_e : Y.Active) (n : ℕ) : Pole := (Y.x n).normalJet.lo (Y.x n).L (ends (Y:=Y) n)

def upper (_e : Y.Active) (n : ℕ) : Pole := (Y.x n).normalJet.hiPole (Y.x n).L (ends (Y:=Y) n)

variable {T : Tensors}

theorem band_pulls (hT : T.k n = e.band n) :
    BandJet.width.Pulls (e.lower n) (e.upper n) (datum e T n) :=
  (Y.x n).normalJet.pulls (Y.x n).L (ends (Y:=Y) n) (sq_pos_of_pos Y.hu)
    (e.diffeo n).1 (e.diffeo n).2 rfl hT
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))

theorem upper_K (q : Label) :
    (e.upper n).K q.val =
      (Y.x n).L * roundClairaut ((Y.x n).G (1/(Y.x n).L) q) ^ 2 := by
  rw [upper,BandJet.Bundle.right_val]
  change _ * roundClairaut ((Y.x n).glue 2 q) ^ 2 = _
  rw [(Y.x n).glue_right le_rfl]
  exact congrArg (fun x : ℝ => (Y.x n).L * x ^ 2) (conserved _ _ _ _)

def sample (Y : Adaptive u ρ B Q) (n : ℕ) (i : Side) (q : Label) (t : ℝ) :=
  (Y.x n).normalJet.rotated i ((Y.x n).normShift i (Y.τ n) q.val)
    (flow (u^2) (amplitude n) t q).val

theorem lower_J (q : Label) (t : ℝ) :
    (e.lower n).J ((e.chart n).φ t q).val = sample Y n .minus q t := by
  change (e.lower n).J (flow (u^2) (amplitude n) t q).val = _
  rw [lower,BandJet.Bundle.left_jet,Gluing.leftInv]
  rfl

theorem upper_J (q : Label) (t : ℝ) :
    (e.upper n).J ((e.chart n).φ t q).val =
    sample Y n .plus ((Y.x n).G (1/(Y.x n).L) q) (Real.pi/4+t) := by
  change (e.upper n).J (flow (u^2) (amplitude n) t q).val = _
  rw [upper,BandJet.Bundle.right_jet,Gluing.commutes,Gluing.rightInv]
  let x := Y.x n
  change x.normalJet.rotated .plus ((ends (Y:=Y) n).r (x.glue 2 q).val)
      (flow _ _ t (x.glue 2 q)).val = _
  rw [x.glue_right le_rfl,Gluing.rightInv,←flow_add (sq_pos_of_pos Y.hu),add_comm t]
  rfl

end Adaptive.Active
end Twisted.Schedule.Spin

set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide Weighted LeafChart Filter Topology Hopf Hopf.AngularCharts LabelExtension
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
  (e : Y.Active) (ε b : ℕ → ℝ) (P : ℕ → Probe.Domain → Probe)

def tensors : Tensors := ⟨fun n => e.background n (ε n) (b n),e.band,P⟩

local notation "dy" => (datum e (e.tensors ε b P))

end Twisted.Schedule.Spin.Adaptive.Active

/- Physical longitude modes have conjugate nontrivial return multipliers. -/
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant BandRealization
section
variable {n : ℕ} {p : Choice} {ρ u : ℝ}

lemma translate (hu : 0 < u) (n : ℕ) (q : Label) (t : ℝ) :
    flow (u^2) (amplitude n) (t + τ (u^2) (amplitude n) q) q =
      L (angle (u^2) (amplitude n) q) (flow (u^2) (amplitude n) t q) := by
  rw [flow_add (sq_pos_of_pos hu),turn,flow_left (sq_pos_of_pos hu)]
  rfl

lemma off (hu : 0 < u) (hρ : 0 < ρ) (hd : u < ρ/2)
    (P : Profiles (n+3) p ρ u) (i : Side) (q : Label) (ζ θ s : ℝ)
    (hq : |roundClairaut q| < u) :
    PoleData i (p.angular ρ (roundClairaut q) ζ)
      (fun t => (wave (-θ) * field P i (flow (u^2) (amplitude n) (s+t) q).val).re) := by
  let f := fun t => (flow (u^2) (amplitude n) (s+t) q).val
  let r := angle (u^2) (amplitude n) q
  let T := τ (u^2) (amplitude n) q
  let z := wave (order n*r)
  have ho : Odd (order n) := ⟨n+2,by rw [order_eq];omega⟩
  have hn : z ≠ 1 := by
    intro h
    have h' := (phase_odd _ ho (Glide.δ (u^2) (amplitude n) q)).symm.trans h
    have he := ((high_modes n (sq_pos_of_pos hu)).2 q).mp h'
    nlinarith [sq_abs (roundClairaut q), abs_nonneg (roundClairaut q)]
  have hs (t : ℝ) : f (t+T) = left r (f t) := by
    unfold f T
    rw [← add_assoc,translate hu]
    rfl
  let U := fun t => wave (-θ) * (pos n (f t) * P.f i true (h (f t)))
  let V := fun t => wave (-θ) * (neg n (f t) * P.f i false (h (f t)))
  apply PoleData.nonresonant (τ := T) (ρ := z) (U := U) (V := V)
  · rw [Choice.angular_size,cutoff_left hρ (hq.trans hd).le];norm_num
  · exact hn
  · exact phase_norm _
  · intro t
    unfold U z
    rw [hs,pos_left,h_left]
    poly_close
  · intro t
    unfold V z
    rw [hs,neg_left,h_left,← conj_wave (order n*r)]
    change _ = conj _ * _
    poly_close
  · intro t
    rw [field,mul_add,Complex.add_re]

lemma period_field (hu : 0 < u) (P : Profiles (n+3) p ρ u) (i : Side)
    (q : Label) (hq : u^2 ≤ roundClairaut q ^ 2) :
    Function.Periodic (fun t => field P i (flow (u^2) (amplitude n) t q).val)
      (τ (u^2) (amplitude n) q) := by
  let b := angle (u^2) (amplitude n) q
  have ho : Odd (order n) := ⟨n+2,by rw [order_eq];omega⟩
  have hw : wave (order n * b) = 1 :=
    (phase_odd _ ho (Glide.δ (u^2) (amplitude n) q)).trans
      (((high_modes n (sq_pos_of_pos hu)).2 q).mpr hq)
  intro t
  dsimp only
  rw [translate hu]
  simp only [L,field,h_left,pos_left,neg_left,← conj_wave]
  simp only [b] at hw
  rw [hw,map_one,one_mul,one_mul]
end

/- At zero target amplitude the actual angle may be tapered. Twisting
   the zero-mean complex signal by the angle discrepancy keeps mean zero. -/

def full (i : Side) (A : Angular) : ℝ := match i with
  | .minus => -(3 * arcsin A.frame.s) + A.ε * Band.dp A.frame A.x A.y
  | .plus => arcsin A.frame.s + A.ε * Band.dq A.frame A.x A.y

lemma project (b x c s : ℝ) (Z : ℂ) (hc : cos b = c) (hs : sin b = s) :
    (wave (-(b+x)) * Z).re = projected c s x Z.re Z.im := by
  simp [wave_eq,-Complex.ofReal_cos,-Complex.ofReal_sin,cos_add,sin_add,hc,hs,projected]
  poly_close

lemma rotate (i : Side) (A : Angular) (hA : 0 < A.frame.c) (Z : ℂ) :
    (wave (-full i A) * Z).re = rotated A i Z.re Z.im := by
  have hc : cos (arcsin A.frame.s) = A.frame.c := by
    rw [cos_arcsin,show 1-A.frame.s^2 = A.frame.c^2 from by linarith [A.frame.circle],
      sqrt_sq hA.le]
  have hs : sin (arcsin A.frame.s) = A.frame.s :=
    sin_arcsin (by nlinarith [A.frame.circle]) (by nlinarith [A.frame.circle])
  cases i
  · apply project
    · rw [cos_neg,cos_three_mul,hc,Band.a,←A.frame.align]
      linear_combination 4*A.frame.c * A.frame.circle
    · rw [sin_neg,sin_three_mul,hs,Band.b,←A.frame.align]
      linear_combination 4*A.frame.s * A.frame.circle
  · exact project _ _ _ _ _ hc hs

lemma full_eq {u ρ t m : ℝ} (ht : 0 < t) (ht' : t < 1) (hd : u < ρ/2)
    (i : Side) (ζ : ℝ) (hm : active ρ m) :
    full i ((smallChoice t ht).angular ρ m ζ) = Normal.argument i u ρ t m ζ := by
  have h₁ : min (1/8) (t/8) = t/8 := min_eq_right (by linarith)
  have h₂ : min (1/2) (t/2) = t/2 := min_eq_right (by linarith)
  cases i <;> by_cases he : m < 0 <;>
    simp only [full,smallChoice,Normal.argument,Normal.taper_one hd hm,Choice.angular,
      Choice.orient,he,Schedule.reverse,Band.ofSmallSin,h₁,h₂,Band.dp,Band.dq,
      Band.a,Band.b,Band.r,Band.t,if_pos,one_mul,neg_mul,mul_neg] <;> simp

lemma project_mean {n : ℕ} {g : ℝ → ℂ} {z : ℂ} {u ρ t m : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hρ : 0 < ρ) (hd : u < ρ/2)
    (i : Side) (ζ : ℝ) (hg : Mean (n+3) g z)
    (hx : z.re = componentX ((smallChoice t ht).angular ρ m ζ) i)
    (hy : z.im = componentY ((smallChoice t ht).angular ρ m ζ) i) :
    PoleData i ((smallChoice t ht).angular ρ m ζ)
      (fun s => (wave (-Normal.argument i u ρ t m ζ) * g s).re) := by
  let A := (smallChoice t ht).angular ρ m ζ
  let v := Normal.argument i u ρ t m ζ
  let D := wave (full i A - v)
  have hc : 0 < A.frame.c := by
    have := (smallChoice_bounds ht).2.2.1
    simp [A,Choice.angular,Choice.orient]
    split <;> exact this
  have hv : D*z = z := by
    by_cases hm : active ρ m
    · have hh : full i A = v := full_eq ht ht' hd i ζ hm
      simp [D,hh,wave]
    · have hz : z = 0 := by
        apply Complex.ext <;> cases i <;>
          simp [hx,hy,componentX,componentY,Choice.angular,inactive hρ hm]
      rw [hz,mul_zero]
  have h := (hg.mul D).poles (by omega) i A (by rw [hv];exact hx) (by rw [hv];exact hy)
  have he (s : ℝ) : rotated A i (D*g s).re (D*g s).im = (wave (-v) * g s).re := by
    have hh : wave (-full i A)*D = wave (-v) := by
      change Level8.phase _ * Level8.phase _ = Level8.phase _
      rw [← Level8.phase_add]; congr 1; poly_close
    rw [← rotate i A hc,← mul_assoc,hh]
  simp_rw [he] at h
  exact h
end Twisted.Schedule.Spin.BandJet

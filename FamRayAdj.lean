import FamPassKoszulBase

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

open ScaledBlocks (Mat perturbation axis scale)
def adj (R : Mat6) : Mat := Matrix.of fun i j =>
  R i.castSucc j.castSucc - (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨
    (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 2) then R 3 5 else 0)

theorem adj_symm (R : Mat6) (h : ∀ i j, R i j = R j i) (i j : Fin 5) :
    adj R i j = adj R j i := by
  simp only [adj,Matrix.of_apply]
  rw [h i.castSucc]
  congr 1
  split <;> split <;> first | rfl | omega

theorem adj_form (R : Mat6) (hs : ∀ i j, R i j = R j i) (v : Vec) :
    adjusted R v v = perturbation (adj R) v := by
  rw [adjusted_apply,add_self_div_two]
  simp [Actual.pair,perturbation,adj,Fin.sum_univ_succ,hs 5 3]
  poly_close

theorem adj_right (R : Mat6) (v : Vec) :
    adjusted R (Probe.undo v) (Probe.undo v) = adjusted (rotated true R) v v := by
  simp [adjusted_apply,Actual.pair,Probe.undo,rotated,Probe.idx,Probe.sign,Fin.sum_univ_succ]
  poly_close

theorem adj_upper (R : Mat6) (i j : Fin 5) (h : i ≤ j) :
    adj R i j = R i.castSucc j.castSucc -
      (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 4) then R 3 5 else 0) := by
  simp only [adj,Matrix.of_apply]
  have h' : ¬ (i = 1 ∧ j = 0) := by omega
  have h'' : ¬ (i = 4 ∧ j = 2) := by omega
  simp [h',h'']

theorem norm_symm (ε r x : ℝ) (o : Angular) (i j : Fin 5) :
    normalized ε r x o i j = normalized ε r x o j i := by
  fin_cases i <;> fin_cases j <;> rfl

def diagScale (f v : ℝ) : I4 → ℝ := ![1,f,v,1]

theorem prod_eq (f v : ℝ) (i : Fin 5) :
    prod (diagScale f v) i.castSucc = factors f v i := by
  fin_cases i <;> simp [prod,diagScale,lead,tail,factors]

theorem raised {f v : ℝ} {a : Point} {R : Mat6}
    (h : ∀ i j, a.raw i j = R i j * prod (diagScale f v) i * prod (diagScale f v) j)
    (i j : Fin 5) (hij : i ≤ j) :
    a.shifted i j = adj R i j * factors f v i * factors f v j := by
  rw [Point.shifted,adj_upper _ _ _ hij,h,h,prod_eq,prod_eq]
  split
  · next hz =>
      rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prod,diagScale,lead,tail,factors] <;> poly_close
  · simp

end Twisted.Inward

/-! Explicit duals of the corrected vertical form, the unnormalized
second tautological form, and the contact form. -/
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Metric10
open End8 (generatorI)
open Gauge9 (generatorJ)

def den (L : X → ℝ) (x : X) := 1 - fderiv ℝ L x (generatorI x)
def width (a p : ℝ) (x : X) := beta a p x (generatorJ x)
def A (L : X → ℝ) (x : X) := (den L x)⁻¹ • generatorI x
def V (a p : ℝ) (L : X → ℝ) (x : X) :=
  (width a p x)⁻¹ • (generatorJ x - alpha a p x (generatorJ x) • field a p x +
    vert a p L x (generatorJ x) • A L x)

def k (L : X → ℝ) (x : X) := 2 / den L x
def m (a p : ℝ) (L : X → ℝ) (x : X) :=
  (omega a p x (generatorJ x) - vert a p L x (generatorJ x) * k L x) / width a p x

variable {a p : ℝ} {L : X → ℝ} (q : Label)

theorem width_eq (a p : ℝ) :
    width a p q.val = 1 + p^2 * quotient a (Glide.W q.val) * (Glide.m q.val)^2 := by
  have h : generatorJ q.val ⬝ᵥ generatorJ q.val = 1 := by
    apply Eq.trans _ q.property
    simp [dotProduct,Fin.sum_univ_succ,generatorJ]
    poly_close
  have h' : radialZ q.val (generatorJ q.val) = -Glide.m q.val := by
    simp [radialZ,generatorJ,Glide.m]
    poly_close
  rw [width,beta,h,h',one_sub_z]
  poly_close

theorem width_pos (a p : ℝ) : 0 < width a p q.val := by
  have hc : 0 ≤ cap a (Glide.W q.val) := Real.smoothTransition.nonneg _
  have hw : 0 ≤ Glide.W q.val := by unfold Glide.W; positivity
  rw [width_eq,quotient]
  positivity

theorem tangent_A (L : X → ℝ) : q.val ⬝ᵥ A L q.val = 0 := by
  have h : q.val ⬝ᵥ generatorI q.val = 0 := by
    simp [generatorI,dotProduct,Fin.sum_univ_succ]
    poly_close
  simp [A,dotProduct_smul,h]

theorem tangent_V (a p : ℝ) (L : X → ℝ) : q.val ⬝ᵥ V a p L q.val = 0 := by
  have h : q.val ⬝ᵥ generatorJ q.val = 0 := by
    simp [generatorJ,dotProduct,Fin.sum_univ_succ]
    poly_close
  simp [V,dotProduct_smul,dotProduct_add,dotProduct_sub,h,tangent_A,
    dotProduct_comm q.val (field _ _ _),field_tangent]

theorem dual_A (a p : ℝ) (hd : den L q.val ≠ 0) :
    vert a p L q.val (A L q.val) = -1 ∧ beta a p q.val (A L q.val) = 0 ∧
    alpha a p q.val (A L q.val) = 0 := by
  have h := forms_smul a p q.val (generatorI q.val) L (den L q.val)⁻¹
  rw [A,h.1,h.2.1,h.2.2,alpha_vertical,beta_vertical,vert,omega_vertical]
  refine ⟨?_,mul_zero _,mul_zero _⟩
  field_simp
  unfold den
  poly_close

theorem k_eq (a p : ℝ) (L : X → ℝ) : k L q.val = -omega a p q.val (A L q.val) := by
  have h := omega_vertical a p q
  rw [k,A,omega] 
  rw [omega] at h
  simp only [Coframe.i,Coframe.j,Coframe.k,dotProduct_smul,smul_eq_mul] at h ⊢
  linear_combination (den L q.val)⁻¹ * h

theorem dual_X (ha : 0 < a) (hs : ContDiff ℝ 1 L)
    (hi : ∀ s q, L (flow a p s q).val = L q.val) :
    vert a p L q.val (field a p q.val) = 0 ∧ beta a p q.val (field a p q.val) = 0 ∧
    alpha a p q.val (field a p q.val) = 1 := by
  exact ⟨by rw [vert,omega_field,flow_invariant_deriv ha hs hi]; norm_num,
    beta_field _ _ _,alpha_field ha p q⟩

theorem dual_V (ha : 0 < a) (hs : ContDiff ℝ 1 L)
    (hi : ∀ s q, L (flow a p s q).val = L q.val) (hd : den L q.val ≠ 0) :
    vert a p L q.val (V a p L q.val) = 0 ∧ beta a p q.val (V a p L q.val) = 1 ∧
    alpha a p q.val (V a p L q.val) = 0 := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := dual_A q a p hd
  obtain ⟨hx₁,hx₂,hx₃⟩ := dual_X q ha hs hi
  let v : Params := (0,generatorJ q.val)
  let f : Params := (0,field a p q.val)
  let d : Params := (0,A L q.val)
  let w := (width a p q.val)⁻¹ • (v - alpha a p q.val (generatorJ q.val) • f +
    vert a p L q.val (generatorJ q.val) • d)
  change gamma a p L q.val w = 0 ∧ Mix.J a p (0,q.val) w = 1 ∧ Mix.K a p (0,q.val) w = 0
  have hg (z : Params) : gamma a p L q.val z = vert a p L q.val z.2 := rfl
  simp only [w,map_smul,map_sub,map_add,smul_eq_mul]
  simp only [hg,Mix.J_apply,Mix.K_apply,
    v,f,d,ha₁,ha₂,ha₃,hx₁,hx₂,hx₃]
  have hw := width_pos q a p
  unfold width at *
  constructor
  · poly_close
  constructor
  · field_simp
    poly_close
  · poly_close

theorem m_eq (a p : ℝ) (L : X → ℝ) : m a p L q.val = omega a p q.val (V a p L q.val) := by
  let B := Mix.I a p (0,q.val)
  have hb (x : X) : B (0,x) = -omega a p q.val x / 2 := rfl
  let v : Params := (0,generatorJ q.val)
  let f : Params := (0,field a p q.val)
  let d : Params := (0,A L q.val)
  have h : (0,V a p L q.val) = (width a p q.val)⁻¹ •
      (v - alpha a p q.val (generatorJ q.val) • f + vert a p L q.val (generatorJ q.val) • d) := by
    ext <;> simp [V,v,f,d]; poly_close
  have hh := hb (V a p L q.val)
  rw [h,map_smul,map_add,map_sub,map_smul,map_smul] at hh
  simp only [v,f,d,hb,smul_eq_mul,omega_field] at hh
  rw [m,k_eq q a p L]
  linear_combination -2*hh

end Twisted.EndFrame

/-! Smooth input data for the two angular velocities in the twisted
coframe. Both the base label and the direction of differentiation
are permitted to vary with the shrinking perturbation. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)

abbrev Signals := ℝ × ℝ × ℝ × ℝ

def signals (a p : ℝ) (L : X → ℝ) (x : X) : Signals :=
  (den L x,width a p x,omega a p x (generatorJ x),vert a p L x (generatorJ x))

def evalInputs (a : ℝ) (z : ℝ × X × X × ℝ × ℝ) : Signals :=
  let w := omega a z.1 z.2.1 z.2.2.1
  (1-z.2.2.2.1,beta a z.1 z.2.1 z.2.2.1,w,w/2+z.2.2.2.2)

theorem inputs_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (evalInputs a) := by
  have hz : ContDiff ℝ 2 (fun z : ℝ × X × X × ℝ × ℝ => (z.1,z.2.1,z.2.2.1)) := by fun_prop
  have hw := (smooth_omega ha 2).comp hz
  exact (contDiff_const.sub contDiff_snd.snd.snd.fst).prodMk
    (((smooth_beta ha 2).comp hz).prodMk
      (hw.prodMk ((hw.div_const 2).add contDiff_snd.snd.snd.snd)))

theorem smooth_I (n : ℕ) : ContDiff ℝ n generatorI := by
  refine contDiff_pi.mpr fun j => ?_
  fin_cases j <;> simp [generatorI] <;> fun_prop

theorem smooth_J (n : ℕ) : ContDiff ℝ n generatorJ := by
  refine contDiff_pi.mpr fun j => ?_
  fin_cases j <;> simp [generatorJ] <;> fun_prop

def readK (z : Signals) := 2 / z.1
def readM (z : Signals) := (z.2.2.1 - z.2.2.2 * readK z) / z.2.1

theorem constant_k (a : ℝ) : (readK ∘ signals a 0 (fun _ => 0)) = fun _ => 2 := by
  funext x
  simp [signals,den,readK]

theorem constant_m (a : ℝ) : (readM ∘ signals a 0 (fun _ => 0)) = fun _ => 0 := by
  funext x
  simp [signals,den,vert,readK,readM]

theorem initial {a : ℝ} (q : Label) : signals a 0 (fun _ => 0) q.val = (1,1,0,0) := by
  have h : omega a 0 q.val (generatorJ q.val) = 0 := by
    simp [omega,Coframe.i,generatorI,generatorJ,dotProduct,Fin.sum_univ_succ]
    poly_close
  simp [signals,h,vert,den,width_eq]

theorem readK_smooth : ContDiffAt ℝ 1 readK (1,1,0,0) :=
  contDiffAt_const.div contDiffAt_fst one_ne_zero

theorem readM_smooth : ContDiffAt ℝ 1 readM (1,1,0,0) :=
  (contDiffAt_snd.snd.fst.sub (contDiffAt_snd.snd.snd.mul readK_smooth)).div
    contDiffAt_snd.fst one_ne_zero

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
  {I : Type*} {f : Filter I} {N : I → ℕ} {z : I → J X} {x : J X}
  (hN : Tendsto N f atTop) (hz : Tendsto z f (𝓝 x))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

def shift (j : Bool) (n : ℕ) := Metric10.l (data Y n) j

include hN hz hs in
theorem moves (j : Bool) :
    Pass.Moves f z x (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)))
      (signals (u^2) 0 (fun _ => 0)) := by
  have hx := Pass.moves_fixed hz (show ContDiff ℝ 2 (id : X → X) from contDiff_id)
  have hi := Pass.moves_fixed hz (smooth_I 2)
  have hj := Pass.moves_fixed hz (smooth_J 2)
  let s : Side := if j then .plus else .minus
  have hI := Pass.dshift_moves Y hN hx hi hs s
  have hJ := Pass.dshift_moves Y hN hx hj hs s
  have he (n : ℕ) : shift Y j n = (Y.x n).normShift s (Y.τ n) := by cases j <;> rfl
  simp_rw [← he] at hI hJ
  have h := ((Pass.moves_const (decays.comp hN)).prod
    (hx.prod (hj.prod (hI.prod hJ)))).map (inputs_smooth (sq_pos_of_pos Y.hu))
  have hs₀ (v : X) : fderiv ℝ (fun _ : X => (0:ℝ)) v = 0 := (hasFDerivAt_const _ v).fderiv
  change Pass.Moves f z x _ (fun y => signals (u^2) 0 (fun _ => 0) y)
  simp only [signals,den,vert,hs₀,ContinuousLinearMap.zero_apply]
  exact h

end Twisted.EndFrame

/-! Transfer through local quotients. In the round limit both angular
velocities are constant even off the sphere, so all directional derivatives
converge to zero. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)

variable {I : Type*} {f : Filter I} {N : I → ℕ} {y : I → Label} {q : Label}
  {v : I → X} {v₀ : X} (hN : Tendsto N f atTop) (hy : Tendsto y f (𝓝 q))
  (hv : Tendsto v f (𝓝 v₀))

theorem transfer {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : I → X → Z} {g : X → Z} {H : Z → ℝ} {b : ℝ}
    (h : Pass.Moves f (fun i => (((y i).val,v i),(0,0))) ((q.val,v₀),(0,0)) F g)
    (hd : ContDiffAt ℝ 1 H (g q.val))
    (he : H ∘ g = fun _ => b) :
    Tendsto (fun i => H (F i (y i).val)) f (𝓝 b) ∧
    Tendsto (fun i => fderiv ℝ (H ∘ F i) (y i).val (v i)) f (𝓝 0) := by
  have ht : Tendsto (fun i => F i (y i).val) f (𝓝 (g q.val)) := h.tends.fst_nhds.fst_nhds
  have hu : Tendsto (fun i => fderiv ℝ (F i) (y i).val (v i)) f
      (𝓝 (fderiv ℝ g q.val v₀)) := h.tends.fst_nhds.snd_nhds
  constructor
  · rw [← show H (g q.val) = b from congrFun he q.val]
    exact hd.continuousAt.tendsto.comp ht
  have hap : Continuous (fun w : (Z →L[ℝ] ℝ) × Z => w.1 w.2) := continuous_fst.clm_apply continuous_snd
  have hh := (hd.fderiv_right (m:=0) (by norm_num)).continuousAt.tendsto.comp ht
  have hl := (hap.tendsto _).comp (hh.prodMk_nhds hu)
  simp only [Function.comp_def] at hl
  have hc : fderiv ℝ H (g q.val) (fderiv ℝ g q.val v₀) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ (hd.differentiableAt le_rfl) (h.limit.differentiable (by norm_num) _),
      he,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  rw [hc] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually (hd.eventually (by norm_num))] with i hi
  rw [fderiv_comp _ (hi.differentiableAt le_rfl) ((h.smooth i).differentiable (by norm_num) _)]
  rfl

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
include hN hy hv in
theorem signal_limits (j : Bool) :
    Pass.Moves f (fun i => (((y i).val,v i),(0,0))) ((q.val,v₀),(0,0))
      (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)))
      (signals (u^2) 0 (fun _ => 0)) :=
  moves Y hN ((((continuous_subtype_val.tendsto q).comp hy).prodMk_nhds hv).prodMk_nhds
    tendsto_const_nhds) (fun i => ⟨y i,rfl⟩) j

include hN hy hv in
theorem angular_limits (j : Bool) :
    Tendsto (fun i => k (shift Y j (N i)) (y i).val) f (𝓝 2) ∧
    Tendsto (fun i => fderiv ℝ (k (shift Y j (N i))) (y i).val (v i)) f (𝓝 0) ∧
    Tendsto (fun i => m (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f (𝓝 0) ∧
    Tendsto (fun i => fderiv ℝ (m (u^2) (amplitude (N i)) (shift Y j (N i))) (y i).val
      (v i)) f (𝓝 0) := by
  have h := signal_limits hN hy hv Y j
  have hk := transfer h (H:=readK) (by rw [initial];exact readK_smooth) (constant_k _)
  have hm := transfer h (H:=readM) (by rw [initial];exact readM_smooth) (constant_m _)
  exact ⟨hk.1,hk.2,hm.1,hm.2⟩

include hN hy in
theorem den_limit (j : Bool) :
    Tendsto (fun i => den (shift Y j (N i)) (y i).val) f (𝓝 1) := by
  have h := signal_limits hN hy (tendsto_const_nhds (x:=(0:X))) Y j
  have ht : Tendsto (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (signals (u^2) 0 (fun _ => 0) q.val)) := h.tends.fst_nhds.fst_nhds
  rw [initial] at ht
  exact ht.fst_nhds

include hN hy in
theorem A_limit (j : Bool) :
    Tendsto (fun i => A (shift Y j (N i)) (y i).val) f (𝓝 (generatorI q.val)) := by
  have ht := ((smooth_I 0).continuous.tendsto q.val).comp
    ((continuous_subtype_val.tendsto q).comp hy)
  simpa only [Function.comp_def,inv_one,one_smul] using
    ((den_limit hN hy Y j).inv₀ one_ne_zero).smul ht

end Twisted.EndFrame

/-! Curvature of the spin connection from its explicit ambient derivative. -/
namespace Twisted.Glide
open Coframe

def radialRate (a p w : ℝ) := 1 + p^2 * cap a w
def rho (a p w : ℝ) := 2 * p^2 * quotient a w / radialRate a p w
def eta (x u : Atlas.X) := m x * k x u + y x * j x u
def weightZ (a p : ℝ) (x : Atlas.X) := rho a p (W x) * z x

def dOmega (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => omega a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => omega a p (x + s • v) u) 0

def gauss (a p : ℝ) (x : Atlas.X) :=
  4 / radialRate a p (W x)^2 +
    8 * z x^2 * deriv (radialRate a p) (W x) / radialRate a p (W x)^3

theorem omega_eta (a p : ℝ) (x u : Atlas.X) :
    omega a p x u = -2 * i x u + weightZ a p x * eta x u := by
  unfold omega weightZ rho radialRate eta
  poly_close

theorem radialRate_pos (a p w : ℝ) : 0 < radialRate a p w :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem radialRate_smooth (a p : ℝ) (n : ℕ) : ContDiff ℝ n (radialRate a p) :=
  contDiff_const.add (contDiff_const.mul (cap_smooth a n))

variable {a : ℝ}

theorem rho_smooth (ha : 0 < a) (p : ℝ) (n : ℕ) : ContDiff ℝ n (rho a p) :=
  (contDiff_const.mul (quotient_smooth ha n)).div (radialRate_smooth _ _ n)
    (fun _ => (radialRate_pos _ _ _).ne')

theorem rho_mul (ha : 0 < a) (p w : ℝ) :
    w * rho a p w = 2 - 2 / radialRate a p w := by
  have hh : quotient a w * w = cap a w := by
    by_cases h : w = 0
    · rw [h,cap_zero ha (by linarith),mul_zero]
    exact div_mul_cancel₀ _ h
  have hd := radialRate_pos a p w
  unfold rho
  field_simp
  unfold radialRate
  linear_combination p^2 * hh

theorem rho_deriv (ha : 0 < a) (p w : ℝ) :
    rho a p w + w * deriv (rho a p) w =
      2 * deriv (radialRate a p) w / radialRate a p w ^ 2 := by
  have hr := ((rho_smooth ha p 1).differentiable (by simp) w).hasDerivAt
  have hA := ((radialRate_smooth a p 1).differentiable (by simp) w).hasDerivAt
  have hx := (hasDerivAt_id' w).fun_mul hr
  have hy := ((hasDerivAt_const w (2:ℝ)).fun_div hA (radialRate_pos a p w).ne').const_sub 2
  have he := (hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
    (rho_mul ha p x).symm)).unique hy
  simpa only [one_mul,zero_mul,zero_sub,neg_div,neg_neg] using he

theorem dir_W (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    HasDerivAt (fun s : ℝ => W (q.val + s • u)) (-4*z q.val*radialZ q.val u) 0 := by
  apply (((dir_y q.val u).fun_pow 2).fun_add ((dir_m q.val u).fun_pow 2)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_smul,add_zero,Y q u hu,M q u hu,Z q u hu]
  poly_close

theorem dir_weightZ (ha : 0 < a) (p : ℝ) (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    HasDerivAt (fun s : ℝ => weightZ a p (q.val + s • u))
      ((2*rho a p (W q.val) - 4*z q.val^2 * deriv (rho a p) (W q.val))*radialZ q.val u) 0 := by
  have hr := ((rho_smooth ha p 1).differentiable (by simp)
    (W (q.val+(0:ℝ) • u))).hasDerivAt.comp 0 (dir_W q u hu)
  apply (hr.fun_mul (dir_z q.val u)).congr_deriv
  simp
  poly_close

theorem dir_I (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => i (x + s • u) v) (i u v) 0 := by
  have he (s : ℝ) : End8.generatorI (x + s • u) =
      End8.generatorI x + s • End8.generatorI u := by
    funext r
    fin_cases r <;> simp [End8.generatorI] <;> poly_close
  simp_rw [i,he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (End8.generatorI u ⬝ᵥ v)).const_add
      (End8.generatorI x ⬝ᵥ v)

def etaPrime (x u v : Atlas.X) :=
  2*radialM x u*k x v + m x*k u v + (2*radialY x u*j x v + y x*j u v)

theorem dir_eta (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => eta (x + s • u) v) (etaPrime x u v) 0 := by
  apply (((dir_m x u).fun_mul (dir_K x u v)).fun_add
    ((dir_y x u).fun_mul (dir_J x u v))).congr_deriv
  simp [etaPrime,j,k]

theorem dir_omega (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) :
    deriv (fun s : ℝ => omega a p (q.val + s • u) v) 0 =
      -2 * i u v + ((2*rho a p (W q.val) - 4*z q.val^2 * deriv (rho a p) (W q.val)) *
        radialZ q.val u * eta q.val v + weightZ a p q.val * etaPrime q.val u v) := by
  simp_rw [omega_eta]
  apply HasDerivAt.deriv
  apply (((dir_I q.val u v).const_mul (-2)).fun_add
    ((dir_weightZ ha p q u hu).fun_mul (dir_eta q.val u v))).congr_deriv
  simp

def area (x u v : Atlas.X) := k x u*j x v - k x v*j x u

theorem i_area (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    i u v = area q.val u v := by
  calc
    _ = (∑ r, q.val r^2) * i u v - (q.val ⬝ᵥ u)*i q.val v + i q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; poly_close
    _ = _ := by
      simp [area,j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      poly_close

theorem dEta (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    etaPrime q.val u v - etaPrime q.val v u = -4 * z q.val * area q.val u v := by
  have hk : k u v = _ := K q u v hu hv
  have hk' : k v u = _ := K q v u hv hu
  have hj : j u v = _ := J q u v hu hv
  have hj' : j v u = _ := J q v u hv hu
  rw [etaPrime,etaPrime,M q _ hu,M q _ hv,Y q _ hu,Y q _ hv,hk,hk',hj,hj',area]
  poly_close

theorem radialZ_eta (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    radialZ q.val u * eta q.val v - radialZ q.val v * eta q.val u =
      W q.val * area q.val u v := by
  rw [Z q _ hu,Z q _ hv,eta,eta,W,area]
  poly_close

theorem gauss_coefficient (ha : 0 < a) (p : ℝ) (x : Atlas.X) :
    -4 + (2*rho a p (W x) - 4*z x^2*deriv (rho a p) (W x))*W x -
      4*z x*weightZ a p x = -gauss a p x * radialRate a p (W x) := by
  have hd := radialRate_pos a p (W x)
  unfold weightZ
  calc
    _ = -4/radialRate a p (W x) -
        8*z x^2*deriv (radialRate a p) (W x) / radialRate a p (W x)^2 := by
      linear_combination 2 * rho_mul ha p (W x) - 4*z x^2 * rho_deriv ha p (W x)
    _ = _ := by
      unfold gauss
      field_simp
      poly_close

theorem cartan_omega (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dOmega a p q.val u v = -gauss a p q.val *
      (alpha a p q.val u * beta a p q.val v - alpha a p q.val v * beta a p q.val u) := by
  rw [coframe_area ha p q u v hu hv]
  change _ = -gauss a p q.val * (radialRate a p (W q.val) * area q.val u v)
  rw [← mul_assoc,← gauss_coefficient ha,dOmega,dir_omega ha p q u v hu, dir_omega ha p q v u hv,
    i_area q u v hu hv, i_area q v u hv hu]
  have h : area q.val v u = -area q.val u v := by unfold area; poly_close
  rw [h]
  linear_combination
    (2*rho a p (W q.val) - 4*z q.val^2*deriv (rho a p) (W q.val)) *
      radialZ_eta q u v hu hv + weightZ a p q.val * dEta q u v hu hv

theorem radialRate_deriv (a p w : ℝ) :
    deriv (radialRate a p) w = p^2 * deriv (cap a) w := by
  exact ((((cap_smooth a 1).differentiable (by simp) w).hasDerivAt.const_mul
    (p^2)).const_add 1).deriv

theorem gauss_round (a : ℝ) (x : Atlas.X) : gauss a 0 x = 4 := by
  simp [gauss,radialRate_deriv,radialRate]

theorem gauss_smooth (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun r : Params => gauss a r.1 r.2) := by
  have hc : ContDiff ℝ n (deriv (cap a)) := by
    apply ContDiff.deriv'
    simpa using cap_smooth a (n+1)
  have hw : ContDiff ℝ n (fun r : Params => W r.2) := (smooth_W n).comp contDiff_snd
  have hr : ContDiff ℝ n (fun r : Params => radialRate a r.1 (W r.2)) :=
    contDiff_const.add ((show ContDiff ℝ n (fun r : Params => r.1^2) by fun_prop).mul
      ((cap_smooth a n).comp hw))
  have he : ContDiff ℝ n (fun r : Params => deriv (cap a) (W r.2)) := hc.comp hw
  have hn (r : Params) : 0 < radialRate a r.1 (W r.2) := radialRate_pos _ _ _
  simp_rw [gauss,radialRate_deriv]
  unfold z
  fun_prop (disch := first | intro r; exact pow_ne_zero _ (hn r).ne' | exact pow_ne_zero _ (hn _).ne')

end Twisted.Glide

/-! The half-curvature is constant on every vertical circle. Its first
derivatives along the other two dual fields tend uniformly to zero. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open End8 (generatorI)
open Gauge9 (generatorJ)

def H (a p : ℝ) (x : X) := gauss a p x / 2

theorem H_smooth (a p : ℝ) (n : ℕ) : ContDiff ℝ n (H a p) :=
  ((gauss_smooth a n).comp (f:=fun x => (p,x))
    (contDiff_const.prodMk contDiff_id)).div_const 2

theorem H_spin (a p s : ℝ) (q : Label) : H a p (End8.spinI s q).val = H a p q.val := by
  have hz : Glide.z (End8.spinI s q).val = Glide.z q.val := z_I s q.val
  have hw : Glide.W (End8.spinI s q).val = Glide.W q.val := by
    rw [← one_sub_z,hz,one_sub_z]
  simp only [H,gauss,hz,hw]

theorem A_H (a p : ℝ) (L : X → ℝ) (q : Label) :
    fderiv ℝ (H a p) q.val (A L q.val) = 0 := by
  have hd : HasDerivAt (fun s => (End8.spinI s q).val) (generatorI q.val) 0 :=
    (Geo.framePath_hasDerivAt 0 q 2).snd
  have ht : HasFDerivAt (H a p) (fderiv ℝ (H a p) q.val) (End8.spinI 0 q).val := by
    rw [End8.spinI_zero]
    exact ((H_smooth a p 1).differentiable le_rfl _).hasFDerivAt
  have he := ht.comp_hasDerivAt 0 hd
  simp only [Function.comp_def,H_spin] at he
  rw [A,map_smul,he.unique (hasDerivAt_const _ _),smul_zero]

variable {I : Type*} {f : Filter I} {N : I → ℕ} {y : I → Label} {q : Label}
  {v : I → X} {v₀ : X} (hN : Tendsto N f atTop) (hy : Tendsto y f (𝓝 q))
  (hv : Tendsto v f (𝓝 v₀))

include hN hy hv in
theorem H_limit (a : ℝ) :
    Tendsto (fun i => H a (amplitude (N i)) (y i).val) f (𝓝 2) ∧
    Tendsto (fun i => fderiv ℝ (H a (amplitude (N i))) (y i).val (v i)) f (𝓝 0) := by
  have hz : Tendsto (fun i => (((y i).val,v i),((0:X),(0:X)))) f (𝓝 ((q.val,v₀),(0,0))) :=
    (((continuous_subtype_val.tendsto q).comp hy).prodMk_nhds hv).prodMk_nhds tendsto_const_nhds
  have h := (Pass.moves_const (decays.comp hN)).prod
    (Pass.moves_fixed hz (show ContDiff ℝ 2 (id : X → X) from contDiff_id))
  have hc : ContDiff ℝ 1 (fun z : Params => H a z.1 z.2) := (gauss_smooth a 1).div_const 2
  exact transfer h hc.contDiffAt (by funext x; norm_num [H,gauss_round])

include hN hy in
theorem U_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => field a (amplitude (N i)) (y i).val) f (𝓝 (field a 0 q.val)) := by
  simpa only [Function.comp_def] using ((field_smooth ha 0).continuous.tendsto _).comp
    ((decays.comp hN).prodMk_nhds ((continuous_subtype_val.tendsto q).comp hy))

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)
include hN hy in
theorem V_limit (j : Bool) :
    Tendsto (fun i => V (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (generatorJ q.val)) := by
  have h := signal_limits hN hy (tendsto_const_nhds (x:=(0:X))) Y j
  have ht : Tendsto (fun i => signals (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val) f
      (𝓝 (signals (u^2) 0 (fun _ => 0) q.val)) := h.tends.fst_nhds.fst_nhds
  rw [initial] at ht
  have hw : Tendsto (fun i => width (u^2) (amplitude (N i)) (y i).val) f (𝓝 1) :=
    ht.snd_nhds.fst_nhds
  have hv : Tendsto (fun i =>
      vert (u^2) (amplitude (N i)) (shift Y j (N i)) (y i).val (generatorJ (y i).val)) f
      (𝓝 0) := ht.snd_nhds.snd_nhds.snd_nhds
  have ha := sq_pos_of_pos Y.hu
  have hy' := (continuous_subtype_val.tendsto q).comp hy
  have hj := ((smooth_J 0).continuous.tendsto _).comp hy'
  have hα := ((smooth_alpha ha 0).continuous.tendsto _).comp
    ((decays.comp hN).prodMk_nhds (hy'.prodMk_nhds hj))
  have hz : alpha (u^2) 0 q.val (generatorJ q.val) = 0 := by
    simp [alpha,dotProduct,Fin.sum_univ_succ,generatorJ]
    poly_close
  simp only [Function.comp_def,hz] at hα
  have hl := (hw.inv₀ one_ne_zero).smul
    ((hj.sub (hα.smul (U_limit hN hy ha))).add (hv.smul (A_limit hN hy Y j)))
  simpa only [V,Function.comp_def,zero_smul,sub_zero,add_zero,inv_one,one_smul] using hl

end Twisted.EndFrame

/-! A single bound for both corrections, both inward ends, and every
unit label. No relation between the gluing and the collar radius is used. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Glide Filter Topology Schedule Spin Return7.Jets
open Inward (origin)

def angular (a p : ℝ) (L : X → ℝ) (q : Label) : Inward.Angular :=
  ![H a p q.val,
    fderiv ℝ (H a p) q.val (V a p L q.val),
    fderiv ℝ (H a p) q.val (field a p q.val),
    k L q.val,
    fderiv ℝ (k L) q.val (A L q.val),
    fderiv ℝ (k L) q.val (V a p L q.val),
    m a p L q.val]

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} (Y : Adaptive u ρ B F)

theorem angular_limit (j : Bool) (q : Label) :
    Tendsto (fun z : ℕ × Label =>
      angular (u^2) (amplitude z.1) (shift Y j z.1) z.2) (atTop ×ˢ 𝓝 q) (𝓝 origin) := by
  have hn : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  have hq : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have hv := V_limit hn hq Y j
  have hu := U_limit hn hq (sq_pos_of_pos Y.hu)
  have h₁ := H_limit hn hq hv (u^2)
  have h₂ := H_limit hn hq hu (u^2)
  have h₃ := angular_limits hn hq (A_limit hn hq Y j) Y j
  have h₄ := angular_limits hn hq hv Y j
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h₁.1
  · exact h₁.2
  · exact h₂.2
  · exact h₃.1
  · exact h₃.2.1
  · exact h₄.2.1
  · exact h₄.2.2.1

theorem angular_eventual : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j (q : Label),
    angular (u^2) (amplitude n) (Metric10.l (data Y n) j) q ∈ Metric.ball origin δ := by
  intro δ hδ
  apply eventually_all.mpr
  intro j
  apply eventually_all_labels
  exact fun q => (angular_limit Y j q).eventually (Metric.ball_mem_nhds _ hδ)

theorem den_eventual : ∀ᶠ n in atTop, ∀ j (q : Label), 0 < den (shift Y j n) q.val := by
  apply eventually_all.mpr
  intro j
  apply eventually_all_labels
  exact fun q => (den_limit tendsto_fst tendsto_snd Y j).eventually_const_lt zero_lt_one

end Twisted.EndFrame

/-! Smooth polar coordinates on a punctured affine chart. The physical
spin label is read before the angle correction at each pole. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open TiltBound (depth)
open Metric10 (dQ Q)

variable {a p : ℝ} (G : Gluing a p) (j : Bool)

def change (z : Params) : Params := (depth j z.1, if j then G.R z.2 else z.2)
theorem change_smooth : ContDiff ℝ ∞ (change G j) := by
  cases j
  · exact contDiff_id
  · exact (contDiff_const.sub contDiff_fst).prodMk
      ((contDiff_infty.mpr G.mapSmooth).comp contDiff_snd)

theorem change_eq (t : ℝ) (q : Label) :
    change G j (t,q.val) = (depth j t,(Q G j q).val) := by
  cases j
  · rfl
  · exact Prod.ext rfl (G.restrict q)

theorem change_diff (t : ℝ) (q : Label) (v : Params) :
    fderiv ℝ (change G j) (t,q.val) v = (radial j v.1,dQ G j q v.2) := by
  cases j
  · change fderiv ℝ (id : Params → Params) _ _ = _
    rw [fderiv_id]
    rfl
  · have h : HasFDerivAt (𝕜:=ℝ) (Prod.fst : Params → ℝ) _ (t,q.val) := hasFDerivAt_fst
    have h' : HasFDerivAt (𝕜:=ℝ) (Prod.snd : Params → X) _ (t,q.val) := hasFDerivAt_snd
    have hh := (h.const_sub Real.pi).prodMk
      ((((G.mapSmooth 1).differentiable le_rfl q.val).hasFDerivAt).comp (t,q.val) h')
    exact DFunLike.congr_fun hh.fderiv v

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
  (n : ℕ) (j : Bool) (c : Chart) {x : X}

def pole : X → Params := change (data Y n) j ∘ inverseMap (e.A n) c

theorem pole_smooth (hw : Atlas.w x ≠ 0) : ContDiffAt ℝ ∞ (pole e n j c) x :=
  (change_smooth _ _).contDiffAt.comp _ (inverseMap_smooth (e.diffeo n).2 c hw)

theorem pole_eq (hw : Atlas.w x ≠ 0) :
    pole e n j c x = (depth j (time c x),(Q (data Y n) j (inverseLabel (e.A n) c x hw)).val) := by
  rw [pole,Function.comp_apply,inverseMap_eq _ _ hw,change_eq]

theorem pole_diff (hw : Atlas.w x ≠ 0) (v : X) :
    let z := fderiv ℝ (inverseMap (e.A n) c) x v
    fderiv ℝ (pole e n j c) x v =
      (radial j z.1,dQ (data Y n) j (inverseLabel (e.A n) c x hw) z.2) := by
  rw [pole,fderiv_comp _ ((change_smooth _ _).differentiable (by simp) _)
    ((inverseMap_smooth (e.diffeo n).2 c hw).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,inverseMap_eq _ _ hw,change_diff]

theorem pole_tangent (hw : Atlas.w x ≠ 0) (v : X) :
    (pole e n j c x).2 ⬝ᵥ (fderiv ℝ (pole e n j c) x v).2 = 0 := by
  obtain ⟨s,hs,hd,_⟩ := Metric10.read_path (e.diffeo n).2 c hw v
  have h := Metric10.path_tangent (Metric10.dQ_path (data Y n) j hd)
  rw [hs] at h
  rw [pole_eq e n j c hw,pole_diff e n j c hw]
  exact h

theorem pole_read {t : ℝ} (ht : regular t) (q : Label)
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    pole e n j c x = (depth j t,(Q (data Y n) j q).val) := by
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  rw [pole,Function.comp_apply,h.inverseMap_recover (q:=q) ht hp,change_eq]

theorem pole_regular (hw : Atlas.w x ≠ 0) : regular (pole e n j c x).1 := by
  rw [pole_eq e n j c hw]
  cases j
  · exact time_regular c hw
  · exact Gauge9.reflected_regular (time_regular c hw)

def strip (j : Bool) (c : Chart) (x : X) : Prop := Atlas.w x ≠ 0 ∧ depth j (time c x) < 1

theorem strip_near (hx : strip j c x) : ∀ᶠ y in 𝓝 x, strip j c y := by
  have h : Continuous (depth j) := by unfold depth; cases j <;> simp <;> fun_prop
  exact (w_smooth.continuous.continuousAt.eventually_ne hx.1).and
    ((h.continuousAt.comp (time_smooth c hx.1).continuousAt).eventually (gt_mem_nhds hx.2))

end Twisted.EndFrame

/-! The unnormalized angular coframe is nonsingular on the sphere and
its three explicitly calculated dual fields form the angular frame. -/
namespace Twisted.EndFrame
open Atlas Glide Filter Topology
open End8 (generatorI)
open Gauge9 (generatorJ)
variable {a p : ℝ} {L : X → ℝ}

def read (a p : ℝ) (L : X → ℝ) (y : X) : Params →ₗ[ℝ] X where
  toFun z := ![z.1,-Metric10.gamma a p L y z,Mix.J a p (0,y) z,Mix.K a p (0,y) z]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro c u; funext i; fin_cases i <;> simp

theorem read_apply (a p : ℝ) (L : X → ℝ) (y : X) (z : Params) :
    read a p L y z = ![z.1,-vert a p L y z.2,beta a p y z.2,alpha a p y z.2] := rfl

theorem read_smooth (ha : 0 < a) (p : ℝ) (hs : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun w : X × Params => read a p L w.1 w.2) := by
  have hw : ContDiff ℝ ∞ (fun w : X × Params => (p,w.1,w.2.2)) := by fun_prop
  have hγ := ((contDiff_infty.mpr (smooth_omega ha)).comp hw).div_const 2
  have hd := ((hs.fderiv_right (m:=∞) (by simp)).comp
    (f:=fun z : X × Params => z.1) contDiff_fst).clm_apply contDiff_snd.snd
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_snd.fst
  · exact (hγ.add hd).neg
  · exact (contDiff_infty.mpr (smooth_beta ha)).comp hw
  · exact (contDiff_infty.mpr (smooth_alpha ha)).comp hw

def dirs (a p : ℝ) (L : X → ℝ) (y : X) : I4 → Params :=
  ![(1,0),(0,A L y),(0,V a p L y),(0,field a p y)]

theorem dirs_tangent (a p : ℝ) (L : X → ℝ) (q : Label) (i : I4) :
    q.val ⬝ᵥ (dirs a p L q.val i).2 = 0 := by
  fin_cases i
  · exact dotProduct_zero _
  · exact tangent_A q L
  · exact tangent_V q a p L
  · exact (dotProduct_comm _ _).trans (field_tangent a p q)

variable (ha : 0 < a) (hs : ContDiff ℝ 1 L) (hi : ∀ s q, L (flow a p s q).val = L q.val)
    (q : Label) (hd : den L q.val ≠ 0)

include ha hs hi hd in
theorem read_dirs (i : I4) : read a p L q.val (dirs a p L q.val i) = Atlas.e i := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := dual_A q a p hd
  obtain ⟨hv₁,hv₂,hv₃⟩ := dual_V q ha hs hi hd
  obtain ⟨hx₁,hx₂,hx₃⟩ := dual_X q ha hs hi
  have hz : read a p L q.val (1,0) = Atlas.e 0 := by
    funext i
    fin_cases i <;> simp [read_apply,vert,alpha,beta,omega,Coframe.i,Coframe.j,Coframe.k,
      radialZ,Atlas.e]
  fin_cases i
  · exact hz
  all_goals
    funext i
    fin_cases i <;> simp [dirs,read_apply,ha₁,ha₂,ha₃,hv₁,hv₂,hv₃,hx₁,hx₂,hx₃,Atlas.e]

include ha hs hi hd in
theorem read_kernel {z : Params} (ht : q.val ⬝ᵥ z.2 = 0)
    (hz : read a p L q.val z = 0) : z = 0 := by
  have h₀ : z.1 = 0 := congrFun hz 0
  obtain ⟨d,r,s,h⟩ := Metric10.tangent_axes a p q z ht
  rw [h₀,zero_smul,zero_add] at h
  rw [h,map_add,map_add,map_smul,map_smul,map_smul] at hz
  have hX : read a p L q.val (0,field a p q.val) = Atlas.e 3 := read_dirs ha hs hi q hd 3
  have hI : read a p L q.val (0,generatorI q.val) =
      ![0,den L q.val,0,0] := by
    rw [read_apply]
    simp [beta_vertical,alpha_vertical,den,vert,omega_vertical]
    poly_close
  rw [hX,hI,read_apply] at hz
  have hs' : s = 0 := by
    have h' := congrFun hz 2
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h'
    simp [Atlas.e] at h'
    exact h'.resolve_right (width_pos q a p).ne'
  rw [hs',zero_smul,add_zero] at hz
  have hr : r = 0 := by
    have h' := congrFun hz 1
    simp [Atlas.e] at h'
    exact h'.resolve_right hd
  have hd' : d = 0 := by simpa [hr,Atlas.e] using congrFun hz 3
  simp [h,hs',hr,hd']

include ha hs hi hd in
theorem read_unique {z v : Params} (hz : q.val ⬝ᵥ z.2 = 0) (hv : q.val ⬝ᵥ v.2 = 0)
    (h : read a p L q.val z = read a p L q.val v) : z = v := by
  apply sub_eq_zero.mp
  exact read_kernel ha hs hi q hd (by simp [dotProduct_sub,hz,hv]) (by rw [map_sub,h,sub_self])

end Twisted.EndFrame

/-! A smooth affine lift from the polar metric coframe. Its columns do
not use the flattening width or the exponent. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide Filter Topology Schedule Spin
open Pass (coLinear coMatrix invColumn)
open Weighted (Probe)

section Linear
variable (a p : ℝ) (L : X → ℝ) (P : X → Params)
def coframe (x : X) : X →ₗ[ℝ] X :=
  (read a p L (P x).2).comp (fderiv ℝ P x).toLinearMap

def columns (x : X) (i : I4) := coframe a p L P x (Pi.single i 1)
def lift : Fields := fun i x => invColumn (columns a p L P x) (Atlas.e i)

theorem matrix_eq (x : X) : coLinear (columns a p L P x) = coframe a p L P x :=
  (Pass.coLinear_unique (fun _ => rfl)).symm

variable {a L P} {x : X} (ha : 0 < a) (hl : ContDiff ℝ ∞ L)
    (hp : ContDiffAt ℝ ∞ P x)
    (hi : Function.Injective (coframe a p L P x))

include hi in
theorem det : (coMatrix (columns a p L P x)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  rw [← matrix_eq] at hi
  exact hi

include hi in
theorem coframe_lift (i : I4) :
    coframe a p L P x (lift a p L P i x) = Atlas.e i := by
  rw [← matrix_eq]
  exact Pass.column_spec (det p hi) _

include ha hl hp hi in
theorem lift_smooth (i : I4) : ContDiffAt ℝ ∞ (lift a p L P i) x := by
  have hc (w : X) : ContDiffAt ℝ ∞ (fun y => coframe a p L P y w) x :=
    (read_smooth ha p hl).contDiffAt.comp (f:=fun y => ((P y).2,fderiv ℝ P y w))
      x (hp.snd.prodMk ((hp.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const))
  apply contDiffAt_infty.mpr
  intro k
  have he (r s : I4) : ContDiffAt ℝ k (fun y => coMatrix (columns a p L P y) r s) x :=
    contDiffAt_pi.mp (contDiffAt_infty.mp (hc (Pi.single s 1)) k) r
  have hm := Atlas.inverse_contDiffAt (M:=fun y => coMatrix (columns a p L P y)) he (det p hi)
  refine contDiffAt_pi.mpr fun r => ?_
  unfold lift invColumn Matrix.mulVec dotProduct
  exact ContDiffAt.sum fun s _ => (hm r s).mul contDiffAt_const

end Linear

def scale (ε r x : ℝ) (v : X) : X :=
  ![v 0,Real.sqrt (Background.fSquared x)*v 1,Real.sqrt (Metric10.coeff ε r x)*v 2,v 3]

theorem scale_read (a p ε r x : ℝ) (L : X → ℝ) (q : Label) (v : Params) :
    scale ε r x (read a p L q.val v) = coords a p ε r x L q v.1 v.2 := by
  simp [read_apply,scale,coords]

variable {u ρ B : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
    (n : ℕ) (j : Bool) (c : Chart) {x : X}

def E : Fields := lift (u^2) (amplitude n) (shift Y j n) (pole e n j c)
def C := coframe (u^2) (amplitude n) (shift Y j n) (pole e n j c)

theorem scale_C (ho : Pass.Oriented Y n) (hx : strip j c x) (ε r : ℝ) (v : X) :
    scale ε r (pole e n j c x).1 (C e n j c x v) = frame j (e.basis n ε r c x v) := by
  let q := inverseLabel (e.A n) c x hx.1
  have h := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  rw [basis e n ε r (time_regular c hx.1) q (ho _ _) j hx.2.le (h.cover c hx.1).2 v]
  simp only [C,coframe,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    pole_eq e n j c hx.1,pole_diff e n j c hx.1,scale_read]
  rfl

theorem injective (ho : Pass.Oriented Y n) (hx : strip j c x) :
    Function.Injective (C e n j c x) := by
  intro v w he
  apply sub_eq_zero.mp
  by_contra hne
  have hm := e.background_metric n (ε:=1) (b:=1) one_pos one_pos
  have hp := hm.definite c x _ hne
  have ha := sq_pos_of_pos Y.hu
  have hg := Metric10.normalized ha (data Y n) (e.diffeo n).2 (ε:=1) (b:=1) one_pos one_pos ho
  have heq : C e n j c x (v-w) = 0 := by rw [map_sub,he,sub_self]
  have hz : frame j (e.basis n 1 1 c x (v-w)) = 0 := by
    rw [← scale_C e n j c ho hx,heq]
    funext i
    fin_cases i <;> simp [scale]
  have hh : PureTrace.dot (e.basis n 1 1 c x (v-w)) (e.basis n 1 1 c x (v-w)) =
      eval (e.background n 1 1) c x (v-w) (v-w) := hg.metric _ _ _ _
  have hf (z : X) : PureTrace.dot (frame j z) (frame j z) = PureTrace.dot z z := by
    cases j
    · rfl
    · exact Probe.turn_metric _ _
  rw [← hh,← hf,hz] at hp
  simp [PureTrace.dot] at hp

end Twisted.EndFrame

/-! The polar radial block in a moving frame. Only the brackets with the
radial direction and the radial components of the other brackets enter. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology

def Normal (B : Brackets) (y : X) :=
  ∀ i j : I4, B 0 i j y = 0 ∧ B i 0 j y = 0 ∧ B i j 0 y = 0

def block (F b c d : X → ℝ) : Entries :=
  ![![fun _ => 1,0,0,0],![0,F,0,0],![0,0,b,c],![0,0,c,d]]

def lengths (F b : X → ℝ) : Lengths := ![fun _ => 1,F,b,fun _ => 1]

def horiz (x P Q R : X → ℝ) : Entries :=
  ![![0,0,0,0],![0,0,0,0],![0,0,fun y => x y*P y,fun y => x y*Q y],
    ![0,0,fun y => x y*Q y,fun y => x y*R y]]

def pencil (F b x P Q R : X → ℝ) (s : ℝ) :=
  block F (fun y => b y+s*(x y*P y)) (fun y => s*(x y*Q y)) (fun y => 1+s*(x y*R y))

variable {E : Fields} {B : Brackets} {p : X} {F b c d x P Q R : X → ℝ}
    {g k : Tensor} {a : Chart}

theorem reads_pencil (hg : Reads g a E (diag (lengths F b)) p)
    (hk : Reads k a E (horiz x P Q R) p) (s : ℝ) :
    Reads (family g k 0 s) a E (pencil F b x P Q R s) p := by
  filter_upwards [hg,hk] with y hy hz i j
  have he : eval 0 a y (E i y) (E j y) = 0 := by simp [eval]
  rw [eval_family,hy,hz,he]
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;> simp [pencil,block,horiz,diag,lengths]

theorem row_zero (F b c d : X → ℝ) (i : I4) :
    block F b c d 0 i = (fun _ => if i = 0 then 1 else 0) := by
  fin_cases i <;> rfl

theorem col_zero (F b c d : X → ℝ) (i : I4) :
    block F b c d i 0 = (fun _ => if i = 0 then 1 else 0) := by
  fin_cases i <;> rfl

variable (E : Fields) (h : Normal B p) (F b c d : X → ℝ)
local notation "M" => (block F b c d)
include h in
theorem sym_zero (i j : I4) :
    lower E B M i j 0 p = -dir E 0 (M i j) p / 2 := by
  simp only [lower,col_zero,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem zero_sym (i j : I4) :
    lower E B M 0 i j p = dir E 0 (M i j) p / 2 := by
  simp only [lower,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem sym_mid (i j : I4) :
    lower E B M i 0 j p = dir E 0 (M i j) p / 2 := by
  simp only [lower,col_zero,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem zero_zero (i : I4) : lower E B M 0 0 i p = 0 := by
  rw [zero_sym E h,row_zero]
  simp [dir]

theorem dir_half {f : X → ℝ} (w : I4) :
    dir E w (fun y => -f y / 2) p = -dir E w f p / 2 := by
  unfold dir
  simp only [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,← smul_eq_mul]
  change fderiv ℝ ((2:ℝ)⁻¹ • -f) p (E w p) = _
  rw [fderiv_const_smul_of_field,Pi.smul_apply,fderiv_neg]
  rfl

theorem formula_zero (hn : ∀ᶠ y in 𝓝 p, Normal B y) (i j : I4) :
    fullFormula E B M 0 i 0 j p =
      -dir E 0 (dir E 0 (M i j)) p / 2 + pair E B M 0 j i 0 p := by
  have h₁ : lower E B M i j 0 =ᶠ[𝓝 p] fun y => -dir E 0 (M i j) y / 2 :=
    hn.mono fun _ hy => sym_zero E hy F b c d i j
  have h₂ : lower E B M 0 j 0 =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hn] with y hy
    rw [zero_sym E hy,col_zero]
    simp [dir]
  have he {f t : X → ℝ} (i : I4) (h : f =ᶠ[𝓝 p] t) :
      dir E i f p = dir E i t p := by unfold dir;rw [h.fderiv_eq]
  have hh : pair E B M i j 0 0 p = 0 := by simp [pair,zero_zero E hn.self_of_nhds]
  rw [fullFormula,he 0 h₁,dir_half,he i h₂,hh]
  simp [dir,(hn.self_of_nhds _ _).1]

end Twisted.Atlas.Moving.Radial

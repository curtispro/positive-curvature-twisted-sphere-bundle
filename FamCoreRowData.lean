import FamRealMetricCorrection

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1300000

/- Two jet symmetries of the chosen metric and its first variation. -/
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
section
structure Parity (g h : Atlas.Tensor) (c : Chart) (x : X) : Prop where
  metric : IsMetric g (inverseField g)
  variation : Variation h
  core : Atlas.w x = 0
  fixed : Jets (reflT g) g c x
  anti : ∀ᶠ y in 𝓝 x, ∀ i j, reflT h c y i j = -h c y i j
  zero : ∀ i j, h c x i j = 0

variable {g h : Atlas.Tensor} {c : Chart} {x : X}

lemma anti_tang {a p : ℝ} (hx : Atlas.w x = 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j) :
    (∀ᶠ y in 𝓝 x, ∀ i j, reflT h c y i j = -h c y i j) ∧ ∀ i j, h c x i j = 0 := by
  have hf : Tendsto flip (𝓝 x) (𝓝 x) := (flip.continuous.tendsto x).trans
    (by rw [flip_at_core hx])
  have hm : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = tang a p c y i j := by
    filter_upwards [he,tang_germ a p c hx] with y hy ht i j
    rw [hy,ht]
  constructor
  · filter_upwards [hm,hf.eventually hm] with y hy ht i j
    rw [reflT,ht,hy,flip_tang]
  · intro i j
    rw [hm.self_of_nhds,tang_zero a p c hx]

lemma chosen {u ρ B ε b : ℝ} {Q : ℕ → ℝ → Prop} {Y : Schedule.Spin.Adaptive u ρ B Q}
    (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b)
    (c : Chart) (hx : Atlas.w x = 0) :
    Parity (e.background n ε b) (e.first n) c x := by
  have hg := e.background_metric n hε hb
  obtain ⟨ha,hz⟩ := anti_tang hx (e.core n c x hx)
  refine ⟨hg,e.variation n,hx,diagonal_jets c (reflected_sym c (hg.symmetry c)) (hg.symmetry c) ?_,ha,hz⟩
  exact reflect_diag (sq_pos_of_pos Y.hu) (e.diffeo n).2
    ((Y.x n).tiltEnds (Schedule.Spin.Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (Schedule.Spin.Adaptive.Active.bound Y n)) hε hb c hx

namespace Parity
variable (d : Parity g h c x)

include d

lemma pencil_jets : Jets (reflT (family g h 0 1)) (family g h 0 (-1)) c x := by
  intro i j
  have hs : ContDiff ℝ ∞ (fun y => h c y i j) := contDiff_infty.mpr (d.variation.smooth c i j)
  have ht : ContDiff ℝ ∞ (fun y => family g h 0 1 c y i j) :=
    contDiff_infty.mpr ((Variation.family_tensor d.metric.variation d.variation zero_variation 1).smooth c i j)
  have he : (fun y => family g h 0 (-1) c y i j) = fun y => g c y i j - h c y i j := by
    ext; simp [family,sub_eq_add_neg]
  rw [he]
  refine ((d.fixed i j).sub (JetEq.refl x hs)).congr (contDiff_const.mul (ht.comp flip.contDiff)) ?_
  filter_upwards [d.anti] with y hy
  have hy' := hy i j
  simp only [reflT,family,Pi.zero_apply,mul_zero,add_zero,one_mul,mul_add] at *
  rw [hy',sub_eq_add_neg]

lemma frozen (s : ℝ) : family g h 0 s c x = g c x := by ext; simp [family,d.zero]

lemma inv_frozen (s : ℝ) : inverseField (family g h 0 s) c x = inverseField g c x := by
  unfold inverseField matrixAt
  rw [d.frozen s]

lemma inv_fixed (i j : I4) :
    sign i * sign j * inverseField g c x i j = inverseField g c x i j := by
  let A : Matrix I4 I4 ℝ := Matrix.of fun i j => sign i * sign j * inverseField g c x i j
  have hg (i j : I4) : sign i * sign j * g c x i j = g c x i j := by
    simpa only [reflT,flip_at_core d.core] using (d.fixed i j).eq
  have he : matrixAt g c x * A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    calc
      _ = sign i * sign j * ∑ k, g c x i k * inverseField g c x k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change g c x i k * (sign k * sign j * inverseField g c x k j) = _
        conv_lhs => rw [← hg i k]
        calc
          _ = sign k*sign k * (sign i * sign j * (g c x i k * inverseField g c x k j)) := by poly_close
          _ = _ := by rw [flip_sign,one_mul]
      _ = _ := by rw [d.metric.inverse]; split <;> simp_all [flip_sign]
  exact congrArg (fun M : Matrix I4 I4 ℝ => M i j) (Matrix.inv_eq_right_inv he).symm

end Parity
end

/- Reflection interchanges the tensors at deformation parameters ±1.
   At the core the inverse metric is constant in that parameter. -/
section
abbrev Four := I4 → I4 → I4 → I4 → ℝ

def R (g h : Atlas.Tensor) (c : Chart) (x : X) (s : ℝ) : Four :=
  curvature (family g h 0 s) (inverseField (family g h 0 s)) c x

def changeR (g h : Atlas.Tensor) (c : Chart) (x : X) : Four :=
  fun i j k l => (R g h c x 1 i j k l - R g h c x (-1) i j k l)/2

namespace Parity
variable {g h : Atlas.Tensor} {c : Chart} {x : X} (d : Parity g h c x)
include d

lemma family_var (s : ℝ) : Variation (family g h 0 s) :=
  Variation.family_tensor d.metric.variation d.variation zero_variation s

lemma dg_pm (i j k : I4) :
    dg (family g h 0 (-1)) c x i j k =
    sign i * sign j * sign k * dg (family g h 0 1) c x i j k := by
  rw [← d.pencil_jets.matrices.2.1]
  have h₁ := contDiff_infty.mpr ((d.family_var 1).smooth c i j)
  simpa only [flip_at_core d.core] using pd_flip h₁ (sign i * sign j) k x

lemma ddg_pm (i j k l : I4) :
    ddg (family g h 0 (-1)) c x i j k l =
    sign i * sign j * sign k * sign l * ddg (family g h 0 1) c x i j k l := by
  rw [← d.pencil_jets.matrices.2.2]
  have h₁ := contDiff_infty.mpr ((d.family_var 1).smooth c i j)
  simpa only [flip_at_core d.core] using dd_flip h₁ (sign i * sign j) k l x

lemma gamma_pm (i j k : I4) :
    christoffel (family g h 0 (-1)) c x i j k =
    sign i * sign j * sign k * christoffel (family g h 0 1) c x i j k := by
  simp only [christoffel,d.dg_pm]
  poly_close

lemma contract_pm (i j k l : I4) :
    contract (family g h 0 (-1)) (inverseField g) c x i j k l =
    sign i * sign j * sign k * sign l * contract (family g h 0 1) (inverseField g) c x i j k l := by
  simp only [contract,d.gamma_pm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← d.inv_fixed a b]
  poly_close

lemma R_pm (i j k l : I4) :
    R g h c x (-1) i j k l = sign i * sign j * sign k * sign l * R g h c x 1 i j k l := by
  unfold R curvature
  have hv (s : ℝ) (i j k l : I4) :
      contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l =
      contract (family g h 0 s) (inverseField g) c x i j k l := by simp only [contract,d.inv_frozen]
  simp only [hv,d.ddg_pm,d.contract_pm]
  poly_close

lemma change_odd (i j k l : I4) :
    sign i * sign j * sign k * sign l * changeR g h c x i j k l = -changeR g h c x i j k l := by
  have ht : (sign i * sign j * sign k * sign l)^2=1 := by
    simp only [mul_pow];simp only [sq,flip_sign,mul_one]
  rw [changeR,d.R_pm]
  linear_combination -R g h c x 1 i j k l / 2 * ht

lemma change_left (i j k l : I4) :
    changeR g h c x j i k l = -changeR g h c x i j k l := by
  have hc (s : ℝ) : R g h c x s j i k l = -R g h c x s i j k l :=
    curvature_swap_first _ (inverseField_symm_at ((d.family_var s).symmetry c x)) i j k l
  rw [changeR,changeR,hc,hc]
  ring

omit d in
lemma change_right (i j k l : I4) :
    changeR g h c x i j l k = -changeR g h c x i j k l := by
  have hc (s : ℝ) : R g h c x s i j l k = -R g h c x s i j k l :=
    curvature_swap_last _ _ _ _ i j k l
  rw [changeR,changeR,hc,hc]
  ring

end Parity
end

/- The first variation of the numerator is the contraction of a single
   four-tensor. The exact centered formula uses no numerical differentiation. -/
section
def Centered (f : ℝ → ℝ) := HasDerivAt f ((f 1 - f (-1))/2) 0

namespace Centered
variable {f k : ℝ → ℝ}
lemma add (h : Centered f) (g : Centered k) : Centered (fun r => f r+k r) :=
  (HasDerivAt.fun_add h g).congr_deriv (by ring)
lemma sub (h : Centered f) (g : Centered k) : Centered (fun r => f r-k r) :=
  (HasDerivAt.fun_sub h g).congr_deriv (by ring)
lemma half (h : Centered f) : Centered (fun r => f r/2) :=
  (HasDerivAt.div_const h 2).congr_deriv (by ring)
lemma sum {f : I4 → ℝ → ℝ} (h : ∀ i, Centered (f i)) :
    Centered (fun s => ∑ i, f i s) := by
  unfold Centered at *
  simpa only [Finset.sum_div,← Finset.sum_sub_distrib] using
    HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)

lemma affine (A B : ℝ) : Centered (fun r => A+r*B) :=
  (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A).congr_deriv (by ring)

lemma quad (A B C D E : ℝ) : Centered (fun r => (A+r*B)*C*(D+r*E)) :=
  ((((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A).mul_const C |>.fun_mul
    (((hasDerivAt_id' (0:ℝ)).mul_const E).const_add D)).congr_deriv (by poly_close)
end Centered

def quad (T : Four) (u v w z : X) :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l*u i*v j*w k*z l

namespace Parity
variable {g h : Atlas.Tensor} {c : Chart} {x : X} (d : Parity g h c x)
include d

lemma centered_dd (i j k l : I4) :
    Centered (fun s => ddg (family g h 0 s) c x i j k l) := by
  have hz : ddg 0 c x i j k l = 0 := by simp [ddg,dg,partialD]
  simp only [ddg_family d.metric.variation d.variation zero_variation,hz,mul_zero,add_zero]
  exact Centered.affine _ _

lemma centered_cont (i j k l : I4) :
    Centered (fun s => contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l) := by
  have hz (i j k : I4) : christoffel 0 c x i j k = 0 := by simp [christoffel,dg,partialD]
  simp only [contract,christoffel_family d.metric.variation d.variation zero_variation,
    hz,mul_zero,add_zero,d.inv_frozen]
  exact Centered.sum fun _ => Centered.sum fun _ => Centered.quad _ _ _ _ _

lemma R_derivative (i j k l : I4) :
    HasDerivAt (fun s => R g h c x s i j k l) (changeR g h c x i j k l) 0 := by
  exact ((((((d.centered_dd j k i l).add (d.centered_dd i l j k)).sub
    (d.centered_dd j l i k)).sub (d.centered_dd i k j l)).half).add
    (d.centered_cont i l j k)).sub (d.centered_cont i k j l)

lemma derivative {u v : X} (hx : (x,u,v) ∈ unitFrames g c) :
    deriv (N g h (unitFrame g c (x,u,v) hx)) 0 = quad (changeR g h c x) u v u v := by
  apply HasDerivAt.deriv
  unfold N numerator quad
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.fun_sum fun l _ => ?_
  exact ((((d.R_derivative i j k l).mul_const (u i)).mul_const (v j)).mul_const (u k)).mul_const (v l)

end Parity
end

/- The independent skew pairs in exactly the order used by Weighted.wedge. -/

def lead : Six → I4 := ![0,2,3,1,0,0]
def tail : Six → I4 := ![1,3,1,2,2,3]

abbrev Two := I4 → I4 → ℝ

def pair (T : Two) (u v : X) := ∑ i, ∑ j, T i j*u i*v j

lemma pair_skew {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T v u = -pair T u v := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht i j]
  ring

def transform (A : X →ₗ[ℝ] X) (T : Two) : Two :=
  fun i j => pair T (A (Atlas.e i)) (A (Atlas.e j))

lemma pair_transform (A : X →ₗ[ℝ] X) (T : Two) (u v : X) :
    pair (transform A T) u v = pair T (A u) (A v) := by
  have h (x : X) (i : I4) : A x i = ∑ j, x j * A (Atlas.e j) i := by
    have he : (∑ j, x j • Atlas.e j)=x := by ext; simp [Finset.sum_apply,Atlas.e]
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      (congrArg (fun y => A y i) he).symm
  rw [pair,pair]
  simp only [transform,pair,h u,h v,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  poly_close

lemma pair_six {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T u v = ∑ r, T (lead r) (tail r) * wedge u v r := by
  have hz (i : I4) : T i i=0 := by linarith only [ht i i]
  simp [pair,Six,Fin.sum_univ_succ,lead,tail,wedge,PureTrace.normalMinor,PureTrace.baseMinor,hz]
  rw [ht 0 1,ht 0 2,ht 0 3,ht 1 2,ht 3 1,ht 2 3]
  poly_close

lemma pair_basis (A : X →ₗ[ℝ] X) {T : Two} (ht : ∀ i j, T j i = -T i j) (u v : X) :
    pair T (A u) (A v) =
      ∑ r, pair T (A (Atlas.e (lead r))) (A (Atlas.e (tail r))) * wedge u v r := by
  rw [← pair_transform]
  exact pair_six (T:=transform A T) (fun i j => pair_skew ht _ _) _ _

/- Contraction with the dual coframe and vanishing on the mixed block. -/

def matrix (T : Four) (A : X →ₗ[ℝ] X) (r s : Six) :=
  quad T (A (Atlas.e (lead r))) (A (Atlas.e (tail r)))
    (A (Atlas.e (lead s))) (A (Atlas.e (tail s)))

lemma quad_pair (T : Four) (u v w z : X) :
    quad T u v w z = pair (fun i j => pair (T i j) w z) u v := by
  simp only [quad,pair,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma quad_wedge {T : Four} (hl : ∀ i j k l, T j i k l = -T i j k l)
    (hr : ∀ i j k l, T i j l k = -T i j k l) (A : X →ₗ[ℝ] X) (u v : X) :
    quad T (A u) (A v) (A u) (A v) = Weighted.form (matrix T A) (wedge u v) := by
  have hh (i j : I4) : pair (T j i) (A u) (A v) = -pair (T i j) (A u) (A v) := by
    simp only [pair,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hl i j]
    poly_close
  rw [quad_pair,pair_basis A hh,Weighted.form]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [pair_basis A (hr _ _) u v,matrix,quad_pair]
  conv_lhs => arg 1;rw [pair]
  conv_rhs => arg 2;ext;arg 1;arg 1;rw [pair]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  poly_close

lemma quad_odd {T : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * T i j k l = -T i j k l) (u v w z : X) :
    quad T (flip u) (flip v) (flip w) (flip z) = -quad T u v w z := by
  simp only [quad,flip_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination u i*v j*w k*z l*ht i j k l

lemma quad_scalar (T : Four) (u v w z : X) (a b c d : ℝ) :
    quad T (a • u) (b • v) (c • w) (d • z) = a*b*c*d*quad T u v w z := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  poly_close

lemma mixed_sign (i : Six) (hi : 2 ≤ i.val) :
    (-sign (lead i)) * (-sign (tail i)) = -1 := by
  fin_cases i <;> norm_num at hi <;> simp [sign,lead,tail]

lemma mixed_zero {T : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * T i j k l = -T i j k l)
    {A : X →ₗ[ℝ] X} (ha : ∀ i, flip (A (Atlas.e i)) = (-sign i) • A (Atlas.e i))
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) : matrix T A i j = 0 := by
  have he := quad_odd ht (A (Atlas.e (lead i))) (A (Atlas.e (tail i)))
    (A (Atlas.e (lead j))) (A (Atlas.e (tail j)))
  rw [ha,ha,ha,ha,quad_scalar,mul_assoc _ (-sign (lead j)),mixed_sign i hi,mixed_sign j hj] at he
  unfold matrix
  linarith

/- The inverse of the actual orthonormal coframe intertwines the two
   normal-coordinate reflections. -/
section
variable {g h : Atlas.Tensor} {c : Chart} {x : X} {a p : ℝ}

lemma lin_flip (a p : ℝ) (c : Chart) (x v : X) :
    baseLinear a p c (flip x) (flip v) = baseLinear a p c x v := by
  simp [baseLinear,Lift.horizontal,flip_horizontal,flip_sec]

lemma core_flip (a p : ℝ) (c : Chart) (hx : Atlas.w x = 0) (v : X) :
    coreBasis a p c x (flip v) = -flip (coreBasis a p c x v) := by
  have he := lin_flip a p c x v
  rw [flip_at_core hx] at he
  ext i
  fin_cases i <;> simp [coreBasis,he,flip_apply,sign]

structure Dual (g : Atlas.Tensor) (a p : ℝ) (c : Chart) (x : X) (A : X →ₗ[ℝ] X) : Prop where
  left : ∀ v, A (coreBasis a p c x v) = v
  twisted : ∀ i, flip (A (Atlas.e i)) = (-sign i) • A (Atlas.e i)
  unit : ∀ i, eval g c x (A (Atlas.e i)) (A (Atlas.e i)) = 1

lemma dual (hg : IsMetric g (inverseField g)) (hx : Atlas.w x = 0)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    ∃ A, Dual g a p c x A := by
  let L := coreBasis a p c x
  have hi : Function.Injective L := by
    intro v w hv
    by_contra h
    have hz : L (v-w) = 0 := by rw [map_sub,hv,sub_self]
    have hh := hg.definite c x (v-w) (sub_ne_zero.mpr h)
    rw [← hm,hz] at hh
    simp [PureTrace.dot] at hh
  let M : X ≃ₗ[ℝ] X := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let A := M.symm.toLinearMap
  have hr (v : X) : L (A v) = v := M.apply_symm_apply v
  refine ⟨A,fun v => M.symm_apply_apply v,?_,?_⟩
  · intro i
    apply hi
    rw [core_flip a p c hx,hr,flip_e,map_smul,hr,neg_smul]
  · intro i
    rw [← hm,hr]
    fin_cases i <;> simp [PureTrace.dot,Atlas.e]

lemma derivative_matrix (d : Parity g h c x) {A : X →ₗ[ℝ] X} (ha : Dual g a p c x A)
    {u v : X} (hx : (x,u,v) ∈ unitFrames g c) :
    deriv (N g h (unitFrame g c (x,u,v) hx)) 0 =
      Weighted.form (matrix (changeR g h c x) A)
        (wedge (coreBasis a p c x u) (coreBasis a p c x v)) := by
  rw [d.derivative,← quad_wedge d.change_left Parity.change_right A,ha.left,ha.left]

lemma rows {A : X →ₗ[ℝ] X} (d : Parity g h c x) (ha : Dual g a p c x A) (C : ℝ)
    (hb : ∀ i j, |matrix (changeR g h c x) A i j| ≤ C) :
    Rows C 0 0 (matrix (changeR g h c x) A) := by
  have hm := mixed_zero d.change_odd ha.twisted
  refine ⟨hb,?_,?_,hm 5 5 (by decide) (by decide)⟩
  · intro i j hi hj
    simp [hm i j hi hj]
  · intro i j hi hj
    simp [hm i j (by omega) (by omega)]
end

/- Joint smoothness in the return amplitude and chart coordinates. -/
section
open scoped Pole

open RoundAtlas (denom denom_pos)
variable {a : ℝ}

lemma horiz_joint (ha : 0 < a) (c : Chart) (u : X) :
    ContDiff ℝ ∞ (fun t : Param => Lift.horizontal a t.1 c t.2 u) := by
  have hz := contDiff_infty.mpr (quotient_smooth ha)
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c u
  unfold Lift.horizontal warp
  have hu : ContDiff ℝ ∞ axisPair := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [axisPair,m,y] <;> fun_prop
  have hs : ContDiff ℝ ∞ Glide.z := by unfold Glide.z;fun_prop
  simp only [dotProduct,Fin.sum_univ_succ]
  fun_prop

lemma tang_joint (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => tang a t.1 c t.2 i j) := by
  have hT : ∃ B : X → Pole.CTensor, ContDiff ℝ ∞ B ∧
      ∀ q : Label, B q.val = Pole.asContinuous (endTensor c q) := by
    unfold endTensor
    split
    · exact tensorPlus_smooth
    · exact tensorMinus_smooth
  obtain ⟨B,hB,he⟩ := hT
  let u := (Pi.single i 1 : X)
  let v := (Pi.single j 1 : X)
  have eq : (fun t : Param => tang a t.1 c t.2 i j) = fun t =>
      B (Core.sectionValue c t.2) (Core.normal c t.2)
        (Lift.horizontal a t.1 c t.2 u) (Lift.horizontal a t.1 c t.2 v) := by
    funext t
    rw [Core.sectionValue,he]
    rfl
  rw [eq]
  exact ((((hB.comp (Core.section_smooth c)).comp contDiff_snd).clm_apply
      ((Core.normal_smooth c).comp contDiff_snd)).clm_apply
      (horiz_joint ha c u)).clm_apply (horiz_joint ha c v)

lemma connLength_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => connLength a t.1 c v t.2) := by
  have hz := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom; fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hw := spin_joint ha c v
  obtain ⟨hi,hj,_⟩ := smooth_derivatives c v
  have hu := (((RoundAtlas.length_smooth c v).comp contDiff_snd).add (stretch_joint ha c v)).add
    ((((hz.add (contDiff_const (c := (4:ℝ)))).div hd hn).comp contDiff_snd).mul
    (((hz.comp contDiff_snd).mul (hw.pow 2)).sub
      ((((contDiff_const (c := (2:ℝ))).mul hi).comp contDiff_snd).mul hw)))
  exact hu.add (((hj.pow 2).div hd hn).comp contDiff_snd)

lemma conn_joint (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => conn a t.1 c t.2 i j) :=
  (((connLength_joint ha c (frameMix (Atlas.e i) (Atlas.e j) 1 1)).sub
    (connLength_joint ha c (Atlas.e i))).sub (connLength_joint ha c (Atlas.e j))).div_const _
end

/- Express the inverse metric in terms of its orthonormal inverse coframe.
   This gives a nonsingular formula even away from the selected parameters. -/

abbrev Axes := I4 → X
def axes (A : X →ₗ[ℝ] X) : Axes := fun i => A (Atlas.e i)
def contr (v : Axes) : Atlas.Tensor := fun _ _ i j => ∑ k, v k i * v k j

lemma dual_inverse {g : Atlas.Tensor} {c : Chart} {x : X} {a p : ℝ} {A : X →ₗ[ℝ] X}
    (ha : Dual g a p c x A)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    inverseField g c x = contr (axes A) c x := by
  let B := coreBasis a p c x
  have hi : Function.Injective B := Function.LeftInverse.injective ha.left
  have hr (v : X) : B (A v) = v := by
    obtain ⟨w,rfl⟩ := LinearMap.injective_iff_surjective.mp hi v
    rw [ha.left]
  have hdot (i k : I4) : (∑ j, g c x i j * axes A k j) = B (Atlas.e i) k := by
    have he := hm (Atlas.e i) (axes A k)
    rw [show coreBasis a p c x (axes A k) = Atlas.e k from hr (Atlas.e k)] at he
    have h (v : X) : PureTrace.dot v (Atlas.e k)=v k := by
      fin_cases k <;> simp [PureTrace.dot,Atlas.e]
    rw [h] at he
    simpa [eval,Atlas.e,mul_ite] using he.symm
  have hM : matrixAt g c x * matrixAt (contr (axes A)) c x = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k, g c x i k * (∑ l, axes A l k * axes A l j)) = _
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hdot]
    have he : ∑ l, B (Atlas.e i) l • Atlas.e l = B (Atlas.e i) := by
      ext; simp [Finset.sum_apply,Atlas.e]
    have hv := congrArg (fun w => A w j) he
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
    rw [ha.left] at hv
    exact hv
  have hi := Matrix.inv_eq_right_inv hM
  exact funext fun i => funext fun j => congrArg (fun M : Matrix I4 I4 ℝ => M i j) hi

def pencil (a p s : ℝ) := family (conn a p) (tang a p) 0 s

def cross (a : ℝ) (c : Chart) (t : Param × Axes) : Four :=
  fun i j k l =>
    (curvature (pencil a t.1.1 1) (contr t.2) c t.1.2 i j k l -
     curvature (pencil a t.1.1 (-1)) (contr t.2) c t.1.2 i j k l) / 2

def entries (a : ℝ) (c : Chart) (t : Param × Axes) (i j : Six) :=
  quad (cross a c t) (t.2 (lead i)) (t.2 (tail i)) (t.2 (lead j)) (t.2 (tail j))

lemma pencil_jets {g h : Atlas.Tensor} {a p : ℝ} {c : Chart} {x : X} (ha : 0 < a)
    (d : Parity g h c x) (hg : Jets g (conn a p) c x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j) (s : ℝ) :
    Jets (family g h 0 s) (pencil a p s) c x := by
  intro i j
  have hs : ContDiff ℝ ∞ (fun y => tang a p c y i j) :=
    (tang_joint ha c i j).comp (f:=fun y => (p,y)) (contDiff_const.prodMk contDiff_id)
  have ht : JetEq x (fun y => h c y i j) (fun y => tang a p c y i j) := by
    refine (JetEq.refl x hs).congr (contDiff_infty.mpr (d.variation.smooth c i j)) ?_
    filter_upwards [he,tang_germ a p c d.core] with y hy hz
    rw [hy,hz]
  exact ((hg i j).add ((JetEq.refl x (contDiff_const (c:=s))).mul ht)).add
    (JetEq.refl x (contDiff_const (c:=s^2*0)))

lemma entries_eq {g h : Atlas.Tensor} {a p : ℝ} {c : Chart} {x : X} {A : X →ₗ[ℝ] X}
    (ha : 0 < a) (d : Parity g h c x) (hg : Jets g (conn a p) c x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j)
    (hu : Dual g a p c x A)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    matrix (changeR g h c x) A = entries a c ((p,x),axes A) := by
  have hR (s : ℝ) : R g h c x s = curvature (pencil a p s) (contr (axes A)) c x := by
    obtain ⟨_,hd,hdd⟩ := (pencil_jets ha d hg he s).matrices
    ext i j k l
    simp only [R,curvature,contract,christoffel,hd,hdd,d.inv_frozen,dual_inverse hu hm]
  have hT : changeR g h c x = cross a c ((p,x),axes A) := by
    unfold changeR
    rw [hR,hR]
    rfl
  rw [hT]
  rfl

/- Continuity of the actual coordinate row extension in all parameters.
   The variables are amplitude, affine-chart point, and dual coframe. -/
section
lemma joint_partial {f : ℝ → X → ℝ} (hf : ContDiff ℝ ∞ (fun t : Param => f t.1 t.2))
    (i : I4) : ContDiff ℝ ∞ (fun t : Param => partialD i (f t.1) t.2) := by
  let F := fun t : Param => f t.1 t.2
  have hh : ContDiff ℝ ∞ (fun t : Param => fderiv ℝ F t (0,Atlas.e i)) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=(0,Atlas.e i)))
  have he (t : Param) : partialD i (f t.1) t.2 = fderiv ℝ F t (0,Atlas.e i) := by
    have h := (hasFDerivAt_const (𝕜:=ℝ) t.1 t.2).prodMk (hasFDerivAt_id t.2)
    have hu := (((hf.differentiable (by simp)) t).hasFDerivAt.comp t.2 h).fderiv
    exact congrArg (fun d : X →L[ℝ] ℝ => d (Atlas.e i)) hu
  simp_rw [he]
  exact hh

variable {a : ℝ} (ha : 0 < a) (s : ℝ) (c : Chart)
include ha

lemma pencil_joint (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => pencil a t.1 s c t.2 i j) :=
  ((conn_joint ha c i j).add (contDiff_const.mul (tang_joint ha c i j))).add
    (contDiff_const (c:=s^2*0))

lemma dg_joint (i j k : I4) :
    ContDiff ℝ ∞ (fun t : Param => dg (pencil a t.1 s) c t.2 i j k) :=
  joint_partial (f:=fun p x => pencil a p s c x i j) (pencil_joint ha s c i j) k

lemma ddg_joint (i j k l : I4) :
    ContDiff ℝ ∞ (fun t : Param => ddg (pencil a t.1 s) c t.2 i j k l) :=
  joint_partial (f:=fun p x => dg (pencil a p s) c x i j k) (dg_joint ha s c i j k) l

lemma gamma_joint (i j k : I4) :
    Continuous (fun t : Param × Axes => christoffel (pencil a t.1.1 s) c t.1.2 i j k) :=
  (((((dg_joint ha s c j k i).add (dg_joint ha s c i k j)).sub
    (dg_joint ha s c i j k)).div_const 2).continuous).comp continuous_fst

lemma cont_joint (i j k l : I4) :
    Continuous (fun t : Param × Axes => contract (pencil a t.1.1 s) (contr t.2) c t.1.2 i j k l) := by
  unfold contract
  refine continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun b _ => ?_
  have he : Continuous (fun t : Param × Axes => contr t.2 c t.1.2 r b) := by
    unfold contr
    exact continuous_finset_sum _ fun _ _ => by fun_prop
  exact ((gamma_joint ha s c i j r).mul he).mul (gamma_joint ha s c k l b)

lemma curvature_joint (i j k l : I4) :
    Continuous (fun t : Param × Axes => curvature (pencil a t.1.1 s) (contr t.2) c t.1.2 i j k l) := by
  have hd (i j k l : I4) := (ddg_joint ha s c i j k l).continuous.comp
    (continuous_fst (Y:=Axes))
  exact (((((hd j k i l).add (hd i l j k)).sub (hd j l i k)).sub (hd i k j l) |>.div_const 2).add
    (cont_joint ha s c i l j k)).sub (cont_joint ha s c i k j l)

lemma cross_joint (i j k l : I4) : Continuous (fun t => cross a c t i j k l) :=
  ((curvature_joint ha 1 c i j k l).sub (curvature_joint ha (-1) c i j k l)).div_const 2

lemma entries_joint :
    Continuous (fun t : Param × Axes => fun c : Chart => entries a c t) := by
  refine continuous_pi fun c => ?_
  refine continuous_pi fun i => ?_
  refine continuous_pi fun j => ?_
  unfold entries quad
  refine continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ =>
    continuous_finset_sum _ fun w _ => continuous_finset_sum _ fun z _ => ?_
  exact ((((cross_joint ha c u v w z).mul (by fun_prop)).mul (by fun_prop)).mul
    (by fun_prop)).mul (by fun_prop)
end

/- A common bound independent of the return index and both flattening
   parameters. The inverse coframe is bounded by the round background. -/

lemma round_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
      ∀ v, eval RoundAtlas.extended c x v v ≤ 1 → ‖v‖ ≤ R := by
  choose m hm hl using RoundAtlas.metric.uniform_unit_lower
  let f (c : Chart) := Real.sqrt (1/m c)
  have hp (c : Chart) : 0 < f c := Real.sqrt_pos.mpr (one_div_pos.mpr (hm c))
  have hb (c : Chart) : f c ≤ ∑ d, f d :=
    Finset.single_le_sum (f:=f) (fun i _ => (hp i).le) (Finset.mem_univ c)
  refine ⟨_,(hp (false,false)).trans_le (hb _),?_⟩
  intro c x hx v hv
  apply le_trans _ (hb c)
  by_cases hz : v=0
  · simpa only [hz,norm_zero] using (hp c).le
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℝ) hz
  have h := hl c x hx _ hs
  have he (r : ℝ) :
      eval RoundAtlas.extended c x (r • v) (r • v) =
        r * (r * eval RoundAtlas.extended c x v v) := by
    simp only [← coordinateForm_eval,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [he] at h
  have hm' := hm c
  have vv := norm_pos_iff.mpr hz
  rw [show f c = Real.sqrt (1/m c) from rfl,Real.le_sqrt vv.le (by positivity),le_div_iff₀ hm']
  calc
    _ ≤ ‖v‖^2 * (‖v‖⁻¹ * (‖v‖⁻¹ * eval RoundAtlas.extended c x v v)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = eval RoundAtlas.extended c x v v := by field_simp
    _ ≤ 1 := hv

lemma amplitude_unit (n : ℕ) : amplitude n ∈ Set.Icc (0:ℝ) 1 := by
  have h : 1 ≤ (order n:ℝ) := by linarith [large n]
  have he : 0 < (order n:ℝ) := by linarith
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨zero_le_one,
    (div_le_iff₀ he).mpr (by simpa using h)⟩⟩

lemma uniform (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Chart) (x : X), x ∈ Metric.closedBall (0:X) 1 →
      ∀ (n : ℕ) (V : Axes), (∀ i, eval RoundAtlas.extended c x (V i) (V i) ≤ 1) →
      ∀ i j, |entries a c ((amplitude n,x),V) i j| ≤ C := by
  obtain ⟨R,hR,hb⟩ := round_bound
  have hk := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_closedBall (0:X) 1)).prod (isCompact_closedBall (0:Axes) R)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (entries_joint ha).continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro c x hx n V hv i j
  have hV : V ∈ Metric.closedBall (0:Axes) R := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR.le]
    exact fun l => hb c x hx (V l) (hv l)
  have hn := (hC ((amplitude n,x),V) ⟨⟨amplitude_unit n,hx⟩,hV⟩).trans (le_max_right 0 C)
  have hs := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp hn
  have hu := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp (hs c)
  have ht := pi_norm_le_iff_of_nonneg (le_max_left 0 C) |>.mp (hu i)
  simpa only [Real.norm_eq_abs] using ht j

/- The core row theorem for the actual chosen metric and first tensor.
   It holds at every frequency and every positive pair of widths. -/

open ScaledBlocks Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}

def Certified (e : Y.Active) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε b : ℝ, 0 < ε → 0 < b → ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
    Atlas.w x = 0 → ∃ H : Six → Six → ℝ, Rows C 0 0 H ∧
      ∀ v w : X, ∀ hv : (x,v,w) ∈ unitFrames (e.background n ε b) c,
        deriv (N (e.background n ε b) (e.first n)
          (unitFrame (e.background n ε b) c (x,v,w) hv)) 0 =
          Weighted.form H (wedge (coreBasis (u^2) (amplitude n) c x v)
            (coreBasis (u^2) (amplitude n) c x w))

/-- The bound can be chosen before the adaptive family and its budget. -/
theorem center_uniform {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), Certified e C := by
  have ha := sq_pos_of_pos hu
  obtain ⟨C,hC,hb⟩ := uniform _ ha
  refine ⟨C,hC,?_⟩
  intro ρ B Q Y e n ε b hε hb' c x hx hw
  have d := chosen e n hε hb' c hw
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg : Jets (e.background n ε b) (conn (u^2) (amplitude n)) c x :=
    core_jets ha (e.diffeo n).2 he (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb' c hw
  have hm : ∀ v w, PureTrace.dot (coreBasis (u^2) (amplitude n) c x v)
      (coreBasis (u^2) (amplitude n) c x w) = eval (e.background n ε b) c x v w :=
    coreBasis_metric G (e.A n) ε b c hw
  obtain ⟨A,hA⟩ := dual d.metric hw hm
  refine ⟨matrix (changeR (e.background n ε b) (e.first n) c x) A,rows d hA C ?_,
    fun _ _ hv => derivative_matrix d hA hv⟩
  rw [entries_eq ha d hg (e.core n c x hw) hA hm]
  apply hb c x hx n
  intro i
  let v := axes A i
  have hv : eval (metric G (e.A n) ε b) c x v v = 1 := hA.unit i
  rw [eval_core G _ _ _ c hw] at hv
  exact le_trans (le_add_of_nonneg_right (stretch_nonneg (u^2) (amplitude n) c x v)) hv.le

theorem Certified.enlarge {e : Y.Active} {C D : ℝ} (h : Certified e C) (le : C ≤ D) :
    Certified e D := by
  intro n ε b hε hb c x hx hw
  obtain ⟨H,hH,he⟩ := h n ε b hε hb c x hx hw
  exact ⟨H,⟨fun i j => (hH.all i j).trans le,
    by simpa using hH.mixed,by simpa using hH.radial,hH.flat⟩,he⟩

theorem Certified.coframe {e : Y.Active} {C κ ε b : ℝ} (h : Certified e C)
    (n : ℕ) (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hx : x ∈ Metric.closedBall (0:X) 1) (hw : Atlas.w x=0)
    (P : Vec → ℝ) (hm : ∀ ξ, κ*((ξ 0)^2+(ξ 1)^2) ≤ P ξ)
    (hp : ∀ v w : X, (x,v,w) ∈ unitFrames (e.background n ε b) c →
      frameSection (conn (u^2) (amplitude n)) (e.first n) 0 c (x,v,w) 0 =
        P (transverse (wedge (coreBasis (u^2) (amplitude n) c x v)
            (coreBasis (u^2) (amplitude n) c x w)))) :
    Nonempty (Weighted.Coframe (e.background n ε b) (e.first n) κ C c x) := by
  obtain ⟨H,hH,he⟩ := h n ε b hε hb c x hx hw
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  refine ⟨⟨coreBasis (u^2) (amplitude n) c x,coreBasis_metric G (e.A n) ε b c hw,
    fun _ => coreBasis_normal _ _ c x,0,0,⟨le_rfl,zero_le_one⟩,⟨le_rfl,by norm_num⟩,
    P,H,.center rfl hm,hH,?_,he⟩⟩
  intro v w hv
  have hr := core_section (sq_pos_of_pos Y.hu) (e.diffeo n).2
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (Adaptive.Active.bound Y n)) hε hb c hw (e.variation n) zero_variation v w
  exact (congrFun hr 0).trans (hp v w hv)
end Twisted.Metric10.CoreRow

/- Cartesian scale, connection and horizontal part near a zero section. -/
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)

def orient (c : Chart) : ℝ := if c.2 then -1 else 1
def lam (c : Chart) (x : X) := if c.2 then (Core.D c x)⁻¹ else Core.D c x
def scale (c : Chart) (x : X) := 4*lam c x ^2
def norm2 (x : X) := x 2 ^2+x 3 ^2
def innerF (x v : X) := x 2*v 2+x 3*v 3
def areaF (x v : X) := x 2*v 3-x 3*v 2
def qvel (c : Chart) (x v : X) := fderiv ℝ (Core.sectionValue c) x v
def omega (c : Chart) (x v : X) := σ₁ (Core.sectionValue c x) (qvel c x v)
def W (a p : ℝ) (c : Chart) (x v : X) := orient c * (omega c x v - spinC a p c x v)
def slope (c : Chart) (x v : X) := fderiv ℝ (lam c) x v
def radial (c : Chart) (x v : X) := slope c x v / lam c x

lemma orient_sq (c : Chart) : orient c ^ 2=1 := by unfold orient;split <;> norm_num

lemma lam_pos (c : Chart) (x : X) : 0 < lam c x := by
  have h := Core.D_pos c x
  unfold lam
  split <;> positivity

lemma lam_smooth (c : Chart) : ContDiff ℝ ∞ (lam c) := by
  have h := Core.D_smooth c
  unfold lam
  by_cases he : c.2=true
  · simp only [he,if_true]
    exact h.inv (fun x => (Core.D_pos c x).ne')
  · simp only [he];exact h

lemma scale_pos (c : Chart) (x : X) : 0 < scale c x := by
  have h := lam_pos c x
  unfold scale;positivity

lemma scale_eq (c : Chart) (x : X) : scale c x = fiberScale c x := by
  unfold scale lam
  rw [fiberScale_eq,RoundAtlas.vertical]
  split <;> simp

lemma scale_smooth (c : Chart) : ContDiff ℝ ∞ (scale c) := contDiff_const.mul ((lam_smooth c).pow 2)

lemma square_eq (c : Chart) (x : X) : fiberSquare c x = lam c x ^ 2 * norm2 x := by
  rw [fiberSquare,lam]
  split <;> simp only [inv_pow,Core.D_sq,Complex.normSq_apply,norm2,Atlas.w] <;> poly_close

lemma norm2_zero {x : X} (hx : Atlas.w x = 0) : norm2 x = 0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [norm2,h₁,h₂]

lemma b_repr (c : Chart) (x : X) :
    B c x = (lam c x * x 2) • Core.sectionValue c x +
      (lam c x * (orient c * x 3)) • generatorI (Core.sectionValue c x) := by
  have h : Core.fiber c x = ⟨lam c x*x 2,lam c x*(orient c*x 3)⟩ := by
    unfold Core.fiber lam orient
    split <;> apply Complex.ext <;> simp [Atlas.w,Complex.div_ofReal_re,Complex.div_ofReal_im] <;> poly_close
  rw [B,h]

lemma line (x v : X) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

lemma along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ContDiff ℝ ∞ f) (x v : X) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  simpa using ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 (line x v)

lemma dI {q : ℝ → X} {v : X} (hv : HasDerivAt q v 0) :
    HasDerivAt (fun t => generatorI (q t)) (generatorI v) 0 := by
  have h := hasDerivAt_pi.mp hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact h 3
  · exact (h 2).neg

lemma dB (c : Chart) (x v : X) :
    let q := Core.sectionValue c x
    let u := qvel c x v
    let L := lam c x
    let d := slope c x v
    let s := orient c
    fderiv ℝ (B c) x v =
      ((d*x 2+L*v 2) • q + (L*x 2) • u) +
      ((d*(s*x 3)+L*(s*v 3)) • generatorI q + (L*(s*x 3)) • generatorI u) := by
  have h := along (Core.section_smooth c) x v
  have hl := along (lam_smooth c) x v
  have hw := hasDerivAt_pi.mp (line x v)
  have hd := (((hl.fun_mul (hw 2)).fun_smul h).add
    ((hl.fun_mul ((hw 3).const_mul (orient c))).fun_smul (dI h)))
  have he := (along (RoundAtlas.B_smooth c) x v).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => b_repr c _))
  simpa [qvel,slope,add_comm] using he

/- Reduction to the usual connection metric without a singular angular form. -/

lemma gram (q u : X) (a b c d : ℝ) (hq : σ₀ q q=1) (hu : σ₀ q u=0) :
    let z := a • q + b • generatorI q
    let v := (c • q + a • u) + (d • generatorI q + b • generatorI u)
    σ₀ z v = a*c+b*d ∧
    σ₁ z v = a*d-b*c+(a^2+b^2)*σ₁ q u ∧
    σ₀ v v = c^2+d^2+2*(a*d-b*c)*σ₁ q u+(a^2+b^2)*σ₀ u u := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (simp [σ₀,generatorI];poly_close)) (a*c+b*d)*hq+(a^2+b^2)*hu
  · linear_combination (norm := (simp [σ₁,σ₀,generatorI];poly_close)) (a*d-b*c)*hq
  · linear_combination (norm := (simp [σ₁,σ₀,generatorI];poly_close)) (c^2+d^2)*hq+2*(c*a+d*b)*hu

def round (c : Chart) (x v : X) := (v 0^2+v 1^2)/Core.D c x^4

lemma tangent (c : Chart) (x v : X) : σ₀ (Core.sectionValue c x) (qvel c x v)=0 := by
  simpa only [zero_smul,add_zero] using σ₀_tangent (along (Core.section_smooth c) x v)
    (Eventually.of_forall fun t => σ₀_unit (Core.sectionLabel c _))

lemma qvel_length (c : Chart) (x v : X) :
    σ₀ (qvel c x v) (qvel c x v) = omega c x v ^2+round c x v := by
  have hd := σ_norm (Core.sectionValue c x) (qvel c x v)
  rw [tangent,show σ₀ (Core.sectionValue c x) (Core.sectionValue c x)=1 from
    σ₀_unit (Core.sectionLabel c x)] at hd
  rw [round,←horizontal_norm,omega]
  simp [Core.horizontal,Core.tangent,qvel,dotProduct,Fin.sum_univ_succ] at hd ⊢
  linarith

lemma spin_data (c : Chart) (x v : X) :
    let d := fderiv ℝ (B c) x v
    let f := lam c x^2
    let l := radial c x v
    let A := omega c x v
    let s := orient c
    σ₀ (B c x) d = f * (innerF x v + l * norm2 x) ∧
    iB c v x = f * (s*areaF x v + norm2 x*A) ∧
    σ₀ d d = f * (norm2 v + 2*(l*innerF x v+s*A*areaF x v)
      + norm2 x*(l^2+A^2+round c x v)) := by
  let L := lam c x
  let l := radial c x v
  let s := orient c
  have hh : slope c x v = L*l := by
    unfold L l radial
    have := lam_pos c x
    field_simp
  have h := gram (Core.sectionValue c x) (qvel c x v)
    (L*x 2) (L*(s*x 3)) ((L*l)*x 2 + L*v 2) ((L*l)*(s*x 3)+L*(s*v 3))
    (σ₀_unit (Core.sectionLabel c x)) (tangent c x v)
  dsimp only at h ⊢
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [qvel_length] at h₃
  have ho : s^2=1 := orient_sq c
  rw [iB,dB,hh,b_repr]
  rw [h₁,h₂,h₃]
  unfold innerF norm2 areaF omega
  refine ⟨?_,?_,?_⟩
  · linear_combination L^2*x 3*(l*x 3+v 3)*ho
  · linear_combination L^2*x 3^2*σ₁ (Core.sectionValue c x) (qvel c x v)*ho
  · linear_combination L^2*((l*x 3+v 3)^2+x 3^2*(σ₁ (Core.sectionValue c x) (qvel c x v) ^2+round c x v))*ho
end Twisted.Metric10.CoreBack

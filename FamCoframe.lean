import FamBandPath
import FamReturnSmooth

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-! The perturbed coframe and the derivative of its second tautological component. -/
namespace Twisted.Glide

def dBeta (a p : ℝ) (x u v : Atlas.X) : ℝ :=
  deriv (fun s : ℝ => beta a p (x + s • u) v) 0 -
    deriv (fun s : ℝ => beta a p (x + s • v) u) 0

theorem dir_m (x u : Atlas.X) :
    HasDerivAt (fun s : ℝ => m (x + s • u)) (2*radialM x u) 0 := by
  have h (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (x i)
  apply (((((h 0).fun_pow 2).fun_sub ((h 1).fun_pow 2)).fun_sub
    ((h 2).fun_pow 2)).fun_add ((h 3).fun_pow 2)).congr_deriv
  simp [radialM]
  poly_close

theorem dir_J (x u v : Atlas.X) :
    HasDerivAt (fun s : ℝ => Gauge9.generatorJ (x + s • u) ⬝ᵥ v)
      (Gauge9.generatorJ u ⬝ᵥ v) 0 := by
  have he (s : ℝ) : Gauge9.generatorJ (x + s • u) =
      Gauge9.generatorJ x + s • Gauge9.generatorJ u := by
    funext i
    fin_cases i <;> simp [Gauge9.generatorJ] <;> poly_close
  simp_rw [he,add_dotProduct,smul_dotProduct,smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (Gauge9.generatorJ u ⬝ᵥ v)).const_add
      (Gauge9.generatorJ x ⬝ᵥ v)

theorem dir_beta {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    deriv (fun s : ℝ => beta a p (x + s • u) v) 0 =
      Gauge9.generatorJ u ⬝ᵥ v - p^2 * (deriv (quotient a) (1-z x^2) *
      (-2*z x*(2*radialZ x u))*m x*radialZ x v + quotient a (1-z x^2) *
      (2*radialM x u*radialZ x v+m x*radialZ u v)) := by
  have hz := ((dir_z x u).fun_pow 2).const_sub 1
  have hq := ((quotient_smooth ha 1).differentiable (by simp)
    (1-z (x+(0:ℝ) • u)^2)).hasDerivAt.comp 0 hz
  have hd := (dir_J x u v).fun_sub
    (((hq.const_mul (p^2)).fun_mul (dir_m x u)).fun_mul (dir_radialZ x u v))
  apply HasDerivAt.deriv
  apply hd.congr_deriv
  simp
  poly_close

theorem dBeta_formula {a : ℝ} (ha : 0 < a) (p : ℝ) (x u v : Atlas.X) :
    dBeta a p x u v =
      2 * (Gauge9.generatorJ u ⬝ᵥ v - p^2 * quotient a (1-z x^2) *
        (radialM x u * radialZ x v - radialM x v * radialZ x u)) := by
  have hk : Gauge9.generatorJ v ⬝ᵥ u = -(Gauge9.generatorJ u ⬝ᵥ v) := by
    simp [Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ]
    poly_close
  have hr : radialZ v u = radialZ u v := by unfold radialZ; poly_close
  rw [dBeta,dir_beta ha,dir_beta ha,hk,hr]
  poly_close

namespace Coframe
def i (x u : Atlas.X) := End8.generatorI x ⬝ᵥ u
def j (x u : Atlas.X) := Gauge9.generatorJ x ⬝ᵥ u
def k (x u : Atlas.X) := Hopf.generator x ⬝ᵥ u

theorem Z (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialZ q.val u = y q.val*k q.val u - m q.val*j q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialZ q.val u - z q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; poly_close
    _ = _ := by
      simp [y,m,z,k,j,radialZ,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
      poly_close

theorem Y (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialY q.val u = m q.val*i q.val u - z q.val*k q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialY q.val u - y q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; poly_close
    _ = _ := by
      simp [y,m,z,k,i,radialY,dotProduct,Fin.sum_univ_succ,End8.generatorI]
      poly_close

theorem M (q : Label) (u : Atlas.X) (hu : q.val ⬝ᵥ u = 0) :
    radialM q.val u = -y q.val*i q.val u + z q.val*j q.val u := by
  calc
    _ = (∑ r, q.val r^2) * radialM q.val u - m q.val * (q.val ⬝ᵥ u) := by
      rw [q.property,hu]; poly_close
    _ = _ := by
      simp [y,m,z,j,i,radialM,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      poly_close

theorem K (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    Hopf.generator u ⬝ᵥ v = j q.val u*i q.val v - i q.val u*j q.val v := by
  calc
    _ = (∑ r, q.val r^2) * (Hopf.generator u ⬝ᵥ v) -
        (q.val ⬝ᵥ u)*k q.val v + k q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; poly_close
    _ = _ := by
      simp [j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      poly_close

theorem J (q : Label) (u v : Atlas.X) (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    Gauge9.generatorJ u ⬝ᵥ v = i q.val u*k q.val v - k q.val u*i q.val v := by
  calc
    _ = (∑ r, q.val r^2) * (Gauge9.generatorJ u ⬝ᵥ v) -
        (q.val ⬝ᵥ u)*j q.val v + j q.val u*(q.val ⬝ᵥ v) := by
      rw [q.property,hu,hv]; poly_close
    _ = _ := by
      simp [j,i,k,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
      poly_close

end Coframe

/-! Cartan's torsion equations on the spin sphere for the perturbed forms. -/
open Coframe

def omega (a p : ℝ) (x u : Atlas.X) : ℝ :=
  -2 * i x u + 2 * p^2 * quotient a (W x) * z x / (1 + p^2 * cap a (W x)) *
    (m x * k x u + y x * j x u)

variable {a : ℝ}

theorem cap_coefficient (ha : 0 < a) (p : ℝ) (x : Atlas.X) :
    1 + p^2 * cap a (W x) = 1 + p^2 * quotient a (W x) * (y x^2 + m x^2) := by
  rw [mul_assoc]
  exact congrArg (fun t => 1 + p^2 * t) (quotient_mul_W ha x).symm

theorem smooth_beta (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => beta a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X =>
      quotient a (1-z r.2.1^2)) :=
    (quotient_smooth ha n).comp (f := fun r : ℝ × Atlas.X × Atlas.X =>
      1-z r.2.1^2) (by unfold z; fun_prop)
  simp [beta,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ]
  unfold m radialZ
  fun_prop

theorem smooth_omega (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => omega a r.1 r.2.1 r.2.2) := by
  have h : ContDiff ℝ n (fun r : ℝ × Atlas.X × Atlas.X => W r.2.1) :=
    (smooth_W n).comp (f := fun r : ℝ × Atlas.X × Atlas.X => r.2.1) (by fun_prop)
  have hq := (quotient_smooth ha n).comp h
  have hc := (cap_smooth a n).comp h
  simp only [Function.comp_def] at hq hc
  simp [omega,dotProduct,Fin.sum_univ_succ,i,j,k,Gauge9.generatorJ,End8.generatorI]
  unfold z y m
  fun_prop (disch := first | exact (velocity_rate_pos _ _ _).ne' | intro u; exact (velocity_rate_pos _ _ _).ne')

theorem omega_field (a p : ℝ) (q : Label) : omega a p q.val (field a p q.val) = 0 := by
  rw [omega,i,j,k,dotProduct_comm (End8.generatorI _),dotProduct_comm (Gauge9.generatorJ _),
    dotProduct_comm (Hopf.generator _),dot_I,dot_J,dot_K]
  have hd := velocity_rate_pos a p q.val
  by_cases h : a ≤ 0
  · have hz : cap a (W q.val) = 0 := by
      have hw : 0 ≤ W q.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact Real.smoothTransition.zero_of_nonpos
        (by linarith [div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw) h])
    simp [quotient,hz]
  · have he := cap_coefficient (lt_of_not_ge h) p q.val
    rw [he] at hd ⊢
    field_simp
    poly_close

theorem omega_vertical (a p : ℝ) (q : Label) :
    omega a p q.val (End8.generatorI q.val) = -2 := by
  have hi : i q.val (End8.generatorI q.val) = 1 := by
    apply Eq.trans _ q.property
    simp [i,dotProduct,Fin.sum_univ_succ,End8.generatorI]
    poly_close
  have hj : j q.val (End8.generatorI q.val) = 0 := by
    simp [j,dotProduct,Fin.sum_univ_succ,End8.generatorI,Gauge9.generatorJ]
    poly_close
  have hk : k q.val (End8.generatorI q.val) = 0 := by
    simp [k,dotProduct,Fin.sum_univ_succ,End8.generatorI]
    poly_close
  simp [omega,hi,hj,hk]

theorem alpha_vertical (a p : ℝ) (x : Atlas.X) :
    alpha a p x (End8.generatorI x) = 0 := by
  simp [alpha,dotProduct,Fin.sum_univ_succ,radialZ,End8.generatorI]
  poly_close

theorem beta_vertical (a p : ℝ) (x : Atlas.X) :
    beta a p x (End8.generatorI x) = 0 := by
  simp [beta,dotProduct,Fin.sum_univ_succ,radialZ,End8.generatorI,Gauge9.generatorJ]
  poly_close

theorem cartan_alpha (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dAlpha a p q.val u v = omega a p q.val u * beta a p q.val v -
      omega a p q.val v * beta a p q.val u := by
  have hd := velocity_rate_pos a p q.val
  rw [cap_coefficient ha] at hd
  rw [dAlpha_formula ha,K q _ _ hu hv, Y q _ hu,Y q _ hv,omega,omega,beta,beta,
    Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold j
  field_simp
  poly_close

theorem cartan_beta (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    dBeta a p q.val u v = -omega a p q.val u * alpha a p q.val v +
      omega a p q.val v * alpha a p q.val u := by
  have hd := velocity_rate_pos a p q.val
  rw [cap_coefficient ha] at hd
  rw [dBeta_formula ha,J q _ _ hu hv, M q _ hu,M q _ hv,omega,omega,alpha,alpha,
    Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold k
  field_simp
  poly_close

theorem coframe_area (ha : 0 < a) (p : ℝ) (q : Label) (u v : Atlas.X)
    (hu : q.val ⬝ᵥ u = 0) (hv : q.val ⬝ᵥ v = 0) :
    alpha a p q.val u * beta a p q.val v - alpha a p q.val v * beta a p q.val u =
      (1 + p^2 * cap a (W q.val)) * (k q.val u * j q.val v - k q.val v * j q.val u) := by
  rw [alpha,alpha,beta,beta,Z q _ hu,Z q _ hv,one_sub_z,cap_coefficient ha]
  unfold j k
  poly_close

end Twisted.Glide

/-! The explicit angular forms of Sections 2, 8, and 9, applied to both
    distinguished chart velocities. The normal quarter turn is computed
    on the original end tensors before the variable angle is introduced. -/
namespace Twisted.Glide
open Return7 End8 Kernel9 Hopf.AngularCharts Filter Topology

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
    (hf : SmoothForward A) (hi : SmoothInverse A)

/-- A change of pole angle and an angular map in the common spin label.
    The conditions refer to the flow, not its linearization. -/
structure Gluing (a p : ℝ) where
  l : Atlas.X → ℝ
  r : Atlas.X → ℝ
  Q : Label → Label
  R : Atlas.X → Atlas.X
  leftSmooth : ∀ n : ℕ, ContDiff ℝ n l
  rightSmooth : ∀ n : ℕ, ContDiff ℝ n r
  mapSmooth : ∀ n : ℕ, ContDiff ℝ n R
  restrict : ∀ q : Label, R q.val = (Q q).val
  leftInv : ∀ t q, l (flow a p t q).val = l q.val
  rightInv : ∀ t q, r (flow a p t q).val = r q.val
  commutes : ∀ t q, Q (flow a p t q) = flow a p t (Q q)

variable {p} (G : Gluing a p)

include ha in
theorem flow_invariant_deriv {h : Atlas.X → ℝ} (hs : ContDiff ℝ 1 h)
    (hi : ∀ s q, h (flow a p s q).val = h q.val) (q : Label) :
    fderiv ℝ h q.val (field a p q.val) = 0 := by
  have hd := ((hs.differentiable le_rfl q.val).hasFDerivAt)
  have hh : HasFDerivAt h (fderiv ℝ h q.val) (flow a p 0 q).val := by rw [start]; exact hd
  have hx := hh.comp_hasDerivAt 0 (flow_deriv ha p q)
  simp only [Function.comp_def,hi] at hx
  exact hx.unique (hasDerivAt_const _ _)

include ha in
theorem Gluing.field_map (q : Label) :
    fderiv ℝ G.R q.val (field a p q.val) = field a p (G.Q q).val := by
  have hh : HasFDerivAt G.R (fderiv ℝ G.R q.val) (flow a p 0 q).val := by
    rw [start]; exact ((G.mapSmooth 1).differentiable (by simp) q.val).hasFDerivAt
  have hx := hh.comp_hasDerivAt 0 (flow_deriv ha p q)
  simp only [Function.comp_def,G.restrict,G.commutes] at hx
  exact hx.unique (flow_deriv ha p (G.Q q))

def vert (a p : ℝ) (u : Atlas.X → ℝ) (x v : Atlas.X) :=
  omega a p x v / 2 + fderiv ℝ u x v

def Gluing.components (q : Label) (v : ℝ × Atlas.X) : Background.Components :=
  let w := fderiv ℝ G.R q.val v.2
  ⟨v.1,alpha a p q.val v.2,beta a p q.val v.2,vert a p G.l q.val v.2,
    beta a p (G.Q q).val w,vert a p G.r (G.Q q).val w⟩

theorem forms_smul (a p : ℝ) (x v : Atlas.X) (u : Atlas.X → ℝ) (s : ℝ) :
    alpha a p x (s • v) = s * alpha a p x v ∧
    beta a p x (s • v) = s * beta a p x v ∧
    vert a p u x (s • v) = s * vert a p u x v := by
  simp only [alpha,beta,vert,omega,Coframe.i,Coframe.j,Coframe.k,radialZ,
    dotProduct_smul,Pi.smul_apply,map_smul,smul_eq_mul]
  exact ⟨by poly_close,by poly_close,by poly_close⟩

include ha in
theorem Gluing.flat_components (q : Label) (u v : ℝ) :
    G.components q (u,v • field a p q.val) = ⟨u,v,0,0,0,0⟩ := by
  have h₁ := forms_smul a p q.val (field a p q.val) G.l v
  have h₂ := forms_smul a p (G.Q q).val (field a p (G.Q q).val) G.r v
  have hl := flow_invariant_deriv ha (G.leftSmooth 1) G.leftInv q
  have hr := flow_invariant_deriv ha (G.rightSmooth 1) G.rightInv (G.Q q)
  simp only [components,map_smul,G.field_map ha,h₁.1,h₁.2.1,h₁.2.2,h₂.2.1,h₂.2.2,
    alpha_field ha,beta_field]
  simp [vert,omega_field,hl,hr]

include ha hf hi in
theorem Gluing.flatPair {t : ℝ} (ht : regular t) (q : Label) (u v : ℝ) :
    G.components q (pull A t q (u • (cylinder ha p hf hi).T t q +
      v • (cylinder ha p hf hi).X t q)) = ⟨u,v,0,0,0,0⟩ := by
  rw [read_pair ha p hf hi ht,G.flat_components ha]

end Twisted.Glide

/-! Transport of tangent components by the positive square root on
    the pole. This 2 × 2 formula is equivariant in the spin frame. -/
namespace Twisted.Glide
open End8 Pole Filter Topology

def axisPair (x : Atlas.X) : Pair := ![y x, -m x]

def warp (a p : ℝ) (x : Atlas.X) (v : Pair) : Pair :=
  v + (p^2 * quotient a (1-z x^2) * (axisPair x ⬝ᵥ v)) • axisPair x

theorem z_I (s : ℝ) (x : Atlas.X) : z (rotateI s x) = z x := by
  calc
    _ = (Real.sin s^2+Real.cos s^2)*z x := by
      simp [z,rotateI,-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem axis_I (s : ℝ) (x : Atlas.X) :
    axisPair (rotateI s x) = Pole.rotate (-(2*s)) (axisPair x) := by
  funext i
  fin_cases i <;> simp [axisPair,y,m,rotateI,Pole.rotate,Real.cos_two_mul',Real.sin_two_mul] <;> poly_close

theorem rot_inner (u : ℝ) (x y : Pair) :
    Pole.rotate u x ⬝ᵥ Pole.rotate u y = x ⬝ᵥ y := by
  calc
    _ = (Real.sin u^2+Real.cos u^2)*(x ⬝ᵥ y) := by
      simp [Pole.rotate,dotProduct,Fin.sum_univ_succ,-Real.sin_sq_add_cos_sq,
        -Real.cos_sq_add_sin_sq]; poly_close
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem warp_frame (a p s : ℝ) (x : Atlas.X) (v : Pair) :
    warp a p (rotateI s x) (Pole.rotate (-(2*s)) v) =
      Pole.rotate (-(2*s)) (warp a p x v) := by
  rw [warp,z_I,axis_I,rot_inner,warp]
  funext i
  fin_cases i <;> simp [Pole.rotate] <;> poly_close

theorem warp_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ContDiff ℝ ∞ (fun r : Atlas.X × Pair => warp a p r.1 r.2) := by
  have hz : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => quotient a (1-z r.1^2)) :=
    (contDiff_infty.mpr (quotient_smooth ha)).comp
      (f:=fun r : Atlas.X × Pair => 1-z r.1^2) (by unfold z; fun_prop)
  have hu : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => axisPair r.1) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [axisPair,m,y] <;> fun_prop
  have hd : ContDiff ℝ ∞ (fun r : Atlas.X × Pair => axisPair r.1 ⬝ᵥ r.2) := by
    simp [dotProduct,Fin.sum_univ_succ,axisPair,m,y]
    fun_prop
  exact contDiff_snd.add (((contDiff_const.mul hz).mul hd).smul hu)

theorem warp_tangent (a p : ℝ) (q : Label) (v : Atlas.X) (hv : q.val ⬝ᵥ v = 0) :
    warp a p q.val (Core.tangent q.val v) = ![alpha a p q.val v,beta a p q.val v] := by
  have he : Core.tangent q.val v = ![Coframe.k q.val v,Coframe.j q.val v] := by
    funext i
    fin_cases i <;> simp [Core.tangent,Hopf.σ₃,Hopf.σ₂,Coframe.k,Coframe.j,
      dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ] <;> poly_close
  rw [he]
  have hd : axisPair q.val ⬝ᵥ ![Coframe.k q.val v,Coframe.j q.val v] = radialZ q.val v := by
    rw [Coframe.Z q v hv]
    simp [axisPair,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg]
  rw [warp,hd]
  funext i
  fin_cases i <;> simp [axisPair,alpha,beta,Coframe.k,Coframe.j] <;> poly_close

theorem warp_field {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) :
    warp a p q.val (Core.tangent q.val (field a p q.val)) = axis := by
  rw [warp_tangent _ _ _ _ ((dotProduct_comm _ _).trans (field_tangent _ _ _)),
    alpha_field ha,beta_field]
  rfl

theorem tangent_rotateI (s : ℝ) (x v : Atlas.X) :
    Core.tangent (rotateI s x) (rotateI s v) =
      Pole.rotate (-(2*s)) (Core.tangent x v) := by
  funext i
  fin_cases i <;> simp [Core.tangent,rotateI,Pole.rotate,Real.cos_two_mul',Real.sin_two_mul,
    Hopf.σ₃,Hopf.σ₂] <;> poly_close

theorem rotateI_deriv {f : ℝ → Atlas.X} {x : Atlas.X} {t : ℝ}
    (hf : HasDerivAt f x t) (s : ℝ) :
    HasDerivAt (fun r => rotateI s (f r)) (rotateI s x) t := by
  have hh := hasDerivAt_pi.mp hf
  have hg : HasDerivAt (fun r => generatorI (f r)) (generatorI x) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hh 1).neg
    · exact hh 0
    · exact hh 3
    · exact (hh 2).neg
  exact (hf.const_smul (Real.cos s)).fun_add (hg.const_smul (Real.sin s))

end Twisted.Glide

/-! The transported, purely tangential tensor on the fixed chart atlas.
    The regular formula is evaluated using the physical spin label. -/
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf Kernel9 Filter Topology

def angular (a p : ℝ) (c : Chart) (x : Atlas.X) : Atlas.X →ₗ[ℝ] Pair where
  toFun v := warp a p (labelValue c x) (Core.angular c x v)
  map_add' u v := by
    have h : Core.angular c x (u+v) = Core.angular c x u + Core.angular c x v := by
      funext i
      fin_cases i
      · exact (form .angular c x).map_add u v
      · exact (form .second c x).map_add u v
    rw [h,warp,dotProduct_add,mul_add,add_smul,warp,warp]; abel
  map_smul' r v := by
    have h : Core.angular c x (r • v) = r • Core.angular c x v := by
      funext i
      fin_cases i
      · exact (form .angular c x).map_smul r v
      · exact (form .second c x).map_smul r v
    rw [h,warp,dotProduct_smul,warp]
    simp [smul_add,smul_smul,mul_left_comm]

def valueAt (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    (c : Chart) (x u v : Atlas.X) : ℝ :=
  if hx : Atlas.w x ≠ 0 then
    b (time c x) * T (label c x hx) axis (angular a p c x u) (angular a p c x v)
  else 0

def lift (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor) : Atlas.Tensor :=
  fun c x i j => valueAt a p b T c x (Pi.single i 1) (Pi.single j 1)

def tangential (a p : ℝ) :=
  lift a p bMinus tensorMinus + lift a p bPlus tensorPlus

theorem contract (B : Atlas.X →ₗ[ℝ] Pair) (u : Atlas.X) :
    ∑ i, u i • B (Pi.single i 1) = B u := by
  have he : (∑ i, u i • (Pi.single i 1 : Atlas.X)) = u := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul] using congrArg B he

theorem eval_lift (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    (c : Chart) (x u v : Atlas.X) :
    Atlas.eval (lift a p b T) c x u v = valueAt a p b T c x u v := by
  by_cases hx : Atlas.w x ≠ 0
  · conv_rhs => rw [valueAt,dif_pos hx,← contract (angular a p c x) u,← contract (angular a p c x) v]
    simp only [Atlas.eval,lift,valueAt,dif_pos hx,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    poly_close
  · simp [Atlas.eval,lift,valueAt,hx]

theorem angular_change (a p : ℝ) {c d : Chart} {x : Atlas.X} (hw : Atlas.w x ≠ 0)
    (h : overlap c d x) (u : Atlas.X) :
    angular a p d (chartChange c d x) (fderiv ℝ (chartChange c d) x u) =
      angular a p c x u := by
  simp only [angular,LinearMap.coe_mk,AddHom.coe_mk,Core.angular,
    chartComponent_change hw h,← labelValue_eq h.samePoint]

theorem lift_change (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor)
    {c d : Chart} {x : Atlas.X} (h : overlap c d x) (u v : Atlas.X) :
    Atlas.eval (lift a p b T) c x u v = Atlas.eval (lift a p b T) d (chartChange c d x)
      (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v) := by
  rw [eval_lift,eval_lift]
  have hw := Hopf.regular_iff h.samePoint
  by_cases hx : Atlas.w x ≠ 0
  · have hl : label c x hx = label d (chartChange c d x) (hw.mp hx) :=
      Subtype.ext (labelValue_eq h.samePoint)
    rw [valueAt,valueAt,dif_pos hx,dif_pos (hw.mp hx),angular_change _ _ hx h,
      angular_change _ _ hx h,time_eq h.samePoint,hl]
  · simp only [valueAt,dif_neg hx,dif_neg (mt hw.mpr hx)]

theorem compatible (a p : ℝ) (b : ℝ → ℝ) (T : Label → Pole.Tensor) :
    Compatible (lift a p b T) := by
  constructor
  · intro i j x hz u v
    have he : chartChange (i,j) (!i,j) = changeBase j := by
      funext y; cases i <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using lift_change a p b T
      (samePoint_iff_change.mp (SamePoint.base i j x hz)).1 u v
  · intro i j x hw u v
    have he : chartChange (i,j) (i,!j) = changeFiber := by
      funext y; cases j <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using lift_change a p b T
      (samePoint_iff_change.mp (SamePoint.fiber i j x hw)).1 u v

theorem symmetric (a p : ℝ) (b : ℝ → ℝ) {T : Label → Pole.Tensor}
    (ht : ∀ q, TraceFreeSymm (T q)) (c : Chart) (x : Atlas.X) (i j : I4) :
    lift a p b T c x i j = lift a p b T c x j i := by
  unfold lift valueAt
  split
  · exact congrArg (_ * ·) ((ht _).1 _ _ _)
  · rfl

/-! Smooth extension of the transported end lift in physical Cartesian
    coordinates, including both cores of the twisted bundle. -/
def horizontal (a p : ℝ) (c : Chart) (x v : Atlas.X) : Pair :=
  warp a p (Core.sectionValue c x) (Core.horizontal c x v)

def cartesian (a p : ℝ) (T : Label → Pole.Tensor) (c : Chart) (x u v : Atlas.X) :=
  T (Core.sectionLabel c x) (Core.normal c x)
    (horizontal a p c x u) (horizontal a p c x v)

theorem cartesian_eq (a p : ℝ) (T : Label → Pole.Tensor)
    (he : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    cartesian a p T c x u v = chartDepth c x *
      T (label c x hw) axis (angular a p c x u) (angular a p c x v) := by
  have hq : labelValue c x = rotateI (Core.angle c x) (Core.sectionValue c x) :=
    congrArg Subtype.val (Core.label_spin c hw)
  have hu (w : Atlas.X) : angular a p c x w =
      Pole.rotate (-(2*Core.angle c x)) (horizontal a p c x w) := by
    change warp a p (labelValue c x) (Core.angular c x w) = _
    unfold horizontal
    rw [hq,← warp_frame,← Core.rotate_angular c hw w,rotate_add,neg_add_cancel,rotate_zero]
  rw [hu,hu,Core.label_spin c hw,he,rotate_add,rotate_add,add_neg_cancel,rotate_zero,
    rotate_zero,cartesian,Core.normal_eq c hw,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul]

variable {a : ℝ} (ha : 0 < a) (p : ℝ)
variable {T : Label → Pole.Tensor}

include ha in
theorem cartesian_smooth
    (hs : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧
      ∀ q : Label, B q.val = asContinuous (T q))
    (c : Chart) (u v : Atlas.X) : ContDiff ℝ ∞ (fun x => cartesian a p T c x u v) := by
  obtain ⟨B,hB,he⟩ := hs
  have hm (w : Atlas.X) : ContDiff ℝ ∞ (fun x => horizontal a p c x w) :=
    (warp_smooth ha p).comp (f := fun x => (Core.sectionValue c x,Core.horizontal c x w))
      ((Core.section_smooth c).prodMk (Core.horizontal_smooth c w))
  have eq : (fun x => cartesian a p T c x u v) = fun x =>
      B (Core.sectionValue c x) (Core.normal c x)
        (horizontal a p c x u) (horizontal a p c x v) := by
    funext x; rw [Core.sectionValue,he]; rfl
  rw [eq]
  exact (((hB.comp (Core.section_smooth c)).clm_apply
    (Core.normal_smooth c)).clm_apply (hm u)).clm_apply (hm v)

include ha in
theorem angular_smooth (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => angular a p c y u) x := by
  have h : ContDiffAt ℝ ∞ (fun y => Core.angular c y u) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact form_smooth .angular c hw u
    · exact form_smooth .second c hw u
  exact (warp_smooth ha p).contDiffAt.comp x
    (f := fun y => (labelValue c y, Core.angular c y u)) ((labelValue_smooth c hw).prodMk h)

include ha in
theorem regular_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧ ∀ q : Label, B q.val = asContinuous (T q))
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    ContDiffAt ℝ ∞ (fun y => valueAt a p b T c y u v) x := by
  obtain ⟨B,hB,he⟩ := hs
  have hx := ((hB.contDiffAt.comp x (labelValue_smooth c hw)).clm_apply
      (contDiffAt_const (c := axis))).clm_apply (angular_smooth ha p c hw u)
  have hh := (hb.contDiffAt.comp x (time_smooth c hw)).mul
    (hx.clm_apply (angular_smooth ha p c hw v))
  apply hh.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [valueAt,dif_pos hy]
  simp only [Function.comp_apply]
  rw [show labelValue c y = (label c y hy).val from rfl,he]
  rfl

theorem local_eq (a p : ℝ) (c : Chart) {x : Atlas.X} (hx : chartDepth c x < 1/4)
    (u v : Atlas.X) :
    valueAt a p bMinus tensorMinus c x u v + valueAt a p bPlus tensorPlus c x u v =
      cartesian a p (if c.2 then tensorPlus else tensorMinus) c x u v := by
  by_cases hw : Atlas.w x ≠ 0
  · rw [valueAt,valueAt,dif_pos hw,dif_pos hw]
    by_cases h : c.2 = true
    · rw [if_pos h,cartesian_eq a p _ tensorPlus_equivariant c hw,chartDepth_eq c hw,if_pos h]
      rw [chartDepth_eq c hw,if_pos h] at hx
      obtain ⟨hm,hp,_,_⟩ := right_profiles (t:= time c x) (by linarith)
      rw [hm,hp,zero_mul,zero_add]
    · rw [if_neg h,cartesian_eq a p _ tensorMinus_equivariant c hw,chartDepth_eq c hw,if_neg h]
      rw [chartDepth_eq c hw,if_neg h] at hx
      obtain ⟨hm,hp,_,_⟩ := left_profiles hx
      rw [hm,hp,zero_mul,add_zero]
  · push Not at hw
    simp [valueAt,cartesian,hw,Core.normal_zero c hw]

include ha in
theorem variation : Atlas.Variation (tangential a p) := by
  refine ⟨?_,fun c x i j => congrArg₂ (· + ·)
    (symmetric a p _ tensorMinus_trace c x i j) (symmetric a p _ tensorPlus_trace c x i j),
    compatible_add (compatible _ _ _ _) (compatible _ _ _ _)⟩
  intro c i j n
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hw : Atlas.w x ≠ 0
  · exact contDiffAt_infty.mp
      ((regular_smooth ha p bMinus_smooth tensorMinus_smooth c hw (Pi.single i 1) (Pi.single j 1)).add
       (regular_smooth ha p bPlus_smooth tensorPlus_smooth c hw (Pi.single i 1) (Pi.single j 1))) n
  · push Not at hw
    have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    have hh : ∀ᶠ y in 𝓝 x, chartDepth c y < 1/4 :=
      hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hw]; norm_num))
    have hT : ∃ B : Atlas.X → CTensor, ContDiff ℝ ∞ B ∧
        ∀ q : Label, B q.val = asContinuous ((if c.2 then tensorPlus else tensorMinus) q) := by
      split
      · exact tensorPlus_smooth
      · exact tensorMinus_smooth
    apply (contDiff_infty.mp (cartesian_smooth ha p hT c (Pi.single i 1)
      (Pi.single j 1)) n).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    exact local_eq a p c hy _ _

end Twisted.Glide.Lift

/-! Evaluation on the radial and flowing tangent vectors. The final
    angle can depend on the spin label and need not have finite weights. -/
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf AngularCharts Kernel9 Filter Topology Return7
section
theorem ambient_path {s t : ℝ} {q : Label} {v : ℝ × Atlas.X} {w : Atlas.X}
    {τ : ℝ → ℝ} {σ : ℝ → Label}
    (ht : regular t) (hτ : τ s = t) (hσ : σ s = q)
    (h : HasDerivAt (fun u => (τ u,(σ u).val)) v s)
    (hd : HasDerivAt (fun u => parameter (chart q) (τ u,(σ u).val)) w s) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) w = v := by
  let c := chart q
  let x := point (ρ t) q
  have hw : Atlas.w x ≠ 0 := point_nonzero (ρ_pos ht) q
  have he : ambientCoords c x = (t,q.val) := ambient_recover ht (.refl _ _)
  have hu : parameter c (τ s,(σ s).val) = x := by
    rw [hτ,hσ,← he]; exact parameter_ambientCoords c hw
  have hD : HasFDerivAt (ambientCoords c) (fderiv ℝ (ambientCoords c) x)
      (parameter c (τ s,(σ s).val)) := by
    rw [hu]
    exact ((coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt
  have hn : primary c.1 (σ s).val ≠ 0 := by
    rw [hσ,← show labelValue c x = q.val from congrArg Prod.snd he]
    exact primary_ne c hw
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp
    h.continuousAt.snd).eventually_ne hn
  have hs : regular (τ s) := hτ.symm ▸ ht
  apply HasDerivAt.unique _ h
  apply (hD.comp_hasDerivAt s hd).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.fst.eventually (Ioo_mem_nhds hs.1 hs.2),h₁] with u hu' hn'
  exact (ambient_recover (q:=σ u) hu' (parameter_rep (c:=c) hu' hn')).symm

theorem turn_observe {T : Label → Pole.Tensor} {f : Label → ℝ}
    (evalT : ∀ q, T q axis axis axis = f q)
    (equivT : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    (q : Label) (θ : ℝ) :
    T (spinI (-θ) q) axis (Pole.rotate (-(2*(-θ))) axis) (Pole.rotate (-(2*(-θ))) axis) =
      Real.cos θ * f q - Real.sin θ * f (spinI (Real.pi/2) q) := by
  have ht : Pole.rotate (-θ) axis = Real.cos θ • axis + Real.sin θ • perp := by
    funext i; fin_cases i <;> simp [Pole.rotate,axis,perp]
  have hp : Pole.rotate (Real.pi/2) axis = -perp := by
    funext i; fin_cases i <;> simp [Pole.rotate,axis,perp]
  have hπ : Pole.rotate (2*(Real.pi/2)) axis = -axis := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    funext i; fin_cases i <;> simp [Pole.rotate,axis]
  rw [equivT,rotate_add,add_neg_cancel,rotate_zero,← evalT,← evalT,equivT,hp,hπ,ht]
  simp [sub_eq_add_neg]

variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)

local notation "B" => Glide.cylinder ha p hf hi

/-- A fixed physical label on a radial interval. -/
theorem angular_T {t : ℝ} (ht : regular t) (q : Label)
    (h : ∀ᶠ s in 𝓝 t, A s q = A t q) :
    angular a p ((B).chart t q) ((B).point t q) ((B).T t q) = 0 := by
  have hd : HasDerivAt (fun s => (s,(A s q).val)) ((1:ℝ),(0:Atlas.X)) t := by
    apply ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (A t q).val)).congr_of_eventuallyEq
    filter_upwards [h] with s hs; rw [hs]
  have he := ambient_path (τ:=id) (σ:=fun s => A s q) ht rfl rfl hd
    (velocities ha p hf hi t q ht).1
  change warp a p (labelValue _ _) (Core.tangent _ (fderiv ℝ (ambientCoords
    (chart (A t q))) (point (ρ t) (A t q)) ((B).T t q)).2) = 0
  rw [he]
  simp [Core.tangent,σ₃,σ₂,warp]

theorem angular_X {t : ℝ} (ht : regular t) {q r : Label} {θ : ℝ}
    (h : ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    angular a p ((B).chart t q) ((B).point t q) ((B).X t q) =
      Pole.rotate (-(2*(-θ))) axis := by
  have hd : HasDerivAt (fun s => (t,(A t (flow a p s q)).val))
      ((0:ℝ),rotateI (-θ) (field a p r.val)) 0 := by
    simp only [h]
    exact (hasDerivAt_const (0:ℝ) t).prodMk (rotateI_deriv (flow_deriv ha p r) _)
  have he := ambient_path (τ:=fun _ => t) (σ:=fun s => A t (flow a p s q))
    ht rfl (congrArg (A t) (start _ _ _)) hd (velocities ha p hf hi t q ht).2
  have he' : labelValue (chart (A t q)) (point (ρ t) (A t q)) =
      rotateI (-θ) r.val := by
    have h0 := h 0
    rw [start,start] at h0
    exact (congrArg Prod.snd (ambient_recover (q := A t q) ht (.refl _ _))).trans
      (congrArg Subtype.val h0)
  change warp a p (labelValue (chart (A t q)) (point (ρ t) (A t q)))
    (Core.tangent (labelValue (chart (A t q)) (point (ρ t) (A t q)))
      (fderiv ℝ (ambientCoords (chart (A t q))) (point (ρ t) (A t q)) ((B).X t q)).2) = _
  rw [he,he',tangent_rotateI,warp_frame,warp_field ha]
end

/-! For any smooth physical collar gluing satisfying the end formulas,
    the transported lift has the required entries. Both left and right
    mixed gauge terms may subsequently be added in the linear kernel. -/

variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "B" => Glide.cylinder ha p hf hi

theorem eval_selected (b : ℝ → ℝ) (T : Label → Pole.Tensor) {t : ℝ}
    (ht : regular t) (q : Label) (u v : Atlas.X) :
    Atlas.eval (lift a p b T) ((B).chart t q) ((B).point t q) u v =
      b t * T (A t q) axis (angular a p ((B).chart t q) ((B).point t q) u)
        (angular a p ((B).chart t q) ((B).point t q) v) := by
  have hw : Atlas.w ((B).point t q) ≠ 0 := point_nonzero (ρ_pos ht) (A t q)
  have hr := Hopf.recover ht hw (show SamePoint (chart (A t q)) (point (ρ t) (A t q))
    ((B).chart t q) ((B).point t q) from .refl _ _)
  rw [eval_lift,valueAt,dif_pos hw,hr.1,hr.2]

theorem eval_one_end (b : ℝ → ℝ) (T : Label → Pole.Tensor) (f : Label → ℝ)
    (evalT : ∀ q, T q axis axis axis = f q)
    (equivT : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    {t : ℝ} (ht : regular t) (q r : Label) (θ : ℝ)
    (h : b t ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    (B).pull (lift a p b T) (B).X (B).X t q =
      b t * (Real.cos θ * f r - Real.sin θ * f (spinI (Real.pi/2) r)) ∧
    (B).pull (lift a p b T) (B).T (B).X t q = 0 ∧
    (B).pull (lift a p b T) (B).T (B).T t q = 0 := by
  simp only [Cylinder.pull,eval_selected ha hf hi b T ht]
  by_cases h0 : b t = 0
  · simp [h0]
  obtain ⟨h1,h2⟩ := h h0
  have h3 := h2 0
  rw [start,start] at h3
  rw [angular_X ha hf hi ht h2,angular_T ha hf hi ht q h1,h3,turn_observe evalT equivT]
  simp
end Twisted.Glide.Lift

namespace Twisted.Glide
open End8 Atlas Hopf.AngularCharts Kernel9 Filter Topology Return7
section
variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A) (G : Gluing a p)

/-- On each end the angular coordinates must be the physical label.
    Both equations are required only in the support of the respective lift. -/
structure Ends (A : ℝ → Label ≃ Label) (G : Gluing a p) : Prop where
  left : ∀ t, regular t → t < 1/2 → ∀ q, A t q = spinI (-G.l q.val) q
  right : ∀ t, regular t → Real.pi-1/2 < t → ∀ q,
    A t q = spinI (-G.r (G.Q q).val) (G.Q q)

local notation "B" => Glide.cylinder ha p hf hi

theorem tangent_data (he : Ends A G) :
    Return7.Tangential (B) (Lift.tangential a p)
      (tilted (fun q => G.l q.val) minus)
      (fun q => tilted (fun y => G.r y.val) plus (G.Q q)) := by
  have hl (t : ℝ) (q : Label) (ht : regular t) :=
    Lift.eval_one_end ha hf hi bMinus tensorMinus minus tensorMinus_value
      tensorMinus_equivariant ht q q (G.l q.val) (by
        intro hn
        have ht' : t < 1/2 := lt_of_not_ge (fun h => hn (bMinus_zero h))
        constructor
        · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds ht'] with s hs hr
          rw [he.left s hs hr,he.left t ht ht']
        · intro s
          rw [he.left t ht ht',G.leftInv])
  have hr (t : ℝ) (q : Label) (ht : regular t) :=
    Lift.eval_one_end ha hf hi bPlus tensorPlus plus tensorPlus_value
      tensorPlus_equivariant ht q (G.Q q) (G.r (G.Q q).val) (by
        intro hn
        have ht' : Real.pi-1/2 < t := lt_of_not_ge (fun h => hn (bPlus_zero h))
        constructor
        · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds ht'] with s hs hh
          rw [he.right s hs hh,he.right t ht ht']
        · intro s
          rw [he.right t ht ht',G.commutes,G.rightInv])
  have hadd (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) :
      (B).pull (Lift.tangential a p) Y Z t q =
        (B).pull (Lift.lift a p bMinus tensorMinus) Y Z t q +
        (B).pull (Lift.lift a p bPlus tensorPlus) Y Z t q := Kernel9.eval_add _ _ _ _ _ _
  constructor
  · intro t q ht
    rw [hadd,(hl t q ht).1,(hr t q ht).1]
    rfl
  · intro t q ht
    rw [hadd,(hl t q ht).2.1,(hr t q ht).2.1,add_zero]
  · intro t q ht
    rw [hadd,(hl t q ht).2.2,(hr t q ht).2.2,add_zero]
end

/-! An explicit smooth first variation for the actual deformed cylinder.
    Its three flat components are computed before invoking the kernel
    identity. The later mixed gauge additions are separate. -/

variable {a p d : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A) (G : Gluing a p)
    (h : Return (flow a p) (τ a p) (δ a p) d)
local notation "B" => Glide.cylinder ha p hf hi
local notation "O" => coords ha p hf hi

def Gluing.Fm (q : Label) := tilted (fun x => G.l x.val) minus q
def Gluing.Fp (q : Label) := tilted (fun x => G.r x.val) plus (G.Q q)

def Gluing.solL : Solution (flow a p) G.Fm :=
  h.leftSolution (α := fun q => G.l q.val) G.leftInv

def Gluing.solR : Solution (flow a p) G.Fp :=
  h.rightSolution (β := fun q => G.r q.val) G.rightInv G.Q G.commutes

include ha in
theorem Gluing.solL_smooth : SmoothLabel (G.solL h).u :=
  left_smooth_label ha h (α := fun q => G.l q.val) G.leftInv ⟨G.l,G.leftSmooth,fun _ => rfl⟩

include ha in
theorem Gluing.solR_smooth : SmoothLabel (G.solR h).u :=
  right_smooth_label ha h (β := fun q => G.r q.val) G.rightInv
    ⟨G.r,G.rightSmooth,fun _ => rfl⟩ G.commutes ⟨G.R,G.mapSmooth,G.restrict⟩

def Gluing.first : Atlas.Tensor :=
  fill (O) radialSq (Lift.tangential a p) (G.solL h) (G.solR h)

theorem Gluing.first_variation : Variation (G.first ha hf hi h) := by
  have hv := radialSq_variation ha p hf hi
    (correction_smooth (G.solL_smooth ha h) (G.solR_smooth ha h))
    (correction_support (G.solL h) (G.solR h))
  have hk := Lift.variation ha p
  exact ⟨fun c i j n => (hk.smooth c i j n).add (hv.smooth c i j n),
    fun c x i j => congrArg₂ (· + ·) (hk.symmetry c x i j) (hv.symmetry c x i j),
    compatible_add hk.transition hv.transition⟩

theorem Gluing.first_germ (c : Chart) (x : Atlas.X) (hx : Atlas.w x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, G.first ha hf hi h c y i j = Lift.tangential a p c y i j :=
  fill_germ (O) (core_charts ha p hf hi) radialSq (Lift.tangential a p)
    (G.solL h) (G.solR h) c x ((angular ha p hf hi).radialCharts.none.mpr hx)

theorem Gluing.first_entries (he : Ends A G) :
    Return7.Entries (B) (G.first ha hf hi h) (G.solL h) (G.solR h) :=
  fill_entries (O) _ _ (radialSq_dual ha p hf hi) (tangent_data ha hf hi G he)

/-- Smooth ambient extension of a fixed-time angular label map. The
    inverse coordinate charts only require smoothness on the spin sphere. -/
def labelExt (A : ℝ → Label ≃ Label) (t : ℝ) (x : Atlas.X) : Atlas.X :=
  LabelExtension.shell (LabelExtension.square x) • forwardValue A (LabelExtension.project (t,x))

theorem labelExt_eq (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :
    labelExt A t q.val = (A t q).val := by
  rw [labelExt,LabelExtension.project_eq,show LabelExtension.square q.val = 1 from q.property,
    LabelExtension.shell_one,one_smul,forwardValue,onSphere_eq]

open LabelExtension
include hf in
theorem labelExt_smooth {t : ℝ} (ht : regular t) (n : ℕ) :
    ContDiff ℝ n (labelExt A t) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hu : ContDiff ℝ n (fun y : Atlas.X => (t,y)) := contDiff_const.prodMk contDiff_id
  by_cases hx : 0 < square x
  · have he : ContDiffAt ℝ n (forwardValue A ∘ project) (t,x) :=
      ((hf n _ (project_mem (p := (t,x)) ht hx)).comp (t,x)
        (project_smooth n (t,x) hx).contDiffWithinAt
        (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hx)
    exact (shell.contDiff.comp (square_smooth n)).contDiffAt.smul (he.comp x hu.contDiffAt)
  · apply (contDiffAt_const (c := (0:Atlas.X))).congr_of_eventuallyEq
    filter_upwards [(hu.continuous.tendsto x).eventually (shell_vanish (p := (t,x)) hx)] with y hy
    exact (congrArg (fun s : ℝ => s • forwardValue A (project (t,y))) hy).trans (zero_smul _ _)
end Twisted.Glide

/-!
# The finite gluing before normal-angle changes

The two commuting factors are the contact deformation and a spin
translation. Both parameters may vary smoothly with the radius.
-/
namespace Twisted.Schedule.Spin
open Glide Resonant Hopf.AngularCharts Filter Topology

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}

theorem smooth_shift {a : ℝ} (ha : 0 < a) (P : ℝ)
    {z : ℝ → Label → Label} {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (h : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (z t q).val)
      LabelExtension.regularLabels) (k : ℕ) :
    ContDiffOn ℝ k (onSphere fun t q => (flow a P (s t) (z t q)).val)
      LabelExtension.regularLabels := by
  let f := onSphere fun t q => (z t q).val
  let g := fun q : ℝ × Atlas.X => (s q.1,P,f q)
  have hg : ContDiffOn ℝ k g LabelExtension.regularLabels :=
    ((contDiff_infty.mp hs k).comp contDiff_fst).contDiffOn.prodMk
      (contDiffOn_const.prodMk (h k))
  refine ((flow_smooth ha k).comp_contDiffOn hg).congr ?_
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have h1 := onSphere_eq (fun t q => (flow a P (s t) (z t q)).val) t q
  have h2 := onSphere_eq (fun t q => (z t q).val) t q
  exact h1.trans ((ambient_val a (s t) P (z t q)).symm.trans
    (congrArg (ambient a (s t) P) h2.symm))

namespace Plan
variable (x : Plan n u ρ C p)

theorem G_smooth {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (k : ℕ) :
    ContDiffOn ℝ k (onSphere fun t q => (x.G (r t) q).val)
      LabelExtension.regularLabels := by
  let h := initialSetup n x.hu x.hρ x.hs x.h
  let c := h.chart
  have ha := sq_pos_of_pos x.hu
  exact smooth_descent (P := amplitude n) ha c rfl rfl rfl
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n))) hr k

theorem G_add (s t : ℝ) (q : Label) : x.G (s+t) q = x.G s (x.G t q) := by
  let c := (initialSetup n x.hu x.hρ x.hs x.h).chart
  exact c.descend_add (c.contact_generator p (frequency_pos n)
    (c.flow p (frequency_pos n))) s t q

theorem G_start (q : Label) : x.G 0 q = q :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).start _

theorem G_spin (s t : ℝ) (q : Label) :
    x.G s (flow (u^2) (amplitude n) t q) = flow (u^2) (amplitude n) t (x.G s q) :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).commutes s t q

def shift (r s : ℝ) (q : Label) : Label := flow (u^2) (amplitude n) s (x.G r q)

theorem shift_add (r s r' s' : ℝ) (q : Label) :
    x.shift r s (x.shift r' s' q) = x.shift (r+r') (s+s') q := by
  rw [shift,shift,shift,x.G_spin,← x.G_add,← flow_add (sq_pos_of_pos x.hu)]

theorem shift_start (q : Label) : x.shift 0 0 q = q := by rw [shift,x.G_start,start]

def change (r s : ℝ) : Label ≃ Label where
  toFun := x.shift r s
  invFun := x.shift (-r) (-s)
  left_inv := fun q => by rw [x.shift_add,neg_add_cancel,neg_add_cancel,x.shift_start]
  right_inv := fun q => by rw [x.shift_add,add_neg_cancel,add_neg_cancel,x.shift_start]

theorem change_smooth {r s : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) :
    SmoothForward (fun t => x.change (r t) (s t)) ∧
    SmoothInverse (fun t => x.change (r t) (s t)) :=
  ⟨smooth_shift (sq_pos_of_pos x.hu) (amplitude n) hs (x.G_smooth hr),
   smooth_shift (sq_pos_of_pos x.hu) (amplitude n) hs.neg (x.G_smooth hr.neg)⟩

def glue (t : ℝ) : Label ≃ Label :=
  x.change (Real.smoothTransition (t-1) / x.L)
    (Real.smoothTransition (t-1) * (Real.pi/4))

theorem glue_smooth : SmoothForward x.glue ∧ SmoothInverse x.glue := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t-1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact x.change_smooth (h.div_const _) (h.mul contDiff_const)

theorem glue_left {t : ℝ} (ht : t ≤ 1) (q : Label) : x.glue t q = q := by
  rw [glue,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),zero_div,zero_mul]
  exact x.shift_start _

theorem glue_right {t : ℝ} (ht : 2 ≤ t) (q : Label) :
    x.glue t q = flow (u^2) (amplitude n) (Real.pi/4) (x.G (1/x.L) q) := by
  rw [glue,Real.smoothTransition.one_of_one_le (show 1 ≤ t-1 by linarith),one_mul]
  rfl

end Plan
end Twisted.Schedule.Spin

/-! A concrete deformed first variation before the two additional
    normal rotations and the four mixed gauge terms. This includes the
    nontrivial contact deformation in the angular gluing. -/
namespace Twisted.Schedule.Spin.Plan
open Glide Resonant Hopf.AngularCharts Filter Topology

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}
variable (x : Plan n u ρ C p)

def preTilt : Gluing (u^2) (amplitude n) where
  l _ := 0
  r _ := 0
  Q q := x.glue 2 q
  R := labelExt x.glue 2
  leftSmooth _ := contDiff_const
  rightSmooth _ := contDiff_const
  mapSmooth := labelExt_smooth x.glue_smooth.1
    (t:=2) ⟨by norm_num,by linarith [Real.pi_gt_three]⟩
  restrict := labelExt_eq x.glue 2
  leftInv _ _ := rfl
  rightInv _ _ := rfl
  commutes t q := by
    rw [x.glue_right le_rfl,x.glue_right le_rfl,x.G_spin,
      ← flow_add (sq_pos_of_pos x.hu),add_comm,flow_add (sq_pos_of_pos x.hu)]

end Twisted.Schedule.Spin.Plan

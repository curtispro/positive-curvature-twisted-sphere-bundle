import FamCoreRowData

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1300000

/- Reuse one proof of finite exhaustion for the four frame indices. -/
theorem Twisted.forallFour (P : Fin 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

/- Exact Cartesian length and coefficients of the Taylor polynomial. -/
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)

def R (z : ℝ) := (z+4)/denom z
def J (z : ℝ) := (7-2*z-z^2)/((1+z)^2*denom z)
def horiz (a p : ℝ) (c : Chart) (x v : X) := round c x v + stretchTerm a p c x v
def coupling (a p : ℝ) (c : Chart) (x v : X) :=
  2*(radial c x v*innerF x v+W a p c x v*areaF x v) +
    norm2 x*(radial c x v^2+W a p c x v^2)

lemma conn_eq (a p : ℝ) (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    let z := fiberSquare c x
    let f := lam c x ^ 2
    connLength a p c v x =
      horiz a p c x v + R z*f*(norm2 v + coupling a p c x v)
      + J z*f^2*(innerF x v + radial c x v*norm2 x)^2 := by
  have h : eval RoundAtlas.extended c x v v = RoundAtlas.cart c x v := by
    by_cases he : Atlas.w x = 0
    · exact RoundAtlas.cart_core c he v
    · rw [RoundAtlas.eval_regular c he]
      exact RoundAtlas.cart_eq c he hx v
  obtain ⟨hf,hi,hd⟩ := spin_data c x v
  dsimp only
  rw [connLength,h,RoundAtlas.cart,hf,hd,hi]
  unfold horiz coupling W R J round jB
  rw [square_eq c x]
  linear_combination -(lam c x ^ 2 * norm2 x) * ((lam c x ^ 2 * norm2 x + 4) /
    denom (lam c x ^ 2 * norm2 x)) * (omega c x v - spinC a p c x v)^2 * orient_sq c

def tr (a p : ℝ) (c : Chart) (v x : X) :=
  horiz a p c x v + scale c x*(norm2 v+coupling a p c x v) +
    (lam c x^2)^2*(-15*norm2 x*norm2 v + 7*(innerF x v)^2)

lemma R_err (z : ℝ) (hz : 0 ≤ z) : R z-4+15*z = z^2*((56+15*z)/denom z) := by
  have hd := denom_pos hz
  rw [R];field_simp;unfold denom; poly_close

def E (z : ℝ) := (56+15*z)/denom z

lemma rema (z f L h t y M : ℝ) (hz : 0 ≤ z) (he : z=f*y) :
    R z*f*(M+t) + J z*f^2*(h+L*y)^2 -
      (4*f*(M+t)+f^2*(-15*y*M+7*h^2)) =
    (f^2*E z*(f*(M+t))*y - 15*f^2*t + J z*f^2*L*(2*h+L*y))*y +
      ((J z-7)*f^2)*h*h := by
  have h₀ : R z - 4 + 15*z = z^2*E z := R_err z hz
  subst z
  linear_combination f*(M+t)*h₀

lemma radial_smooth (c : Chart) (v : X) : ContDiff ℝ ∞ (fun x => radial c x v) :=
  (((lam_smooth c).fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const (c:=v))).div (lam_smooth c) fun x => (lam_pos c x).ne'

lemma W_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => W a p c x v) := by
  have h := Core.section_smooth c
  have hd : ContDiff ℝ ∞ (fun x => qvel c x v) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hs := spin_smooth ha p c v
  unfold W omega σ₁
  fun_prop

lemma coupling_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => coupling a p c x v) := by
  have h := radial_smooth c v
  have hs := W_smooth ha p c v
  unfold coupling innerF norm2 areaF
  fun_prop

lemma horiz_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => horiz a p c x v) := by
  have h := Core.D_smooth c
  exact (contDiff_const.div (h.pow 4) (fun x => pow_ne_zero _ (Core.D_pos c x).ne')).add
    (stretch_smooth ha p c v)

/- Terms discarded in the Cartesian expression have zero two-jet. -/

def high (a p : ℝ) (c : Chart) (v x : X) :=
  let f := lam c x^2
  let z := fiberSquare c x
  let t := coupling a p c x v
  let h := innerF x v
  let L := radial c x v
  f^2*E z*(f*(norm2 v+t))*norm2 x - 15*f^2*t + J z*f^2*L*(2*h+L*norm2 x)

lemma tr_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (tr a p c v) := by
  have hl := lam_smooth c
  have hs := scale_smooth c
  have hh := horiz_smooth ha p c v
  have ht := coupling_smooth ha p c v
  unfold tr innerF norm2
  fun_prop

lemma je (c : Chart) :
    ContDiff ℝ ∞ (fun x => J (fiberSquare c x)) ∧
    ContDiff ℝ ∞ (fun x => E (fiberSquare c x)) := by
  have hs := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom;fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hc (x : X) : 1+fiberSquare c x ≠ 0 := by linarith [fiberSquare_nonneg c x]
  exact ⟨(show ContDiff ℝ ∞ (fun x => 7-2*fiberSquare c x-fiberSquare c x^2) by fun_prop).div
    (((contDiff_const (c:=(1:ℝ))).add hs |>.pow 2).mul hd)
    (fun x => mul_ne_zero (pow_ne_zero _ (hc x)) (hn x)),
    (contDiff_const.add (contDiff_const.mul hs)).div hd hn⟩

lemma high_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (high a p c v) := by
  have hl := lam_smooth c
  have hr := radial_smooth c v
  have ht := coupling_smooth ha p c v
  obtain ⟨hj,he⟩ := je c
  unfold high innerF norm2
  dsimp only
  fun_prop

lemma error1 {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X)
    {x : X} (hx : Atlas.w x = 0) :
    JetEq x (fun y => high a p c v y*norm2 y) (fun _ => 0) := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  have h : high a p c v x = 0 := by simp [high,coupling,areaF,innerF,norm2,h₂,h₃]
  have hh := high_smooth ha p c v
  have h1 := JetEq.triple hh (contDiff_apply ℝ ℝ 2) (contDiff_apply ℝ ℝ 2) h h₂ h₂
  have h2 := JetEq.triple hh (contDiff_apply ℝ ℝ 3) (contDiff_apply ℝ ℝ 3) h h₃ h₃
  simpa only [norm2,mul_add,sq,mul_assoc,add_zero] using h1.add h2

lemma taylor {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X)
    {x : X} (hx : Atlas.w x = 0) (hc : ContDiff ℝ ∞ (connLength a p c v)) :
    JetEq x (connLength a p c v) (tr a p c v) := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  have hh : innerF x v=0 := by simp [innerF,h₂,h₃]
  have hi : ContDiff ℝ ∞ (fun y => innerF y v) := by unfold innerF;fun_prop
  have hz : (J (fiberSquare c x)-7)*(lam c x ^2)^2=0 := by
    simp [fiberSquare,hx,J,denom]
  have ht := JetEq.triple (((je c).1.sub (contDiff_const (c:=(7:ℝ)))).mul
    (((lam_smooth c).pow 2).pow 2)) hi hi hz hh hh
  have he := (JetEq.refl x (tr_smooth ha p c v)).add ((error1 ha p c v hx).add ht)
  simp only [add_zero] at he
  apply he.congr hc
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1 by rw [chartDepth_zero c hx];norm_num))] with y hy
  rw [conn_eq a p c hy]
  unfold tr high scale
  linear_combination rema (fiberSquare c y) (lam c y^2) (radial c y v) (innerF y v)
    (coupling a p c y v) (norm2 y) (norm2 v) (fiberSquare_nonneg c y) (square_eq c y)

/- Base dependence and linearity of the three covectors. -/

def Base {E : Type*} (f : X → E) : Prop :=
  ∀ x y : X, x 0=y 0 → x 1=y 1 → f x=f y

lemma Base.vel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : Base f) (hs : ContDiff ℝ ∞ f) (v : X) :
    Base (fun x => fderiv ℝ f x v) := by
  intro x y h₀ h₁
  exact (along hs x v).unique ((along hs y v).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h _ _ (by simp [h₀]) (by simp [h₁])))

lemma Base.vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : Base f) (hs : ContDiff ℝ ∞ f) (x v : X) (h₀ : v 0=0) (h₁ : v 1=0) :
    fderiv ℝ f x v = 0 :=
  (along hs x v).unique ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h _ _ (by simp [h₀]) (by simp [h₁])))

lemma Base.zero {f : X → ℝ} (h : Base f) (hs : ContDiff ℝ ∞ f) {i : I4}
    (hi : 2 ≤ i.val) : partialD i f = fun _ => 0 := by
  ext x
  exact h.vanish hs x _ (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi])
    (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi])

lemma sec_base (c : Chart) : Base (Core.sectionValue c) := by
  intro x y h₁ h₂
  have he : Core.base x = Core.base y := by simp [Core.base,Atlas.z,h₁,h₂]
  change labelValue _ (Core.base x) = labelValue _ (Core.base y)
  rw [he]

lemma lam_base (c : Chart) : Base (lam c) := by
  intro x y h₁ h₂
  simp [lam,Core.D,Core.base,Atlas.z,h₁,h₂]

lemma horiz_base (a p : ℝ) (c : Chart) (v : X) : Base (fun x => horiz a p c x v) := by
  intro x y h₁ h₂
  simp only [horiz,round,stretchTerm,baseZ,LinearMap.coe_mk,AddHom.coe_mk,Core.horizontal]
  simp only [(sec_base c).vel (Core.section_smooth c) v x y h₁ h₂,sec_base c x y h₁ h₂]
  simp [Core.D,Core.base,Atlas.z,h₁,h₂]

lemma radial_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    radial c x (Atlas.e i) = 0 := by
  rw [radial,slope,(lam_base c).vanish (lam_smooth c) x _
    (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi]) (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi]),zero_div]

lemma section_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    fderiv ℝ (Core.sectionValue c) x (Atlas.e i) = 0 :=
  (sec_base c).vanish (Core.section_smooth c) x _
    (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi]) (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi])

lemma W_zero (a p : ℝ) (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    W a p c x (Atlas.e i) = 0 := by
  simp [W,omega,qvel,spinC,addSpin,Core.horizontal,section_zero c x hi,area,Core.tangent,σ₃,σ₂,σ₁]

lemma baseZ_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    baseZ c x (Atlas.e i) = 0 := by
  simp [baseZ,Core.horizontal,section_zero c x hi,dotProduct,Fin.sum_univ_succ,
    Core.tangent,σ₃,σ₂]

lemma radial_add (c : Chart) (x v u : X) :
    radial c x (v+u) = radial c x v + radial c x u := by simp [radial,slope,add_div]

lemma W_add (a p : ℝ) (c : Chart) (x v u : X) :
    W a p c x (v+u) = W a p c x v + W a p c x u := by
  simp [W,omega,qvel,spinC,addSpin,Core.horizontal,area,Core.tangent,σ₃,σ₂,σ₁]
  poly_close

/- Cartesian metric entries through second order, polarized once. -/

def pol (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  (tr a p c (Atlas.e i + Atlas.e j) x - tr a p c (Atlas.e i) x - tr a p c (Atlas.e j) x)/2

lemma pol_jets {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
    (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hx : Atlas.w x = 0) :
    Jets (conn a p) (pol a p) c x := by
  have h (v : X) := taylor ha p c v hx (length_jet ha hi he hg hε hb c hx v).right
  intro i j
  let u := Atlas.e i
  let v := Atlas.e j
  have ht := (((h (u+v)).sub (h u)).sub (h v)).mul (JetEq.refl x (contDiff_const (c:=(2:ℝ)⁻¹)))
  have ha' : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
  simpa only [pol,conn,div_eq_mul_inv,ha'] using ht

def base (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  (horiz a p c x (Atlas.e i+Atlas.e j) - horiz a p c x (Atlas.e i) - horiz a p c x (Atlas.e j))/2
def P (c : Chart) (i : I4) (x : X) := scale c x * radial c x (Atlas.e i)
def Q (a p : ℝ) (c : Chart) (i : I4) (x : X) := scale c x * W a p c x (Atlas.e i)
def T (a p : ℝ) (c : Chart) (i j : I4) (x : X) := scale c x *
  (radial c x (Atlas.e i) * radial c x (Atlas.e j) + W a p c x (Atlas.e i)* W a p c x (Atlas.e j))
def K (c : Chart) (x : X) := (lam c x^2)^2

lemma base_expr (a p : ℝ) (c : Chart) (i j : I4) (x : X) :
    base a p c i j x =
    (Atlas.e i 0*Atlas.e j 0+Atlas.e i 1*Atlas.e j 1)/Core.D c x^4+
      latitude a p (Core.sectionValue c x)*baseZ c x (Atlas.e i)*baseZ c x (Atlas.e j) := by
  unfold base horiz round
  simp only [stretchTerm,Pi.add_apply,map_add]
  poly_close

lemma pol_expr (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    pol a p c x i j =
    base a p c i j x + T a p c i j x * norm2 x +
    (P c i x * innerF x (Atlas.e j) + Q a p c i x * areaF x (Atlas.e j)) +
    (P c j x * innerF x (Atlas.e i) + Q a p c j x * areaF x (Atlas.e i)) +
    (scale c x*innerF (Atlas.e i) (Atlas.e j) +
     K c x*(-15*norm2 x*innerF (Atlas.e i) (Atlas.e j)+7*innerF x (Atlas.e i)*innerF x (Atlas.e j))) := by
  unfold pol tr base coupling T P Q K norm2 innerF areaF
  simp only [Pi.add_apply,W_add,radial_add]
  poly_close

lemma pol_sym (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    pol a p c x j i = pol a p c x i j := by unfold pol;rw [add_comm (Atlas.e j)];ring

lemma pol_bb (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : i.val < 2) (hj : j.val < 2) :
    pol a p c x i j = base a p c i j x + T a p c i j x * norm2 x := by
  rw [pol_expr]
  have h (k : I4) (hk : k.val < 2) : Atlas.e k 2 = 0 ∧ Atlas.e k 3=0 := by
    fin_cases k <;> simp [Atlas.e] at *
  simp only [innerF,areaF,(h i hi).1,(h i hi).2,(h j hj).1,(h j hj).2]
  poly_close

lemma pol_bn (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : i.val < 2) (hj : 2 ≤ j.val) :
    pol a p c x i j =
      P c i x * innerF x (Atlas.e j) + Q a p c i x * areaF x (Atlas.e j) := by
  rw [pol_expr]
  have h : Atlas.e i 2 = 0 ∧ Atlas.e i 3=0 := by fin_cases i <;> simp [Atlas.e] at *
  have u : Atlas.e j 0 = 0 ∧ Atlas.e j 1=0 := by fin_cases j <;> simp [Atlas.e] at *
  simp [base_expr,T,P,Q,innerF,areaF,h.1,h.2,u.1,u.2,radial_zero c x hj,
    W_zero a p c x hj,baseZ_zero c x hj]

lemma pol_nn (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    pol a p c x i j =
      scale c x*innerF (Atlas.e i) (Atlas.e j)+
      K c x*(-15*norm2 x*innerF (Atlas.e i) (Atlas.e j)+7*innerF x (Atlas.e i)*innerF x (Atlas.e j)) := by
  rw [pol_expr]
  have u : Atlas.e j 0 = 0 ∧ Atlas.e j 1=0 := by fin_cases j <;> simp [Atlas.e] at *
  simp [base_expr,T,P,Q,u.1,u.2,radial_zero c x hi,radial_zero c x hj,W_zero a p c x hi,
    W_zero a p c x hj,baseZ_zero c x hj]

/- Partial derivative rules for the affine coordinates used at each pole. -/
section
variable {f g : X → ℝ}

lemma pd_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I4) (x : X) :
    partialD i (fun y => f y*g y) x = partialD i f x*g x+f x*partialD i g x := by
  have h := (along hf x (Atlas.e i)).fun_mul (along hg x (Atlas.e i))
  simpa [partialD] using (along (hf.mul hg) x (Atlas.e i)).unique h

lemma pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : I4) (x : X) :
    partialD i (fun y => f y+g y) x = partialD i f x+partialD i g x := by
  exact (along (hf.add hg) x (Atlas.e i)).unique
    ((along hf x (Atlas.e i)).fun_add (along hg x (Atlas.e i)))

lemma pd_const (i : I4) (t : ℝ) : partialD i (fun _ => t) = fun _ => 0 := by
  ext; simp [partialD]

lemma pd_coord (i j : I4) (x : X) : partialD i (fun y => y j) x = Atlas.e i j :=
  (along (contDiff_apply ℝ ℝ j) x (Atlas.e i)).unique (hasDerivAt_pi.mp (line x (Atlas.e i)) j)

lemma pd_inner (v : X) (i : I4) :
    partialD i (fun x => innerF x v) = fun _ => innerF (Atlas.e i) v := by
  ext x
  unfold innerF
  simp (disch := fun_prop) only [pd_add,pd_mul,
    pd_coord,pd_const,mul_zero,add_zero]

lemma pd_area (v : X) (i : I4) :
    partialD i (fun x => areaF x v) = fun _ => areaF (Atlas.e i) v := by
  ext x
  have hh : (fun y => areaF y v) = fun y : X => y 2*v 3+y 3*(-v 2) := by
    ext; unfold areaF;ring
  rw [hh]
  simp (disch := fun_prop) only [pd_add,pd_mul,
    pd_coord,pd_const,mul_zero,add_zero,areaF]
  ring

lemma pd_norm2 (i : I4) :
    partialD i norm2 = fun y => 2*innerF y (Atlas.e i) := by
  ext x
  unfold norm2
  simp (disch := fun_prop) only [sq,pd_add,pd_mul,
    pd_coord,innerF]
  ring

lemma pd_scale (c : Chart) (i : I4) :
    partialD i (scale c) = fun x => 2*P c i x := by
  ext x
  have h := lam_smooth c
  have hh := lam_pos c x
  unfold P radial slope
  have he : scale c = fun x => 4*(lam c x*lam c x) := by ext; rw [scale,sq]
  rw [he,pd_mul contDiff_const (h.mul h),pd_mul h h,pd_const]
  unfold partialD
  field_simp
  poly_close

lemma pd_swap (hf : ContDiff ℝ ∞ f) (x : X) (i j : I4) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have hd := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold partialD
  rw [(hd.clm_apply (hasFDerivAt_const (Atlas.e j) x)).fderiv,
    (hd.clm_apply (hasFDerivAt_const (Atlas.e i) x)).fderiv]
  simpa using ((contDiff_infty.mp hf 2).contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) (Atlas.e i) (Atlas.e j)

lemma pd2_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : I4) (x : X) :
    partialD j (partialD i (fun y => f y+g y)) x =
      partialD j (partialD i f) x+partialD j (partialD i g) x := by
  rw [funext (pd_add hf hg i),pd_add (CoreRow.pd_cont hf i) (CoreRow.pd_cont hg i)]

lemma pd2_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : I4) (x : X) :
    partialD j (partialD i (fun y => f y*g y)) x =
    partialD j (partialD i f) x*g x+partialD i f x * partialD j g x+
      (partialD j f x * partialD i g x + f x*partialD j (partialD i g) x) := by
  have h₁ := CoreRow.pd_cont hf i
  have h₂ := CoreRow.pd_cont hg i
  rw [funext (pd_mul hf hg i),pd_add (h₁.mul hg) (hf.mul h₂),pd_mul h₁ hg,pd_mul hf h₂]
end

/- The metric first derivatives and mixed second derivatives at a core. -/
section
lemma smoothP (c : Chart) (i : I4) : ContDiff ℝ ∞ (P c i) :=
  (scale_smooth c).mul (radial_smooth c _)
lemma smoothQ {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i : I4) :
    ContDiff ℝ ∞ (Q a p c i) := (scale_smooth c).mul (W_smooth ha p c _)
lemma smoothT {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (T a p c i j) := (scale_smooth c).mul
      (((radial_smooth c _).mul (radial_smooth c _)).add ((W_smooth ha p c _).mul (W_smooth ha p c _)))
lemma smoothBase {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (base a p c i j) :=
  (((horiz_smooth ha p c _).sub (horiz_smooth ha p c _)).sub (horiz_smooth ha p c _)).div_const _
lemma baseB (a p : ℝ) (c : Chart) (i j : I4) : Base (base a p c i j) := by
  intro x y h₀ h₁;unfold base;simp only [horiz_base a p c _ x y h₀ h₁]
lemma smNorm : ContDiff ℝ ∞ norm2 := by unfold norm2;fun_prop
lemma smInner (v : X) : ContDiff ℝ ∞ (fun y => innerF y v) := by unfold innerF;fun_prop
lemma smArea (v : X) : ContDiff ℝ ∞ (fun y => areaF y v) := by unfold areaF;fun_prop
lemma smK (c : Chart) : ContDiff ℝ ∞ (K c) := ((lam_smooth c).pow 2).pow 2

def D (i j : I4) := innerF (Atlas.e i) (Atlas.e j)
def A (i j : I4) := areaF (Atlas.e i) (Atlas.e j)
lemma Dswap (i j : I4) : D j i = D i j := by unfold D innerF;ring
lemma Aswap (i j : I4) : A j i = -A i j := by unfold A areaF;ring
lemma Dz {i : I4} (hi : i.val < 2) (j : I4) : D i j = 0 := by
  fin_cases i <;> simp [D,innerF,Atlas.e] at *
lemma Az {i : I4} (hi : i.val < 2) (j : I4) : A i j = 0 := by
  fin_cases i <;> simp [A,areaF,Atlas.e] at *

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include hx in
lemma inner_zero (v : X) : innerF x v=0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [innerF,h₁,h₂]

include hx in
lemma area_zero (v : X) : areaF x v=0 := by
  have h₁ : x 2=0 := congrArg Complex.re hx
  have h₂ : x 3=0 := congrArg Complex.im hx
  simp [areaF,h₁,h₂]

include ha hx

lemma dg_bb (hi : i.val<2) (hj : j.val<2) (k : I4) :
    dg (pol a p) c x i j k = partialD k (base a p c i j) x := by
  simp only [dg,pol_bb a p c _ hi hj]
  rw [pd_add (smoothBase ha p c i j) ((smoothT ha p c i j).mul smNorm),
    pd_mul (smoothT ha p c i j) smNorm,pd_norm2]
  simp [norm2_zero hx,inner_zero hx]

lemma dg_bn (hi : i.val<2) (hm : 2≤ m.val) (k : I4) :
    dg (pol a p) c x i m k = P c i x*D k m + Q a p c i x*A k m := by
  simp only [dg,pol_bn a p c _ hi hm]
  rw [pd_add ((smoothP c i).mul (smInner _)) ((smoothQ ha p c i).mul (smArea _)),
    pd_mul (smoothP c i) (smInner _),pd_mul (smoothQ ha p c i) (smArea _),pd_inner,pd_area]
  simp [D,A,inner_zero hx,area_zero hx]

omit ha in
lemma dg_nn (hm : 2≤ m.val) (hn : 2≤n.val) (k : I4) :
    dg (pol a p) c x m n k = 2*P c k x*D m n := by
  have hs := scale_smooth c
  have hk := smK c
  have hz := smNorm
  have hm' := smInner (Atlas.e m)
  have hn' := smInner (Atlas.e n)
  simp only [dg,pol_nn a p c _ hm hn]
  simp (disch := fun_prop) only [pd_add,pd_mul,pd_const,pd_norm2,pd_inner,pd_scale,
    norm2_zero hx,inner_zero hx,D]
  poly_close

lemma dd_bb (hi : i.val<2) (hj : j.val<2) (k l : I4) :
    ddg (pol a p) c x i j k l =
      partialD l (partialD k (base a p c i j)) x + 2*T a p c i j x*D k l := by
  simp only [ddg,dg,pol_bb a p c _ hi hj]
  rw [pd2_add (smoothBase ha p c i j) ((smoothT ha p c i j).mul smNorm),
    pd2_mul (smoothT ha p c i j) smNorm,pd_norm2,pd_norm2]
  rw [pd_mul contDiff_const (smInner _),pd_inner,pd_const]
  simp only [norm2_zero hx,inner_zero hx,D]
  unfold innerF
  poly_close

lemma dd_bn (hi : i.val<2) (hm : 2≤ m.val) (k l : I4) :
    ddg (pol a p) c x i m k l =
      partialD k (P c i) x*D l m + partialD k (Q a p c i) x*A l m +
      (partialD l (P c i) x*D k m + partialD l (Q a p c i) x*A k m) := by
  simp only [ddg,dg,pol_bn a p c _ hi hm]
  rw [pd2_add ((smoothP c i).mul (smInner _)) ((smoothQ ha p c i).mul (smArea _)),
    pd2_mul (smoothP c i) (smInner _),pd2_mul (smoothQ ha p c i) (smArea _)]
  simp only [pd_inner,pd_area,pd_const,inner_zero hx,area_zero hx,D,A]
  poly_close
end

/- Christoffel symbols along the splitting, and second normal derivatives. -/
section
variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

lemma dzP (c : Chart) {m : I4} (hm : 2 ≤ m.val) :
    P c m = fun _ => 0 := by ext; simp [P,radial_zero c _ hm]

lemma pd2_norm (k l : I4) (x : X) :
    partialD l (partialD k norm2) x = 2*D k l := by
  rw [pd_norm2,pd_mul contDiff_const (smInner _),pd_inner,pd_const,Dswap l k]
  simp [D]

include hx in
lemma dd_nn (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (k l : I4) :
    ddg (pol a p) c x m n k l =
      2*partialD l (P c k) x*D m n +
      K c x*(-30*D k l*D m n + 7*(D k m*D l n+D l m*D k n)) := by
  have hs := scale_smooth c
  have hk := smK c
  have hz := smNorm
  have hm' := smInner (Atlas.e m)
  have hn' := smInner (Atlas.e n)
  have hp := smoothP c k
  simp only [ddg,dg,pol_nn a p c _ hm hn]
  simp (disch := fun_prop) only [pd2_add,pd2_mul,pd2_norm]
  simp (disch := fun_prop) only [pd_mul,pd_add,pd_const,pd_norm2,
    pd_inner,pd_scale,norm2_zero hx,inner_zero hx,D]
  poly_close

lemma dg_swap (a p : ℝ) (c : Chart) (x : X) (i j k : I4) :
    dg (pol a p) c x j i k = dg (pol a p) c x i j k := by
  unfold dg
  simp_rw [pol_sym a p c _ i j]
lemma dd_swap (a p : ℝ) (c : Chart) (x : X) (i j k l : I4) :
    ddg (pol a p) c x j i k l = ddg (pol a p) c x i j k l := by
  unfold ddg
  simp_rw [dg_swap a p c _ i j]
lemma gamma_swap (a p : ℝ) (c : Chart) (x : X) (i j k : I4) :
    christoffel (pol a p) c x j i k = christoffel (pol a p) c x i j k := by
  unfold christoffel;rw [dg_swap a p c x i j k,add_comm]

include ha hx
lemma gamma_nn (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (k : I4) :
    christoffel (pol a p) c x m n k = 0 := by
  unfold christoffel
  rw [dg_nn p c hx hm hn]
  rcases lt_or_ge k.val 2 with hk|hk
  · rw [dg_swap a p c x k n,dg_swap a p c x k m,
      dg_bn ha p c hx hk hn,dg_bn ha p c hx hk hm,Dswap m n,Aswap m n]
    poly_close
  · rw [dg_nn p c hx hn hk,dg_nn p c hx hm hk,dzP c hm,dzP c hn,dzP c hk];poly_close

lemma gamma_bn (hi : i.val < 2) (hm : 2 ≤ m.val) (k : I4) :
    christoffel (pol a p) c x i m k = P c i x*D m k + Q a p c i x*A m k := by
  unfold christoffel
  rw [dg_bn ha p c hx hi hm]
  rcases lt_or_ge k.val 2 with hk|hk
  · rw [dg_swap a p c x k m,dg_bn ha p c hx hk hm,dg_bb ha p c hx hi hk,
      (baseB a p c i k).zero (smoothBase ha p c i k) hm,Dswap k m,Aswap k m]
    simp [Dz hk,Dz hi,Az hk,Az hi]
  · rw [dg_nn p c hx hm hk,dg_bn ha p c hx hi hk,Dswap m k,Aswap m k]
    poly_close

lemma gamma_bb (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) :
    christoffel (pol a p) c x i j m = 0 := by
  unfold christoffel
  rw [dg_bn ha p c hx hj hm,dg_bn ha p c hx hi hm,dg_bb ha p c hx hi hj,
    (baseB a p c i j).zero (smoothBase ha p c i j) hm]
  simp [Dz hi,Dz hj,Az hi,Az hj]
end

/- Invertibility and the exact normal block at the center. -/
section
variable (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)

include hx
lemma pol_at : pol a p c x = core a p c x := by
  ext i j
  rw [pol_expr,base_expr,norm2_zero hx,inner_zero hx,area_zero hx,inner_zero hx,area_zero hx]
  rw [scale_eq,fiberScale_eq]
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;>
    simp [core,RoundAtlas.extended,hx,innerF,Atlas.e] <;> poly_close

lemma pos : (matrixAt (pol a p) c x).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact pol_sym a p c x i j
  intro v hv
  have he : dotProduct (star v) (Matrix.mulVec (matrixAt (pol a p) c x) v) =
      eval (pol a p) c x v v := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,eval]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change v i * (pol a p c x i j * v j) = _
    poly_close
  have hf : eval (pol a p) c x v v = eval RoundAtlas.extended c x v v + stretchTerm a p c x v := by
    have h : (∑ i, v i • Atlas.e i) = v := by funext j; simp [Finset.sum_apply,Atlas.e]
    simp only [eval,pol_at a p c hx,core,add_mul,Finset.sum_add_distrib]
    congr 1
    unfold stretchTerm
    conv_rhs => rw [← h]
    simp only [sq,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    poly_close
  rw [he,hf]
  exact add_pos_of_pos_of_nonneg (RoundAtlas.definite c x v hv) (stretch_nonneg _ _ _ _ _)

lemma inverse (i j : I4) :
    (∑ k, pol a p c x i k*inverseField (pol a p) c x k j) = if i=j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (pos a p c hx).isUnit)
  have he := congrArg (fun M : Matrix I4 I4 ℝ => M i j) h
  simpa only [Matrix.mul_apply,Matrix.one_apply] using he

lemma normal_inv {m : I4} (hm : 2 ≤ m.val) (j : I4) :
    inverseField (pol a p) c x m j = (if m=j then 1 else 0) / scale c x := by
  have h := inverse a p c hx m j
  have he (k : I4) : pol a p c x m k = if m=k then scale c x else 0 := by
    rw [pol_at a p c hx]
    simp [core,baseZ_zero c x hm,RoundAtlas.extended,hx,scale_eq,fiberScale_eq,
      show ¬m<2 by intro hy;exact hm.not_gt hy]
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  rw [eq_div_iff (scale_pos c x).ne',mul_comm]
  exact h

lemma zero_inv {i : I4} (hi : i.val<2) (j : I4) :
    inverseField (pol a 0) c x i j = if i=j then Core.D c x^4 else 0 := by
  have h := inverse a 0 c hx i j
  have he (k : I4) : pol a 0 c x i k = if i=k then 1/Core.D c x^4 else 0 := by
    rw [pol_at a 0 c hx]
    have hi' : i<2 := hi
    simp [core,latitude,RoundAtlas.extended,hx,hi']
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  have := Core.D_pos c x
  field_simp at h
  rw [h]
  split <;> poly_close
end

/- Exact normal contractions of the two Christoffel symbols. -/
section
def U (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  scale c x * (W a p c x (Atlas.e i)*radial c x (Atlas.e j) -
    radial c x (Atlas.e i)*W a p c x (Atlas.e j))

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include ha hx

lemma cont_null (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (i j : I4) :
    contract (pol a p) (inverseField (pol a p)) c x i j m n = 0 := by
  simp [contract,gamma_nn ha p c hx hm hn]

omit ha hx in
lemma cont_flip (i j k l : I4) :
    contract (pol a p) (inverseField (pol a p)) c x i j l k =
    contract (pol a p) (inverseField (pol a p)) c x i j k l := by
  simp only [contract,gamma_swap a p c x k l]

lemma cont_mix (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    contract (pol a p) (inverseField (pol a p)) c x i m j n =
      T a p c i j x * D m n + U a p c i j x * A m n := by
  have h₀ (k : I4) (hk : k.val < 2) :
      christoffel (pol a p) c x i m k = 0 := by
    rw [gamma_bn ha p c hx hi hm k,Dswap k m,Aswap k m,Dz hk,Az hk];poly_close
  have h (k : I4) (hk : 2 ≤ k.val) :
      (∑ l, christoffel (pol a p) c x i m k * inverseField (pol a p) c x k l *
        christoffel (pol a p) c x j n l) =
      christoffel (pol a p) c x i m k * (1/scale c x) * christoffel (pol a p) c x j n k := by
    simp [normal_inv a p c hx hk,ite_div,mul_ite,ite_mul]
  rw [contract,Fin.sum_univ_four,h 2 (by decide),h 3 (by decide)]
  simp only [h₀ 0 (by decide),h₀ 1 (by decide),zero_mul,Finset.sum_const_zero,zero_add,
    gamma_bn ha p c hx hi hm,gamma_bn ha p c hx hj hn]
  have hS := scale_pos c x
  have m' : m = 2 ∨ m = 3 := by fin_cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hm
  have n' : n = 2 ∨ n = 3 := by fin_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hn
  rcases m' with rfl|rfl <;> rcases n' with rfl|rfl <;>
    simp [D,A,innerF,areaF,Atlas.e,T,U,P,Q] <;> field_simp <;> poly_close

lemma cont_normal (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) (i j : I4) :
    contract (pol a p) (inverseField (pol a p)) c x m n i j = 0 := by
  simp [contract,gamma_nn ha p c hx hm hn]

omit ha hx in
lemma pdP (c : Chart) (x : X) (i j : I4) :
    partialD i (P c j) x = partialD j (P c i) x := by
  have h := pd_swap (scale_smooth c) x i j
  rw [pd_scale,pd_scale,pd_mul contDiff_const (smoothP _ _),pd_mul contDiff_const (smoothP _ _),
    pd_const,pd_const] at h
  linarith
end

/- The mixed tensor is the alternating product of the two area forms.
   In particular, every plane spanned by a tangent and a normal is flat. -/
section
def tensor (a p : ℝ) (c : Chart) (x : X) := curvature (pol a p) (inverseField (pol a p)) c x
def curl (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  partialD i (Q a p c j) x - partialD j (Q a p c i) x + 2*U a p c i j x

lemma curl_swap (a p : ℝ) (c : Chart) (i j : I4) (x : X) :
    curl a p c j i x = -curl a p c i j x := by unfold curl U;ring

variable {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0)
    {i j m n : I4}

include ha hx

lemma mixed (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    tensor a p c x i m j n = curl a p c i j x * A n m / 2 := by
  unfold tensor curvature
  rw [dd_swap a p c x j m,dd_bn ha p c hx hj hm,dd_bn ha p c hx hi hn,
    dd_nn p c hx hm hn,dd_bb ha p c hx hi hj,cont_flip p c i n j m,cont_mix ha p c hx hi hj hn hm,
    cont_null ha p c hx hm hn,(baseB a p c i j).zero (smoothBase ha p c i j) hm,pd_const,
    pdP c x i j,Dswap m n,Aswap m n]
  simp only [Dz hi,Az hi,Dz hj,Az hj]
  unfold curl
  poly_close

lemma mixed_pure (hi : i.val < 2) (hj : j.val < 2) (hm : 2 ≤ m.val) (hn : 2 ≤ n.val) :
    tensor a p c x i j m n = curl a p c i j x * A n m := by
  unfold tensor curvature
  rw [dd_bn ha p c hx hj hm,dd_bn ha p c hx hi hn,
    dd_bn ha p c hx hj hn,dd_bn ha p c hx hi hm,
    cont_mix ha p c hx hi hj hn hm,cont_mix ha p c hx hi hj hm hn,
    Dswap m n,Aswap m n]
  simp only [Dz hi,Az hi,Dz hj,Az hj]
  unfold curl
  poly_close

lemma pure_normal :
    tensor a p c x 2 3 2 3 = 37*K c x := by
  unfold tensor curvature
  have h₂ : 2 ≤ (2:I4).val := by decide
  have h₃ : 2 ≤ (3:I4).val := by decide
  rw [dd_nn p c hx h₃ h₂,dd_nn p c hx h₂ h₃,dd_nn p c hx h₃ h₃,dd_nn p c hx h₂ h₂,
    cont_normal ha p c hx h₂ h₃,cont_normal ha p c hx h₂ h₂,dzP c h₂,dzP c h₃]
  simp [D,innerF,Atlas.e,pd_const]
  poly_close

omit ha hx in
lemma sym_inv (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    inverseField (pol a p) c x i j = inverseField (pol a p) c x j i :=
  inverseField_symm_at (fun i j => pol_sym a p c x j i) i j

omit hx in
lemma interchange (x : X) (i j k l : I4) :
    tensor a p c x k l i j = tensor a p c x i j k l := by
  have ht (i j : I4) : ContDiff ℝ ∞ (fun y => pol a p c y i j) :=
    (((tr_smooth ha p c _).sub (tr_smooth ha p c _)).sub (tr_smooth ha p c _)).div_const _
  have he (i j k l : I4) :
      ddg (pol a p) c x j i l k = ddg (pol a p) c x i j k l := by
    rw [dd_swap]
    exact pd_swap (ht i j) x k l
  have hc (i j k l : I4) :
      contract (pol a p) (inverseField (pol a p)) c x j i l k =
      contract (pol a p) (inverseField (pol a p)) c x i j k l := by
    simp only [contract,gamma_swap a p c x i j,gamma_swap a p c x k l]
  unfold tensor curvature
  rw [he i l j k,he j k i l,he j l i k,he i k j l,hc j k i l,hc i k j l,
    contract_interchange _ (sym_inv a p c x) j k i l]
  poly_close
end

/- Round base curvature in affine coordinates. -/

def r (x : X) := 1+x 0^2+x 1^2
def f (x : X) := 1/r x^2
lemma rpos (x : X) : 0 < r x := by unfold r;positivity
lemma fpos (x : X) : 0 < f x := by have := rpos x;unfold f;positivity
lemma r_smooth : ContDiff ℝ ∞ r := by unfold r;fun_prop

lemma Dsq (c : Chart) (x : X) : Core.D c x^4 = r x^2 := by
  rw [show 4=2*2 from rfl,pow_mul,Core.D_sq,Complex.normSq_apply]
  simp only [Atlas.z,r]
  ring

lemma pd_r (i : I4) (x : X) :
    partialD i r x = 2*(x 0*Atlas.e i 0 + x 1*Atlas.e i 1) := by
  unfold r
  simp (disch := fun_prop) only [sq,pd_add,pd_mul,pd_const,pd_coord]
  ring

lemma pd_invpow (i : I4) (x : X) (n : ℕ) :
    partialD i (fun y => 1/r y^n) x =
      -(n:ℝ)*partialD i r x/r x^(n+1) := by
  have hi := along r_smooth x (Atlas.e i)
  have hs : ContDiff ℝ ∞ (fun y => 1/r y^n) :=
    contDiff_const.div (r_smooth.pow n) fun x => pow_ne_zero _ (rpos x).ne'
  have hu := rpos x
  have hd := (hasDerivAt_const (0:ℝ) 1).div (hi.pow n) (by simpa using pow_ne_zero n hu.ne')
  have he := (along hs x (Atlas.e i)).unique hd
  unfold partialD
  rw [he]
  simp only [zero_smul,add_zero,Pi.pow_apply]
  cases n
  · simp
  · simp only [Nat.succ_sub_one,pow_succ]
    field_simp
    poly_close

lemma pd_f {i : I4} (hi : i.val < 2) : partialD i f = fun x => -4*x i/r x^3 := by
  ext x
  unfold f;rw [pd_invpow,pd_r]
  fin_cases i <;> simp [Atlas.e] at * <;> poly_close

lemma pd2_f {i : I4} (hi : i.val < 2) (x : X) :
    partialD i (partialD i f) x = -4/r x^3+24*x i^2/r x^4 := by
  have hv : ContDiff ℝ ∞ (fun y => 1/r y^3) :=
    contDiff_const.div (r_smooth.pow 3) fun y => pow_ne_zero _ (rpos y).ne'
  have he : partialD i f = fun y => (-4*y i)*(1/r y^3) := by
    rw [pd_f hi];ext;poly_close
  rw [he,pd_mul (contDiff_const.mul (contDiff_apply ℝ ℝ i)) hv,
    pd_mul contDiff_const (contDiff_apply ℝ ℝ i),pd_coord,pd_const,pd_invpow,pd_r]
  fin_cases i <;> simp [Atlas.e] at * <;> poly_close

lemma base_diag (a : ℝ) (c : Chart) {i : I4} (hi : i.val<2) : base a 0 c i i = f := by
  ext x
  fin_cases i <;> simp [base_expr,f,Dsq,latitude,Atlas.e] at *

lemma base_zero (a : ℝ) (c : Chart) : base a 0 c 0 1 = fun _ => 0 := by
  ext x; simp [base_expr,Dsq,latitude,Atlas.e]

lemma base_zero' (a : ℝ) (c : Chart) : base a 0 c 1 0 = fun _ => 0 := by
  ext x; simp [base_expr,Dsq,latitude,Atlas.e]

/- On the zero-amplitude core the tangential curvature is 4 in unit area. -/
section
variable {a : ℝ} (ha : 0 < a) (c : Chart) {x : X} (hx : Atlas.w x=0)

include ha hx

lemma contraction0 {i j k l : I4} (hi : i.val < 2) (hj : j.val < 2)
    (_hk : k.val < 2) (_hl : l.val < 2) :
    contract (pol a 0) (inverseField (pol a 0)) c x i j k l =
    r x ^ 2 * (christoffel (pol a 0) c x i j 0 * christoffel (pol a 0) c x k l 0+
      christoffel (pol a 0) c x i j 1 * christoffel (pol a 0) c x k l 1) := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  have h₂ : 2≤(2:I4).val := by decide
  have h₃ : 2≤(3:I4).val := by decide
  simp [contract,Fin.sum_univ_four,zero_inv a c hx h₀,zero_inv a c hx h₁,
    gamma_bb ha 0 c hx hi hj h₂,gamma_bb ha 0 c hx hi hj h₃,Dsq]
  poly_close

lemma contract_diff :
    contract (pol a 0) (inverseField (pol a 0)) c x 0 1 1 0 -
    contract (pol a 0) (inverseField (pol a 0)) c x 0 0 1 1 =
      r x^2*((partialD 0 f x)^2+(partialD 1 f x)^2)/2 := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  rw [contraction0 ha c hx h₀ h₁ h₁ h₀,contraction0 ha c hx h₀ h₀ h₁ h₁]
  simp only [christoffel,dg_bb ha 0 c hx h₀ h₀,dg_bb ha 0 c hx h₀ h₁,dg_bb ha 0 c hx h₁ h₀,
    dg_bb ha 0 c hx h₁ h₁,base_diag a c h₀,base_diag a c h₁,base_zero,base_zero',pd_const]
  poly_close

lemma base_curvature : tensor a 0 c x 0 1 0 1 = 4*f x^2 := by
  have h₀ : (0:I4).val<2 := by decide
  have h₁ : (1:I4).val<2 := by decide
  unfold tensor curvature
  rw [add_sub_assoc,contract_diff ha c hx,dd_bb ha 0 c hx h₁ h₀,
    dd_bb ha 0 c hx h₀ h₁,dd_bb ha 0 c hx h₁ h₁,dd_bb ha 0 c hx h₀ h₀]
  simp only [base_diag a c h₀,base_diag a c h₁,base_zero,base_zero',pd_const,Dz h₀,Dz h₁]
  rw [pd2_f h₀,pd2_f h₁,pd_f h₀,pd_f h₁]
  have hp := rpos x
  unfold f
  field_simp
  unfold r
  poly_close
end

/- Exterior derivative of the spin connection, including orientation.
   This avoids choosing a gauge for the section. -/

lemma cancel (c : Chart) (x : X) (i j : I4) :
    partialD i (fun y => omega c y (Atlas.e j)) x -
    partialD j (fun y => omega c y (Atlas.e i)) x =
      2*σ₁ (qvel c x (Atlas.e i)) (qvel c x (Atlas.e j)) := by
  let q := fun k (x : X) => Core.sectionValue c x k
  have h (k : I4) : ContDiff ℝ ∞ (q k) := contDiff_pi.mp (Core.section_smooth c) k
  have hD (i k : I4) := CoreRow.pd_cont (h k) i
  have hv (x : X) (i k : I4) : qvel c x (Atlas.e i) k = partialD i (q k) x :=
    (hasDerivAt_pi.mp (along (Core.section_smooth c) x (Atlas.e i)) k).unique
      (along (h k) x (Atlas.e i))
  let F := fun b d (l : I4) (y : X) => q b y * partialD l (q d) y
  have hs (b d l : I4) : ContDiff ℝ ∞ (F b d l) := (h b).mul (hD l d)
  have he (l : I4) : (fun y => omega c y (Atlas.e l)) = fun y =>
      (-1)*F 1 0 l y+F 0 1 l y+F 3 2 l y+(-1)*F 2 3 l y := by
    ext y
    simp only [F,omega,σ₁,hv,q]
    poly_close
  have hd (l m : I4) (b d : I4) : partialD l (F b d m) x =
      partialD l (q b) x * partialD m (q d) x + q b x * partialD l (partialD m (q d)) x :=
    pd_mul (h b) (hD m d) _ _
  rw [he,he]
  simp (disch := fun_prop) only [pd_add,pd_mul,pd_const,hd,σ₁,hv]
  simp only [pd_swap (h _) x i j]
  poly_close

lemma area_q (q v w : X) (hq : σ₀ q q = 1) (hv : σ₀ q v=0) (hw : σ₀ q w=0) :
    σ₁ v w = σ₃ q v*σ₂ q w-σ₂ q v*σ₃ q w := by
  linear_combination (norm := (unfold σ₁ σ₀ σ₂ σ₃;poly_close))
    -σ₁ v w*hq + σ₁ q w*hv - σ₁ q v*hw

lemma omega_area (c : Chart) (x : X) :
    σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1)) ^ 2 = f x^2 := by
  let B := baseLinear 1 0 c x
  let u := B (Atlas.e 0)
  let v := B (Atlas.e 1)
  have he (w : X) : B w = Core.horizontal c x w := by simp [B,baseLinear,Lift.horizontal,warp]
  have hn (w : X) : (B w 0)^2+(B w 1)^2 = (w 0^2+w 1^2)*f x := by
    have h := baseLinear_norm 1 0 c x w
    simpa only [B,stretchTerm,latitude,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
      zero_add,add_zero,Dsq,f,div_eq_mul_inv,one_mul] using h
  have hu : u 0^2+u 1^2=f x := by simpa [u,Atlas.e] using hn (Atlas.e 0)
  have hv : v 0^2+v 1^2=f x := by simpa [v,Atlas.e] using hn (Atlas.e 1)
  have h : (u 0+v 0)^2 + (u 1+v 1)^2 = (1+1)*f x := by
    simpa [u,v,Atlas.e] using hn (Atlas.e 0+Atlas.e 1)
  have hd : u 0*v 0 + u 1*v 1 = 0 := by linarith
  have hm : σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1)) = u 0*v 1-u 1*v 0 := by
    rw [area_q _ _ _ (σ₀_unit (Core.sectionLabel c x)) (tangent c x _) (tangent c x _)]
    unfold u v
    rw [he,he]
    rfl
  rw [hm]
  calc
    _ = (u 0^2+u 1^2)*(v 0^2+v 1^2)-(u 0*v 0+u 1*v 1)^2 := by poly_close
    _ = _ := by rw [hu,hv,hd];poly_close

/- Determinants of the two blocks at zero amplitude. -/

def detB (a p : ℝ) (c : Chart) (x : X) :=
  area (baseLinear a p c x (Atlas.e 0)) (baseLinear a p c x (Atlas.e 1))

lemma det_sq (a : ℝ) (c : Chart) (x : X) : detB a 0 c x^2 = f x^2 := by
  rw [← omega_area c x]
  rw [area_q _ _ _ (σ₀_unit (Core.sectionLabel c x)) (tangent c x _) (tangent c x _)]
  simp [detB,area,baseLinear,Lift.horizontal,warp,Core.horizontal,Core.tangent,qvel,Core.sectionValue]

lemma curl0 (a : ℝ) (ha : 0 < a) (c : Chart) (x : X) :
    curl a 0 c 0 1 x ^2 = 4*(scale c x)^2*f x^2 := by
  have he (i : I4) : (fun y => W a 0 c y (Atlas.e i)) =
      fun y => orient c * omega c y (Atlas.e i) := by
    ext; simp [W,spinC,addSpin]
  have hs (i : I4) : ContDiff ℝ ∞ (fun y => omega c y (Atlas.e i)) := by
    have h := Core.section_smooth c
    have hd : ContDiff ℝ ∞ (fun y => qvel c y (Atlas.e i)) :=
      (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=Atlas.e i))
    unfold omega σ₁
    fun_prop
  have hd (i j : I4) : partialD i (Q a 0 c j) x =
      2*P c i x*W a 0 c x (Atlas.e j) +
      scale c x * (orient c * partialD i (fun y => omega c y (Atlas.e j)) x) := by
    unfold Q
    rw [pd_mul (scale_smooth c) (W_smooth ha 0 c _),pd_scale,he,
      pd_mul contDiff_const (hs _),pd_const]
    simp
  have h : curl a 0 c 0 1 x = scale c x * orient c *
      (2*σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1))) := by
    rw [curl,hd,hd,←cancel]
    unfold P U;poly_close
  rw [h,mul_pow,mul_pow,mul_pow,orient_sq,omega_area]
  poly_close

def kappa : ℝ := 1/100
def left (c : Chart) (x : X) := 37*K c x - kappa*scale c x^2
def right (a p : ℝ) (c : Chart) (x : X) := tensor a p c x 0 1 0 1 - kappa*detB a p c x^2
def disc (a p : ℝ) (c : Chart) (x : X) :=
  4*left c x*right a p c x-9*curl a p c 0 1 x^2

lemma left_eq (c : Chart) (x : X) : left c x = (37/16-kappa)*scale c x^2 := by
  unfold left scale K;ring

lemma left_pos (c : Chart) (x : X) : 0 < left c x := by
  rw [left_eq]
  exact mul_pos (by norm_num [kappa]) (sq_pos_of_pos (scale_pos c x))

lemma disc_pos {a : ℝ} (ha : 0 < a) (c : Chart) {x : X} (hx : Atlas.w x=0) :
    0 < disc a 0 c x := by
  rw [disc,left_eq,right,base_curvature ha c hx,det_sq,curl0 a ha]
  have h : 0 < (4*(37/16-kappa)*(4-kappa)-9*4)*scale c x^2*f x^2 :=
    mul_pos (mul_pos (by norm_num [kappa]) (sq_pos_of_pos (scale_pos c x))) (sq_pos_of_pos (fpos x))
  linarith
end Twisted.Metric10.CoreBack

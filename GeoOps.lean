import GeoLie

/-!
# The differential algebra of the open cylinder

Take the subring of functions on (0,π) × Label obtained from regular
fields, so equalities are insensitive to the choice of values at a pole.
All four derivations are induced by the actual coordinate and spin flows.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Geo
open Filter Topology Kernel9
open scoped ContDiff

def regularSubring : Subring (Set.Ioo (0:ℝ) Real.pi → Label → ℝ) where
  carrier := {u | ∃ f : FieldOnCylinder, RegularField f ∧ ∀ t, u t = f t.val}
  add_mem' := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨f+g,hf.add hg,fun t => congrArg₂ (·+·) (ef t) (eg t)⟩
  zero_mem' := ⟨0,RegularField.const 0,fun _ => rfl⟩
  neg_mem' := by
    rintro u ⟨f,hf,ef⟩
    exact ⟨-f,hf.neg,fun t => congrArg Neg.neg (ef t)⟩
  mul_mem' := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨f*g,hf.mul hg,fun t => congrArg₂ (·*·) (ef t) (eg t)⟩
  one_mem' := ⟨1,RegularField.const 1,fun _ => rfl⟩

abbrev R := ↥regularSubring

def liftR {f : FieldOnCylinder} (hf : RegularField f) : R :=
  ⟨fun t => f t.val, f, hf, fun _ => rfl⟩

def atR {t : ℝ} (ht : regular t) (q : Label) : R →+* ℝ where
  toFun u := u.val ⟨t,ht⟩ q
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem atR_lift {t : ℝ} (ht : regular t) (q : Label) {f : FieldOnCylinder}
    (hf : RegularField f) : atR ht q (liftR hf) = f t q := rfl

theorem extR {f g : R} (h : ∀ (t : ℝ) (ht : regular t) (q : Label), atR ht q f = atR ht q g) :
    f = g := Subtype.ext (funext fun t => funext fun q => h t.val t.property q)

theorem exists_liftR (u : R) : ∃ f : FieldOnCylinder, ∃ hf : RegularField f, u = liftR hf := by
  obtain ⟨f,hf,ef⟩ := u.property
  exact ⟨f,hf,Subtype.ext (funext ef)⟩

private def reprF (u : R) : FieldOnCylinder := (exists_liftR u).choose
private theorem reg (u : R) : RegularField (reprF u) := (exists_liftR u).choose_spec.choose
private theorem eq_lift (u : R) : u = liftR (reg u) :=
  (exists_liftR u).choose_spec.choose_spec

def D (u : R) := liftR (reg u).radial_deriv
def U (u : R) := liftR (reg u).alongK
def L (u : R) := liftR (reg u).alongI
def M (u : R) := liftR (reg u).alongJ

private theorem repr_lift {f : FieldOnCylinder} (hf : RegularField f)
    {t : ℝ} (ht : regular t) : reprF (liftR hf) t = f t :=
  funext fun q => congrArg (atR ht q) (eq_lift (liftR hf)).symm

@[simp] theorem D_lift {f : FieldOnCylinder} (hf : RegularField f) :
    D (liftR hf) = liftR hf.radial_deriv := by
  apply extR
  intro t ht q
  have he : (fun r => reprF (liftR hf) r q) =ᶠ[𝓝 t] (fun r => f r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [repr_lift hf hy]
  exact he.deriv_eq

@[simp] theorem U_lift {f : FieldOnCylinder} (hf : RegularField f) :
    U (liftR hf) = liftR hf.alongK := by
  apply extR
  intro t ht q
  exact congrArg (fun g => Gauge9.K g q) (repr_lift hf ht)

@[simp] theorem L_lift {f : FieldOnCylinder} (hf : RegularField f) :
    L (liftR hf) = liftR hf.alongI := by
  apply extR
  intro t ht q
  exact congrArg (fun g => Gauge9.I g q) (repr_lift hf ht)

@[simp] theorem M_lift {f : FieldOnCylinder} (hf : RegularField f) :
    M (liftR hf) = liftR hf.alongJ := by
  apply extR
  intro t ht q
  exact congrArg (fun g => Gauge9.J g q) (repr_lift hf ht)

private def Traced (op : R → R) : Prop :=
  ∀ (t : ℝ) (ht : regular t) (q : Label), ∃ (s : ℝ) (π : ℝ → R →+* ℝ), π s = atR ht q ∧
    ∀ f : R, HasDerivAt (fun r => π r f) (atR ht q (op f)) s

private theorem D_traced : Traced D := by
  classical
  intro t ht q
  let π := fun r => if hr : regular r then atR hr q else atR ht q
  refine ⟨t,π,by simp [π,ht],?_⟩
  intro u
  obtain ⟨f,hf,rfl⟩ := exists_liftR u
  rw [D_lift]
  have hh : (fun r => π r (liftR hf)) =ᶠ[𝓝 t] (fun r => f r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact congrArg (fun (p : R →+* ℝ) => p (liftR hf)) (dif_pos (show regular r from hr))
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  change HasDerivAt (fun r => f r q) (deriv (fun r => f r q) t) t
  apply DifferentiableAt.hasDerivAt
  obtain ⟨F,hF,ef⟩ := hf
  have hd := ((hF (t,q.val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (ef r q hr).symm

private theorem traced_spin {φ : SpinFlow} (op : R → R)
    (hz : ∀ q, φ 0 q = q)
    (hd : ∀ q, DifferentiableAt ℝ (fun r => (φ r q).val) 0)
    (h : ∀ {f : FieldOnCylinder} (hf : RegularField f) (t : ℝ) (ht : regular t) (q : Label),
      atR ht q (op (liftR hf)) = along φ (f t) q) :
    Traced op := by
  intro t ht q
  refine ⟨0,fun r => atR ht (φ r q),by simp only [hz],?_⟩
  intro u
  obtain ⟨f,hf,rfl⟩ := exists_liftR u
  rw [h hf t ht q]
  change HasDerivAt (fun r => f t (φ r q)) (deriv (fun r => f t (φ r q)) 0) 0
  apply DifferentiableAt.hasDerivAt
  obtain ⟨F,hF,ef⟩ := hf
  have he : (fun r => f t (φ r q)) = (fun r => F (t,(φ r q).val)) :=
    funext fun r => (ef t _ ht).symm
  rw [he]
  exact ((hF (t,(φ 0 q).val) ht).differentiableAt (by simp)).comp 0
    ((differentiableAt_const t).prodMk (hd q))

private theorem spinJ_zero (q : Label) : Gauge9.spinJ 0 q = q := by
  apply Subtype.ext
  simp [Gauge9.spinJ,Gauge9.rotateJ]

private theorem velocityI (q : Label) :
    HasDerivAt (fun t => (End8.spinI t q).val) (End8.generatorI q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (End8.generatorI q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

private theorem velocityJ (q : Label) :
    HasDerivAt (fun t => (Gauge9.spinJ t q).val) (Gauge9.generatorJ q.val) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (Gauge9.generatorJ q.val))
  simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using h

private theorem velocityK (q : Label) :
    HasDerivAt (fun t => (Hopf.spin t q).val) (Hopf.generator q.val) 0 := by
  simpa only [Hopf.spin_zero] using Hopf.spin_hasDerivAt q 0

private theorem U_traced : Traced U :=
  traced_spin U Hopf.spin_zero (fun q => (velocityK q).differentiableAt)
    (fun hf _ _ _ => by rw [U_lift]; rfl)

private theorem L_traced : Traced L :=
  traced_spin L End8.spinI_zero (fun q => (velocityI q).differentiableAt)
    (fun hf _ _ _ => by rw [L_lift]; rfl)

private theorem M_traced : Traced M :=
  traced_spin M spinJ_zero (fun q => (velocityJ q).differentiableAt)
    (fun hf _ _ _ => by rw [M_lift]; rfl)

namespace Traced
variable {op : R → R}
private theorem add (h : Traced op) (x y : R) : op (x+y) = op x + op y := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  have hh := (h x).fun_add (h y)
  simpa only [map_add] using (h (x+y)).unique
    (hh.congr_of_eventuallyEq (f₁ := fun z => π z (x+y))
      (Eventually.of_forall (fun z => map_add (π z) x y)))

private theorem sub (h : Traced op) (x y : R) : op (x-y) = op x - op y := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  have hh := (h x).fun_sub (h y)
  simpa only [map_sub] using (h (x-y)).unique
    (hh.congr_of_eventuallyEq (f₁ := fun z => π z (x-y))
      (Eventually.of_forall (fun z => map_sub (π z) x y)))

private theorem mul (h : Traced op) (x y : R) : op (x*y) = op x * y + x * op y := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  have hh := (h x).fun_mul (h y)
  simpa only [map_mul,map_add,hπ] using (h (x*y)).unique
    (hh.congr_of_eventuallyEq (f₁ := fun z => π z (x*y))
      (Eventually.of_forall (fun z => map_mul (π z) x y)))


private theorem neg (h : Traced op) (x : R) : op (-x) = -op x := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  simpa only [map_neg] using (h (-x)).unique
    ((h x).neg.congr_of_eventuallyEq (f₁ := fun z => π z (-x))
      (Eventually.of_forall (fun z => map_neg (π z) x)))

private theorem natCast (h : Traced op) (n : ℕ) : op (n : R) = 0 := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  simpa only [map_zero] using (h (n : R)).unique
    ((hasDerivAt_const r (n:ℝ)).congr_of_eventuallyEq (f₁ := fun z => π z (n:R))
      (Eventually.of_forall (fun z => map_natCast (π z) n)))

private theorem pow (h : Traced op) (x : R) (n : ℕ) :
    op (x^n) = n*x^(n-1)*op x := by
  apply extR
  intro t ht q
  obtain ⟨r,π,hπ,h⟩ := h t ht q
  have hh := (h x).pow n
  simpa only [map_pow,map_mul,map_natCast,hπ] using (h (x^n)).unique
    (hh.congr_of_eventuallyEq (f₁ := fun z => π z (x^n))
      (Eventually.of_forall (fun z => map_pow (π z) x n)))

end Traced

@[simp] theorem D_add (f g : R) : D (f+g) = D f + D g := D_traced.add f g
@[simp] theorem D_sub (f g : R) : D (f-g) = D f - D g := D_traced.sub f g
@[simp] theorem D_neg (f : R) : D (-f) = -D f := D_traced.neg f
@[simp] theorem D_mul (f g : R) : D (f*g) = D f * g + f * D g := D_traced.mul f g
@[simp] theorem D_pow (f : R) (n : ℕ) : D (f^n) = n*f^(n-1)*D f := D_traced.pow f n
@[simp] theorem D_natCast (n : ℕ) : D (n:R) = 0 := D_traced.natCast n
@[simp] theorem D_zero : D 0 = 0 := by simpa only [Nat.cast_zero] using D_traced.natCast 0
@[simp] theorem D_one : D 1 = 0 := by simpa only [Nat.cast_one] using D_traced.natCast 1
@[simp] theorem D_ofNat (n : ℕ) [n.AtLeastTwo] : D (ofNat(n):R) = 0 :=
  D_traced.natCast n

@[simp] theorem U_add (f g : R) : U (f+g) = U f + U g := U_traced.add f g
@[simp] theorem U_sub (f g : R) : U (f-g) = U f - U g := U_traced.sub f g
@[simp] theorem U_neg (f : R) : U (-f) = -U f := U_traced.neg f
@[simp] theorem U_mul (f g : R) : U (f*g) = U f * g + f * U g := U_traced.mul f g
@[simp] theorem U_pow (f : R) (n : ℕ) : U (f^n) = n*f^(n-1)*U f := U_traced.pow f n
@[simp] theorem U_natCast (n : ℕ) : U (n:R) = 0 := U_traced.natCast n
@[simp] theorem U_zero : U 0 = 0 := by simpa only [Nat.cast_zero] using U_traced.natCast 0
@[simp] theorem U_one : U 1 = 0 := by simpa only [Nat.cast_one] using U_traced.natCast 1
@[simp] theorem U_ofNat (n : ℕ) [n.AtLeastTwo] : U (ofNat(n):R) = 0 :=
  U_traced.natCast n

@[simp] theorem L_add (f g : R) : L (f+g) = L f + L g := L_traced.add f g
@[simp] theorem L_sub (f g : R) : L (f-g) = L f - L g := L_traced.sub f g
@[simp] theorem L_neg (f : R) : L (-f) = -L f := L_traced.neg f
@[simp] theorem L_mul (f g : R) : L (f*g) = L f * g + f * L g := L_traced.mul f g
@[simp] theorem L_pow (f : R) (n : ℕ) : L (f^n) = n*f^(n-1)*L f := L_traced.pow f n
@[simp] theorem L_natCast (n : ℕ) : L (n:R) = 0 := L_traced.natCast n
@[simp] theorem L_zero : L 0 = 0 := by simpa only [Nat.cast_zero] using L_traced.natCast 0
@[simp] theorem L_one : L 1 = 0 := by simpa only [Nat.cast_one] using L_traced.natCast 1
@[simp] theorem L_ofNat (n : ℕ) [n.AtLeastTwo] : L (ofNat(n):R) = 0 :=
  L_traced.natCast n

@[simp] theorem M_add (f g : R) : M (f+g) = M f + M g := M_traced.add f g
@[simp] theorem M_sub (f g : R) : M (f-g) = M f - M g := M_traced.sub f g
@[simp] theorem M_neg (f : R) : M (-f) = -M f := M_traced.neg f
@[simp] theorem M_mul (f g : R) : M (f*g) = M f * g + f * M g := M_traced.mul f g
@[simp] theorem M_pow (f : R) (n : ℕ) : M (f^n) = n*f^(n-1)*M f := M_traced.pow f n
@[simp] theorem M_natCast (n : ℕ) : M (n:R) = 0 := M_traced.natCast n
@[simp] theorem M_zero : M 0 = 0 := by simpa only [Nat.cast_zero] using M_traced.natCast 0
@[simp] theorem M_one : M 1 = 0 := by simpa only [Nat.cast_one] using M_traced.natCast 1
@[simp] theorem M_ofNat (n : ℕ) [n.AtLeastTwo] : M (ofNat(n):R) = 0 :=
  M_traced.natCast n

open PolarCalculation

section

variable {σ t : ℝ} {u : ℝ → ℝ → ℝ}

private theorem hasT (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (u σ) (fderiv ℝ (Function.uncurry u) (σ,t) (0,1)) t :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t σ).prodMk (hasDerivAt_id' t))

private theorem hasK (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (fun z => u z t) (fderiv ℝ (Function.uncurry u) (σ,t) (1,0)) σ :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) σ
    ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t))

private theorem hess (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) (v : ℝ × ℝ) :
    HasFDerivAt (fun z => fderiv ℝ (Function.uncurry u) z v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (σ,t) |>.flip v) (σ,t) := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  simpa using hd.clm_apply (hasFDerivAt_const v (σ,t))

private theorem second_jet (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (dTime u σ) (dTime (dTime u) σ t) t ∧
    HasDerivAt (dAngle u σ) (dTime (dAngle u) σ t) t ∧
    HasDerivAt (fun z => dTime u z t) (dTime (dAngle u) σ t) σ := by
  have ht := (hasDerivAt_const t σ).prodMk (hasDerivAt_id' t)
  have hk := (hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t)
  have et := ht.continuousAt.eventually (h.eventually (by norm_num))
  have ek := hk.continuousAt.eventually (h.eventually (by norm_num))
  have h₁ := ((hess h (0,1)).comp_hasDerivAt t ht).congr_of_eventuallyEq
    (f₁ := dTime u σ) (by filter_upwards [et] with y hy using (hasT hy).deriv)
  have h₂ := ((hess h (1,0)).comp_hasDerivAt t ht).congr_of_eventuallyEq
    (f₁ := dAngle u σ) (by filter_upwards [et] with y hy using (hasK hy).deriv)
  have h₃ := ((hess h (0,1)).comp_hasDerivAt σ hk).congr_of_eventuallyEq
    (f₁ := fun z => dTime u z t) (by filter_upwards [ek] with y hy using (hasT hy).deriv)
  refine ⟨h₁.differentiableAt.hasDerivAt, h₂.differentiableAt.hasDerivAt, ?_⟩
  unfold dTime
  rw [h₂.deriv]
  exact h₃.congr_deriv (h.isSymmSndFDerivAt (by norm_num) (1,0) (0,1))


end

private theorem radial_angular {φ : SpinFlow}
    (hφ : ∀ q, ContDiff ℝ ∞ (fun s => (φ s q).val))
    {f : FieldOnCylinder} (hf : RegularField f) {t : ℝ} (ht : regular t) (q : Label) :
    deriv (fun r => along φ (f r) q) t = along φ (T f t) q := by
  let u := fun s r => f r (φ s q)
  have hs : ContDiffAt ℝ 2 (Function.uncurry u) (0,t) := by
    obtain ⟨F,hF,ef⟩ := hf
    have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2,(φ p.1 q).val)) :=
      contDiff_snd.prodMk ((hφ q).comp contDiff_fst)
    apply (contDiffAt_infty.mp
      ((hF (t,(φ 0 q).val) ht).comp ((0:ℝ),t) hc.contDiffAt) 2).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact (ef y.2 (φ y.1 q) hy).symm
  exact (second_jet hs).2.2.deriv.symm

private theorem smoothK (q : Label) : ContDiff ℝ ∞ (fun s => (Hopf.spin s q).val) :=
  (contDiff_infty.mpr Hopf.rotate_smooth).comp
    (f:=fun s : ℝ => (s,q.val)) (contDiff_id.prodMk contDiff_const)

private theorem smoothI (q : Label) : ContDiff ℝ ∞ (fun s => (End8.spinI s q).val) :=
  End8.rotateI_smooth.comp (f:=fun s : ℝ => (s,q.val)) (contDiff_id.prodMk contDiff_const)

private theorem smoothJ (q : Label) : ContDiff ℝ ∞ (fun s => (Gauge9.spinJ s q).val) := by
  change ContDiff ℝ ∞ (fun s => Gauge9.rotateJ s q.val)
  unfold Gauge9.rotateJ
  fun_prop

theorem D_U (f : R) : D (U f) = U (D f) := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [U_lift,D_lift,D_lift,U_lift]
  exact extR fun _ ht q => radial_angular (φ:=Hopf.spin) smoothK hv ht q

theorem D_L (f : R) : D (L f) = L (D f) := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [L_lift,D_lift,D_lift,L_lift]
  exact extR fun _ ht q => radial_angular (φ:=End8.spinI) smoothI hv ht q

theorem D_M (f : R) : D (M f) = M (D f) := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [M_lift,D_lift,D_lift,M_lift]
  exact extR fun _ ht q => radial_angular (φ:=Gauge9.spinJ) smoothJ hv ht q


theorem smooth_slice {f : FieldOnCylinder} (hf : RegularField f) {t : ℝ} (ht : regular t) :
    SmoothLabel (f t) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine SmoothLabel.of_extension ⟨fun x => F (t,x),contDiff_iff_contDiffAt.mpr ?_,fun q => ef t q ht⟩
  intro x
  exact (hF (t,x) ht).comp x (contDiffAt_const.prodMk contDiffAt_id)

open First9 (P I_P J_P K_P)

private theorem JK_commutator {f : Label → ℝ} (hf : SmoothLabel f) (q : Label) :
    Gauge9.K (Gauge9.J f) q = Gauge9.J (Gauge9.K f) q - 2 * Gauge9.I f q := by
  let p := Hopf.spin (-(Real.pi/4)) q
  have hp : P p = q := by simp only [p,P,← Hopf.spin_add,add_neg_cancel,Hopf.spin_zero]
  have h : Gauge9.I (Gauge9.K (fun p => f (P p))) p -
      Gauge9.K (Gauge9.I (fun p => f (P p))) p + 2 * Gauge9.J (fun p => f (P p)) p = 0 :=
    Gauge9.IK_commutator (hf.spin (Real.pi/4)) p
  have hneg (F : Label → ℝ) : Gauge9.K (fun p => -F (P p)) = fun p => -Gauge9.K F (P p) := by
    have hm : Gauge9.K (fun p => -F (P p)) = -Gauge9.K (fun p => F (P p)) := by
      funext p
      exact deriv.neg
    rw [hm,K_P]; rfl
  rw [K_P,I_P,I_P,hneg,J_P] at h
  simp only [hp] at h
  linarith

theorem U_L (f : R) : U (L f) = L (U f) + 2 * M f := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [L_lift,U_lift,U_lift,L_lift,M_lift]
  apply extR
  intro t ht q
  rw [map_add,map_mul,map_ofNat]
  change Gauge9.K (Gauge9.I (v t)) q = Gauge9.I (Gauge9.K (v t)) q + 2 * Gauge9.J (v t) q
  linarith only [Gauge9.IK_commutator (smooth_slice hv ht) q]

theorem U_M (f : R) : U (M f) = M (U f) - 2 * L f := by
  obtain ⟨v,hv,rfl⟩ := exists_liftR f
  rw [M_lift,U_lift,U_lift,M_lift,L_lift]
  apply extR
  intro t ht q
  rw [map_sub,map_mul,map_ofNat]
  exact JK_commutator (smooth_slice hv ht) q

end Twisted.Geo
end

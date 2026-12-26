import StepRight

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace Twisted.Geo
open First9 Gauge9 Kernel9
open End8 (minus)

def va := Gauge9.a minus Fp
def vb := Gauge9.b minus Fp
def vc := Gauge9.c minus Fp y₁ y₂
def vd := Gauge9.d minus Fp y₁ y₂
def kk := kXX minus Fp
def tt := kTT minus Fp
def T (f : FieldOnCylinder) : FieldOnCylinder := fun t q => deriv (fun r => f r q) t
def X (f : FieldOnCylinder) : FieldOnCylinder := fun t => K (f t)
def V (f : FieldOnCylinder) : FieldOnCylinder := fun t q =>
  va t q * T f t q + vb t q * K (f t) q + vc t q * I (f t) q + vd t q * J (f t) q

def lieKK (δ : ℝ) (t : ℝ) (q : Label) :=
  V kk t q + 2 * (K (vc t) q - 2 * vd t q) * (ki δ t q + (ki δ t q - li t q)) +
    2 * (K (vd t) q + 2 * vc t q) * (kj δ t q + (kj δ t q - lj t q)) +
    2 * K (vb t) q * kk t q

def lieTT (t : ℝ) (q : Label) :=
  V tt t q + 2 * (T va t q * tt t q + T vc t q * ti t q + T vd t q * tj t q)

def lieTK (δ : ℝ) (t : ℝ) (q : Label) :=
  T vb t q * kk t q + T vc t q * (ki δ t q + (ki δ t q - li t q)) +
  T vd t q * (kj δ t q + (kj δ t q - lj t q)) + K (va t) q * tt t q +
  (K (vc t) q - 2 * vd t q) * ti t q + (K (vd t) q + 2 * vc t q) * tj t q

def gaugeQ (δ : ℝ) : FieldOnCylinder := fun t q =>
  matchedDensity δ q 0 t - (X (T (lieTK δ)) t q - T (T (lieKK δ)) t q / 2 - X (X lieTT) t q / 2) / 2

/-!
# The differential algebra of the open cylinder

Take the subring of functions on (0,π) × Label obtained from regular
fields, so equalities are insensitive to the choice of values at a pole.
All four derivations are induced by the actual coordinate and spin flows.
-/
open Filter Topology Kernel9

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

private theorem U_traced : Traced U :=
  traced_spin U Hopf.spin_zero (fun q => (Gauge9.vel_K q).differentiableAt)
    (fun hf _ _ _ => by rw [U_lift]; rfl)

private theorem L_traced : Traced L :=
  traced_spin L End8.spinI_zero (fun q => (Gauge9.vel_I q).differentiableAt)
    (fun hf _ _ _ => by rw [L_lift]; rfl)

private theorem M_traced : Traced M :=
  traced_spin M Gauge9.spinJ_zero' (fun q => (Gauge9.vel_J q).differentiableAt)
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
  exact (PolarCalculation.second_jet hs).2.2.deriv.symm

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

/-! Pointwise regularity and the removal of the two spin derivative terms in
the gauge expression. The radial derivatives remain inside the average. -/
namespace Twisted.Geo
open First9 Gauge9 Kernel9 PolarCalculation MeasureTheory Filter Topology

variable {f g : FieldOnCylinder} {δ t : ℝ} {q : Label}

theorem va_regular : RegularField va := a_regular fm_smooth fp_smooth
theorem vb_regular : RegularField vb := b_regular fm_smooth fp_smooth
theorem vc_regular : RegularField vc := c_regular (Y₂ := y₂) fm_smooth fp_smooth y₁_smooth
theorem vd_regular : RegularField vd := d_regular (Y₁ := y₁) fm_smooth fp_smooth y₂_smooth
theorem kk_regular : RegularField kk := (coeffs_regular 0).kk
theorem tt_regular : RegularField tt := (coeffs_regular 0).tt

theorem V_regular (hf : RegularField f) : RegularField (V f) :=
  (((va_regular.mul hf.radial_deriv).add (vb_regular.mul hf.alongK)).add
    (vc_regular.mul hf.alongI)).add (vd_regular.mul hf.alongJ)

theorem lieKK_regular (δ : ℝ) : RegularField (lieKK δ) := by
  have h2 := RegularField.const 2
  have hc := vc_regular.alongK.sub (h2.mul vd_regular)
  have hd := vd_regular.alongK.add (h2.mul vc_regular)
  have hi := (ki_regular δ).add ((ki_regular δ).sub li_regular)
  have hj := (kj_regular δ).add ((kj_regular δ).sub lj_regular)
  exact ((((V_regular kk_regular).add ((h2.mul hc).mul hi)).add ((h2.mul hd).mul hj)).add
    ((h2.mul vb_regular.alongK).mul kk_regular))

theorem lieTT_regular : RegularField lieTT :=
  (V_regular tt_regular).add ((RegularField.const 2).mul
    (((va_regular.radial_deriv.mul tt_regular).add (vc_regular.radial_deriv.mul ti_regular)).add
      (vd_regular.radial_deriv.mul tj_regular)))

theorem lieTK_regular (δ : ℝ) : RegularField (lieTK δ) := by
  have h2 := RegularField.const 2
  have hc := vc_regular.alongK.sub (h2.mul vd_regular)
  have hd := vd_regular.alongK.add (h2.mul vc_regular)
  have hi := (ki_regular δ).add ((ki_regular δ).sub li_regular)
  have hj := (kj_regular δ).add ((kj_regular δ).sub lj_regular)
  exact (((((vb_regular.radial_deriv.mul kk_regular).add (vc_regular.radial_deriv.mul hi)).add
    (vd_regular.radial_deriv.mul hj)).add (va_regular.alongK.mul tt_regular)).add
      (hc.mul ti_regular)).add (hd.mul tj_regular)

theorem along_orbit (F : Label → ℝ) (q : Label) (s : ℝ) :
    K F (Hopf.spin s q) = deriv (fun u => F (Hopf.spin u q)) s := by
  unfold K along
  simp only [← Hopf.spin_add]
  rw [deriv_comp_add_const (fun y => F (Hopf.spin y q)) s (0:ℝ),zero_add]

theorem spin_smooth (hf : RegularField f) (ht : regular t) (q : Label) :
    ContDiff ℝ ∞ (fun s => f t (Hopf.spin s q)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (SmoothSpin.field hf q (s,t) ht).comp s
    (f := fun r : ℝ => (r,t)) (contDiffAt_id.prodMk contDiffAt_const)

theorem spin_integrable (hf : RegularField f) (ht : regular t) (q : Label) :
    IntervalIntegrable (fun s => f t (Hopf.spin s q)) volume 0 (2*Real.pi) :=
  (spin_smooth hf ht q).continuous.intervalIntegrable _ _

theorem spin_integral_X (hf : RegularField f) (ht : regular t) (q : Label) :
    (∫ s in (0:ℝ)..2*Real.pi, X f t (Hopf.spin s q)) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => f t (Hopf.spin s q)) (f' := fun s => X f t (Hopf.spin s q))
    (fun s _ => by simp only [X,along_orbit]; exact
      ((spin_smooth hf ht q).differentiable (by simp) s).hasDerivAt)
    (spin_integrable hf.alongK ht q)
  have hp : Hopf.spin (2*Real.pi) q = Hopf.spin 0 q := by
    simpa only [zero_add] using Hopf.spin_period q 0
  exact h.trans (by simp only [hp,sub_self])

theorem regular_div (hf : RegularField f) (hg : RegularField g)
    (hne : ∀ t q, regular t → g t q ≠ 0) (hne_all : ∀ t, regular t → ∀ q p, g t q = g t p) :
    RegularField (fun t q => f t q / g t q) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  let p : Label := ⟨![1,0,0,0],by norm_num [Fin.sum_univ_succ]⟩
  refine ⟨fun z => F z / G (z.1,p.val), fun z hz => (hF z hz).div
    ((hG (z.1,p.val) hz).comp z (f:=fun z : ℝ × Atlas.X => (z.1,p.val))
      (contDiffAt_fst.prodMk contDiffAt_const)) ?_,?_⟩
  · simp only [eg _ _ hz]
    exact hne _ _ hz
  · intro t q ht
    simp only [ef _ _ ht,eg _ _ ht,hne_all _ ht p q]

theorem regular_sq (hf : RegularField f) : RegularField (fun t q => (f t q)^2) := by
  simp only [sq]
  exact hf.mul hf

theorem regular_cost {R c A : ℝ → ℝ} (hR : SmoothTime R) (hc : SmoothTime c)
    (hA : SmoothTime A) (hd : ∀ {t}, regular t → 0 < R t * A t - c t ^ 2)
    (hf : RegularField f) (hg : RegularField g) :
    RegularField (fun t q => cost (R t) (c t) (A t) (f t q) (g t q)) := by
  have hr := RegularField.radial hR
  have ha := RegularField.radial hA
  have h := RegularField.radial hc
  have h₁ := ha.mul (regular_sq hf)
  have h₂ := (((RegularField.const 2).mul h).mul hf).mul hg
  have h₃ := hr.mul (regular_sq hg)
  exact regular_div ((h₁.sub h₂).add h₃) ((hr.mul ha).sub (regular_sq h))
    (fun _ _ ht => (hd ht).ne') (fun _ _ _ _ => rfl)

def fu (δ : ℝ) : FieldOnCylinder := ki δ - li
def fv (δ : ℝ) : FieldOnCylinder := kj δ - lj

def fB (a : ℝ → ℝ) (f : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T f t q / (2*a t)
def fC₁ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  (X f t q - 2*g t q) / f₁ t
def fC₂ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  (X g t q + 2*f t q) / f₂ t
def fG₁ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T (fC₁ f g) t q - (X (fB f₁ f) t q - lam₃ t * fB f₂ g t q)
def fG₂ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  T (fC₂ f g) t q - (X (fB f₂ g) t q + lam₃ t * fB f₁ f t q)

def fQ (f g : FieldOnCylinder) (t : ℝ) (q : Label) :=
  fB f₁ f t q ^ 2 + fB f₂ g t q ^ 2 -
  cost (rad₁ t) (off₁ t) (ang₁ t) (T (fB f₁ f) t q) (fG₂ f g t q) -
  cost (rad₂ t) (off₂ t) (ang₂ t) (T (fB f₂ g) t q) (-fG₁ f g t q)

theorem fQ_regular (hf : RegularField f) (hg : RegularField g) : RegularField (fQ f g) := by
  have h1 := RegularField.radial f₁_smooth
  have h2 := RegularField.radial f₂_smooth
  have h := RegularField.const 2
  have hb : RegularField (fB f₁ f) := regular_div hf.radial_deriv (h.mul h1)
    (fun _ _ ht => mul_ne_zero two_ne_zero (f₁_pos ht).ne') (fun _ _ _ _ => rfl)
  have hc : RegularField (fB f₂ g) := regular_div hg.radial_deriv (h.mul h2)
    (fun _ _ ht => mul_ne_zero two_ne_zero (f₂_pos ht).ne') (fun _ _ _ _ => rfl)
  have hd : RegularField (fC₁ f g) := regular_div (hf.alongK.sub (h.mul hg)) h1
    (fun _ _ ht => (f₁_pos ht).ne') (fun _ _ _ _ => rfl)
  have he : RegularField (fC₂ f g) := regular_div (hg.alongK.add (h.mul hf)) h2
    (fun _ _ ht => (f₂_pos ht).ne') (fun _ _ _ _ => rfl)
  have hl := RegularField.radial lam₃_smooth
  have hG₁ : RegularField (fG₁ f g) := hd.radial_deriv.sub (hb.alongK.sub (hl.mul hc))
  have hG₂ : RegularField (fG₂ f g) := he.radial_deriv.sub (hc.alongK.add (hl.mul hb))
  exact ((((regular_sq hb).add (regular_sq hc)).sub
    (regular_cost rad₁_smooth off₁_smooth ang₁_smooth det₁_pos hb.radial_deriv hG₂)).sub
    (regular_cost rad₂_smooth off₂_smooth ang₂_smooth det₂_pos hc.radial_deriv hG₁.neg))

theorem fQ_shift (f g : FieldOnCylinder) (q : Label) (s t : ℝ) :
    fQ f g t (Hopf.spin s q) = spinQ
      (fun z r => f r (Hopf.spin z q)) (fun z r => g r (Hopf.spin z q)) s t := by
  simp only [fQ, fB, fG₁, fG₂, fC₁, fC₂, X, T, along_orbit,
    spinQ, spinB, spinG₁, spinG₂]
  rfl

theorem fQ_matched (δ : ℝ) (q : Label) (s t : ℝ) :
    fQ (fu δ) (fv δ) t (Hopf.spin s q) = matchedDensity δ q s t :=
  fQ_shift _ _ _ _ _

theorem matched_eq (δ : ℝ) :
    (fun t q => matchedDensity δ q 0 t) = fQ (fu δ) (fv δ) := by
  funext t q
  rw [← fQ_matched,Hopf.spin_zero]

theorem matched_shift (δ : ℝ) (q : Label) (s t : ℝ) :
    matchedDensity δ (Hopf.spin s q) 0 t = matchedDensity δ q s t := by
  rw [← fQ_matched,Hopf.spin_zero,fQ_matched]

theorem matched_regular (δ : ℝ) : RegularField (fun t q => matchedDensity δ q 0 t) := by
  rw [matched_eq]
  exact fQ_regular ((ki_regular δ).sub li_regular) ((kj_regular δ).sub lj_regular)

theorem matched_integrable (δ : ℝ) (q : Label) (ht : regular t) :
    IntervalIntegrable (fun s => matchedDensity δ q s t) volume 0 (2*Real.pi) := by
  simpa only [matched_shift] using spin_integrable (matched_regular δ) ht q

theorem average {Q : FieldOnCylinder}
    (h : ∀ t q, regular t →
      Q t q = matchedDensity δ q 0 t -
        (X (T (lieTK δ)) t q - T (T (lieKK δ)) t q / 2 - X (X lieTT) t q / 2) / 2)
    (q : Label) (t : ℝ) (ht : regular t) :
    (∫ s in (0:ℝ)..2*Real.pi, Q t (Hopf.spin s q)) / (2*Real.pi) =
      (∫ s in (0:ℝ)..2*Real.pi, matchedDensity δ q s t) / (2*Real.pi) +
      ((∫ s in (0:ℝ)..2*Real.pi, T (T (lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) / 4 := by
  have h₁ : RegularField (T (lieTK δ)) := (lieTK_regular δ).radial_deriv
  have h₂ : RegularField (T (T (lieKK δ))) := (lieKK_regular δ).radial_deriv.radial_deriv
  have h₃ : RegularField (X lieTT) := lieTT_regular.alongK
  have hi := spin_integrable (f:=X (T (lieTK δ))) h₁.alongK ht q
  have hj := (spin_integrable h₂ ht q).div_const (2:ℝ)
  have hk := (spin_integrable (f:=X (X lieTT)) h₃.alongK ht q).div_const (2:ℝ)
  have hm := matched_integrable δ q ht
  have he : ∀ s, Q t (Hopf.spin s q) = matchedDensity δ q s t -
      (X (T (lieTK δ)) t (Hopf.spin s q) - T (T (lieKK δ)) t (Hopf.spin s q) / 2 -
      X (X lieTT) t (Hopf.spin s q) / 2) / 2 := by
    intro s
    rw [h _ _ ht,matched_shift]
  simp only [he]
  rw [intervalIntegral.integral_sub hm (((hi.sub hj).sub hk).div_const 2),
    intervalIntegral.integral_div,intervalIntegral.integral_sub (hi.sub hj) hk,
    intervalIntegral.integral_sub hi hj,intervalIntegral.integral_div,intervalIntegral.integral_div,
    spin_integral_X h₁ ht q,spin_integral_X h₃ ht q]
  poly_close

end Twisted.Geo

/-!
# The graph coefficient on the regular round cylinder

Coordinates in the orthonormal frame are ordered T, e₁, e₂, K.
The mixed background curvature uses all three unadjusted off-diagonal
entries. The third enters through the normal component of the wedge.
-/

namespace Twisted.Geo
open PolarCalculation

def graphJet (t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  H + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) +
    rad₁ t * η₁^2 + 2 * curv₁ t * η₁ * ξ₂ + ang₁ t * ξ₂^2 +
    rad₂ t * η₂^2 - 2 * curv₂ t * η₂ * ξ₁ + ang₂ t * ξ₁^2 +
    2 * curv₃ t * (ξ₁ * η₂ - ξ₂ * η₁)

def graphMin (t H e₁ e₂ g₁ g₂ : ℝ) : ℝ :=
  H - cost (rad₁ t) (off₁ t) (ang₁ t) e₁ g₂ -
    cost (rad₂ t) (off₂ t) (ang₂ t) e₂ (-g₁)

def graphBlocks (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) : TiltJet where
  constantTerm := H
  first := ⟨rad₁ t, off₁ t, ang₁ t, e₁, g₂, rad₁_pos ht, det₁_pos ht⟩
  second := ⟨rad₂ t, off₂ t, ang₂ t, e₂, -g₁,
    (rad₂_eq ht).symm ▸ rad₁_pos (reflected_regular ht), det₂_pos ht⟩

theorem graphBlocks_eval (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) :
    (graphBlocks t ht H e₁ e₂ g₁ g₂).eval ξ₁ ξ₂ η₁ η₂ =
      graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ := by
  simp only [graphJet,graphBlocks,TiltJet.eval,Radial.tilt,Radial.Block.value,off₁,off₂]
  poly_close

theorem graphBlocks_min (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) :
    (graphBlocks t ht H e₁ e₂ g₁ g₂).minimum = graphMin t H e₁ e₂ g₁ g₂ := by
  simp only [graphBlocks,TiltJet.minimum,Radial.minimized,graphMin]
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,←add_sub_assoc,←add_sub_assoc,add_zero]
  rfl

theorem graph_minimum (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ : ℝ) :
    (∀ ξ₁ ξ₂ η₁ η₂, graphMin t H e₁ e₂ g₁ g₂ ≤ graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂) ∧
    (∃ ξ₁ ξ₂ η₁ η₂, graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ = graphMin t H e₁ e₂ g₁ g₂) := by
  let j := graphBlocks t ht H e₁ e₂ g₁ g₂
  constructor
  · intro a b c d
    rw [← graphBlocks_eval t ht,← graphBlocks_min t ht]
    exact j.lower a b c d
  · obtain ⟨a,b,c,d,h⟩ := (Radial.tilt_minimum 0 0 j.first j.second).2
    refine ⟨a,b,c,d,?_⟩
    rw [← graphBlocks_eval t ht,← graphBlocks_min t ht]
    exact congrArg (j.constantTerm + ·) h

/-! Curvature data of a variation in the nonunit frame T,K,I,J. -/
structure Slice where
  h : R
  k : R
  x : R
  y : R
  i : R
  j : R

/-- Twice the first variations of the three lower Christoffel symbols in each
    of the two normal directions. The mixed tangent entry vanishes. -/
def aa (z : Slice) := 2 * D z.x - L z.h
def ab (z : Slice) := 2 * D z.y - M z.h
def ba (z : Slice) := D z.i + U z.x - 2*z.y
def bb (z : Slice) := D z.j + U z.y + 2*z.x
def ca (z : Slice) := 2 * U z.i - 4*z.j - L z.k
def cb (z : Slice) := 2 * U z.j + 4*z.i - M z.k

def intrinsic (z : Slice) :=
  (U z.h)^2 + (D z.k)^2 + D z.h * D z.k + U z.h * U z.k

def physical (δ : ℝ) : Slice :=
  ⟨liftR tt_regular, liftR kk_regular, liftR First9.ti_regular,
    liftR First9.tj_regular, liftR (First9.ki_regular δ), liftR (First9.kj_regular δ)⟩

def bare (w v : R) : Slice := ⟨0,0,0,0,w,v⟩

def areaTerm {t : ℝ} (ht : regular t) (q : Label) (z : Slice) : ℝ :=
  let F := atR ht q
  (F (intrinsic z) + (F (ba z)^2 - F (aa z) * F (ca z)) / f₁ t ^ 2 +
    (F (bb z)^2 - F (ab z) * F (cb z)) / f₂ t ^ 2) / 4

def rowA {t : ℝ} (ht : regular t) (q : Label) (v w y : R) : ℝ :=
  let F := atR ht q
  (F (D w) - rate₁ t * F w - F (U v)) / (2*f₁ t) + lam₃ t * F y / (2*f₂ t)

def rowB {t : ℝ} (ht : regular t) (q : Label) (v w y : R) : ℝ :=
  let F := atR ht q
  (F (D w) - rate₂ t * F w - F (U v)) / (2*f₂ t) - lam₃ t * F y / (2*f₁ t)

def E1 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowA ht q (aa z) (ba z) (ab z)
def E2 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowB ht q (ab z) (bb z) (aa z)
def G1 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowA ht q (ba z) (ca z) (bb z)
def G2 {t : ℝ} (ht : regular t) (q : Label) (z : Slice) := rowB ht q (bb z) (cb z) (ba z)

def reduced {t : ℝ} (ht : regular t) (q : Label) (z : Slice) :=
  graphMin t (areaTerm ht q z) (E1 ht q z) (E2 ht q z) (G1 ht q z) (G2 ht q z)

end Twisted.Geo

/-!
# The Koszul calculation along the flat T,K plane

All derivatives are the derivations of the actual cylinder fields. In the
ordered frame T,K,I,J the last two entries have lengths f₁ and f₂ at s=0.
The unused normal block of the variation is arbitrary.
-/
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

abbrev Idx := Fin 4
abbrev Form := Idx → Idx → R
abbrev Vec := Idx → R

def scalar (s : ℝ) := liftR (Kernel9.RegularField.const s)
def a := liftR (Kernel9.RegularField.radial Gauge9.f₁sq_smooth)
def b := liftR (Kernel9.RegularField.radial Gauge9.f₂sq_smooth)

variable {t : ℝ} (ht : regular t) (q : Label)

@[simp] theorem scalar_at (s : ℝ) : atR ht q (scalar s) = s := rfl

@[simp] theorem D_scalar (s : ℝ) : D (scalar s) = 0 := by
  rw [scalar,D_lift]
  exact extR fun t _ _ => deriv_const t s

@[simp] theorem U_scalar (s : ℝ) : U (scalar s) = 0 := by
  rw [scalar,U_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) s

@[simp] theorem L_scalar (s : ℝ) : L (scalar s) = 0 := by
  rw [scalar,L_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) s

@[simp] theorem M_scalar (s : ℝ) : M (scalar s) = 0 := by
  rw [scalar,M_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) s

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl

@[simp] theorem a_at : atR ht q a = f₁ t ^ 2 := (f₁_sq ht).symm
@[simp] theorem b_at : atR ht q b = f₂ t ^ 2 := (f₁_sq (reflected_regular ht)).symm

@[simp] theorem Da_at : atR ht q (D a) = 2 * f₁ t * deriv f₁ t := by
  rw [a,D_lift]
  change deriv Gauge9.f₁sq t = _
  have he : Gauge9.f₁sq =ᶠ[𝓝 t] fun r => f₁ r ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (f₁_sq hr).symm
  erw [he.deriv_eq, ((f₁_derivative ht).differentiableAt.hasDerivAt.pow 2).deriv]
  norm_num

@[simp] theorem Db_at : atR ht q (D b) = 2 * f₂ t * deriv f₂ t := by
  rw [b,D_lift]
  change deriv Gauge9.f₂sq t = _
  have he : Gauge9.f₂sq =ᶠ[𝓝 t] fun r => f₂ r ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using
      (f₁_sq (reflected_regular hr)).symm
  erw [he.deriv_eq, ((f₂_derivative ht).differentiableAt.hasDerivAt.pow 2).deriv]
  norm_num

@[simp] theorem U_a : U a = 0 := by
  rw [a, U_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₁sq t)

@[simp] theorem L_a : L a = 0 := by
  rw [a, L_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₁sq t)

@[simp] theorem M_a : M a = 0 := by
  rw [a, M_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₁sq t)

@[simp] theorem U_b : U b = 0 := by
  rw [b, U_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₂sq t)

@[simp] theorem L_b : L b = 0 := by
  rw [b, L_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₂sq t)

@[simp] theorem M_b : M b = 0 := by
  rw [b, M_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (Gauge9.f₂sq t)

def back : Form := ![![1,0,0,0],![0,1,0,0],![0,0,a,0],![0,0,0,b]]

def variation (z : Slice) (n : Fin 3 → R) : Form :=
  ![![z.h,0,z.x,z.y],![0,z.k,z.i,z.j],![z.x,z.i,n 0,n 1],![z.y,z.j,n 1,n 2]]

def family (v : Form) (s : ℝ) : Form := fun i j => back i j + scalar s * v i j

def dir : Idx → R → R := ![D,U,L,M]

/-- Pair a covector with the bracket in the ordered frame T,K,I,J. -/
def bracket (u : Vec) : Form :=
  ![![0,0,0,0],![0,0,2*u 3,-2*u 2],![0,-2*u 3,0,2*u 1],![0,2*u 2,-2*u 1,0]]

/-- Twice the connection of the first kind. -/
def gamma (g : Form) (i j : Idx) : Vec := fun k =>
  dir i (g j k) + dir j (g i k) - dir k (g i j) -
  bracket (g i) j k + bracket (g j) k i + bracket (g k) i j

theorem gamma_family (v : Form) (s : ℝ) (i j k : Idx) :
    gamma (family v s) i j k = gamma back i j k + scalar s * gamma v i j k := by
  have hd (i : Idx) (f h : R) : dir i (f + scalar s * h) =
      dir i f + scalar s * dir i h := by
    fin_cases i <;> simp [dir]
  have hb (i j k : Idx) : bracket (family v s i) j k =
      bracket (back i) j k + scalar s * bracket (v i) j k := by
    unfold family
    fin_cases j <;> fin_cases k <;> simp [bracket,mul_add,mul_left_comm (2:R) (scalar s)]
  unfold gamma
  rw [hb,hb,hb]
  simp only [family,hd,mul_add,mul_sub]
  abel

@[simp] theorem family_zero (v : Form) : family v 0 = back := by
  funext i j
  simp [family]

def atMat (g : Form) : Matrix Idx Idx ℝ := Matrix.of fun i j => atR ht q (g i j)

def inverse0 (t : ℝ) : Matrix Idx Idx ℝ :=
  Matrix.diagonal ![1,1,(f₁ t ^ 2)⁻¹,(f₂ t ^ 2)⁻¹]

theorem inverse0_spec : atMat ht q back * inverse0 t = 1 := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  ext i j
  rw [inverse0, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [atMat,back,h1,h2]

def pair (g : Form) (u v : Vec) : ℝ :=
  ∑ i, ∑ j, (atMat ht q g)⁻¹ i j * atR ht q (u i) * atR ht q (v j)

theorem pair_back (u v : Vec) : pair ht q back u v =
    atR ht q (u 0) * atR ht q (v 0) + atR ht q (u 1) * atR ht q (v 1) +
    atR ht q (u 2) * atR ht q (v 2) / f₁ t ^ 2 +
    atR ht q (u 3) * atR ht q (v 3) / f₂ t ^ 2 := by
  rw [pair,Matrix.inv_eq_right_inv (inverse0_spec ht q)]
  simp [inverse0, Fin.sum_univ_four, Matrix.diagonal_apply]
  poly_close

theorem pair_scalar (g : Form) (s : ℝ) (u v : Vec) :
    pair ht q g (fun i => scalar s * u i) v = s * pair ht q g u v := by
  simp only [pair,map_mul,scalar_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_scalar' (g : Form) (s : ℝ) (u v : Vec) :
    pair ht q g u (fun i => scalar s * v i) = s * pair ht q g u v := by
  simp only [pair,map_mul,scalar_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inv_cont (v : Form) (i j : Idx) :
    ContinuousAt (fun s => (atMat ht q (family v s))⁻¹ i j) 0 := by
  let g (s : ℝ) := atMat ht q (family v s)
  have hm : ∀ i j, ContDiffAt ℝ 0 (fun s => g s i j) 0 := by
    intro i j
    simp only [g, atMat, Matrix.of_apply, family, map_add, map_mul, scalar_at]
    fun_prop
  have hd : (g 0).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := inverse0 t)
    simpa only [g,family_zero] using inverse0_spec ht q
  exact (Atlas.inverse_contDiffAt (M:=g) (n:=0) hm hd i j).continuousAt

theorem pair_cont (v : Form) (u w : ℝ → Vec)
    (hu : ∀ i, ContinuousAt (fun s => atR ht q (u s i)) 0)
    (hw : ∀ i, ContinuousAt (fun s => atR ht q (w s i)) 0) :
    ContinuousAt (fun s => pair ht q (family v s) (u s) (w s)) 0 := by
  unfold pair
  have h := inv_cont ht q v
  simp only [Fin.sum_univ_four]
  repeat' first | apply ContinuousAt.add | exact ((h _ _).mul (hu _)).mul (hw _)

theorem gamma_cont (v : Form) (i j k : Idx) :
    ContinuousAt (fun s => atR ht q (gamma (family v s) i j k)) 0 := by
  simp only [gamma_family,map_add,map_mul,scalar_at]
  fun_prop

end Twisted.Geo.Koszul

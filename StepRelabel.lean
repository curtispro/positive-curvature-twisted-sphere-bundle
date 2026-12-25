import StepKernel

/-!
# The regular cylinder with interpolated right translation

A product label q at time t is represented in the original Hopf atlas by
q exp(θ(t) k). The radial vector in that atlas is therefore T + θ' K. To
write a tensor in the original atlas one must apply the inverse translation
to its argument and transform the coframe by the differential of that inverse.
-/
noncomputable section
set_option autoImplicit false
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

theorem shift_spin (t s : ℝ) (q : Label) : shift t (spin s q) = spin s (shift t q) := by
  rw [shift,shift,← spin_add,add_comm,spin_add]

theorem shift_injective (t : ℝ) : Function.Injective (shift t) :=
  Function.LeftInverse.injective (unshift_shift t)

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

theorem cylinder_injective : cylinder.RegularInjective := by
  intro s t p q hs ht h
  obtain ⟨he,hq⟩ := Hopf.cylinder_injective (p := shift s p) (q := shift t q) hs ht h
  subst t
  exact ⟨rfl,shift_injective s hq⟩

def coordinates : OrbitCoordinates cylinder := OrbitCoordinates.of_injective cylinder_injective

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

theorem shear_eval (g : Tensor) (c : Chart) (p u v : X) (s : ℝ)
    (hs : ∀ i j, g c p i j = g c p j i) :
    eval g c p (u + s • v) (u + s • v) =
      eval g c p u u + 2*s * eval g c p u v + s^2 * eval g c p v v ∧
    eval g c p (u + s • v) v = eval g c p u v + s * eval g c p v v := by
  have hu : frameMix u v 1 s = u + s • v := by funext i; simp [frameMix]
  have hv : frameMix u v 0 1 = v := by funext i; simp [frameMix]
  have ha := eval_frameMix g c p u v 1 s 1 s
  have hb := eval_frameMix g c p u v 1 s 0 1
  rw [hu,eval_symm_at hs u v] at ha
  rw [hu,hv] at hb
  constructor
  · rw [ha]; ring
  · rw [hb]; ring

theorem pull_entries (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    cylinder.pull (pullback a).tensor cylinder.T cylinder.T t q = a.tt t q ∧
    cylinder.pull (pullback a).tensor cylinder.T cylinder.X t q = a.tk t q ∧
    cylinder.pull (pullback a).tensor cylinder.X cylinder.X t q = a.kk t q := by
  obtain ⟨htt,htk,hkk⟩ := (pullback a).pull_entries t (shift t q) ht
  have h := shear_eval (pullback a).tensor (Hopf.cylinder.chart t (shift t q))
    (Hopf.cylinder.point t (shift t q)) (Hopf.cylinder.T t (shift t q))
    (Hopf.cylinder.X t (shift t q)) (deriv θ t) ((pullback a).symmetry _ _)
  unfold Cylinder.pull at htt htk hkk
  rw [htt,htk,hkk] at h
  simp only [pullback,Pi.mul_apply,Pi.sub_apply,rate,reindex,unshift_shift] at h hkk
  exact ⟨h.1.trans (by ring),h.2.trans (by ring),hkk⟩

theorem lin_pullback (a : Coeffs) (t : ℝ) (q : Label) (ht : regular t) :
    cylinder.lin (pullback a).tensor t q = Hopf.cylinder.lin a.tensor t q := by
  have htt : cylinder.pull (pullback a).tensor cylinder.T cylinder.T t =
      Hopf.cylinder.pull a.tensor Hopf.cylinder.T Hopf.cylinder.T t :=
    funext (fun p => (pull_entries a t p ht).1.trans (a.pull_entries t p ht).1.symm)
  have htx : (fun r => along cylinder.φ (cylinder.pull (pullback a).tensor cylinder.T cylinder.X r) q)
      =ᶠ[𝓝 t] (fun r => along Hopf.cylinder.φ
        (Hopf.cylinder.pull a.tensor Hopf.cylinder.T Hopf.cylinder.X r) q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have he : cylinder.pull (pullback a).tensor cylinder.T cylinder.X r =
        Hopf.cylinder.pull a.tensor Hopf.cylinder.T Hopf.cylinder.X r :=
      funext (fun p => (pull_entries a r p hr).2.1.trans (a.pull_entries r p hr).2.1.symm)
    rw [he]
    rfl
  have hxx : (fun r => cylinder.pull (pullback a).tensor cylinder.X cylinder.X r q)
      =ᶠ[𝓝 t] (fun r => Hopf.cylinder.pull a.tensor Hopf.cylinder.X Hopf.cylinder.X r q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (pull_entries a r q hr).2.2.trans (a.pull_entries r q hr).2.2.symm
  unfold Cylinder.lin
  rw [htx.deriv_eq,hxx.deriv.deriv_eq,htt]
  rfl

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

theorem smooth_reindex {f : FieldOnCylinder} (hf : SmoothField f) : SmoothField (reindex f) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨fun p => F (p.1,rotate (-θ p.1) p.2),fun n => (hF n).comp
    (contDiff_infty.mp unshift_smooth n), fun t p => h t (unshift t p)⟩

private theorem smooth_add {f g : FieldOnCylinder} (hf : SmoothField f) (hg : SmoothField g) :
    SmoothField (f+g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F+G,fun n => (hF n).add (hG n),fun t q => congrArg₂ (· + ·) (ef t q) (eg t q)⟩

private theorem smooth_sub {f g : FieldOnCylinder} (hf : SmoothField f) (hg : SmoothField g) :
    SmoothField (f-g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F-G,fun n => (hF n).sub (hG n),fun t q => congrArg₂ (· - ·) (ef t q) (eg t q)⟩

private theorem smooth_mul {f g : FieldOnCylinder} (hf : SmoothField f) (hg : SmoothField g) :
    SmoothField (f*g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F*G,fun n => (hF n).mul (hG n),fun t q => congrArg₂ (· * ·) (ef t q) (eg t q)⟩

theorem smooth_rate : SmoothField rate :=
  ⟨fun p => deriv θ p.1, contDiff_infty.mp
    ((contDiff_infty_iff_deriv.mp θ_smooth).2.comp contDiff_fst),fun _ _ => rfl⟩

theorem smooth_C : SmoothField C :=
  ⟨fun p => Real.cos (2*θ p.1),contDiff_infty.mp
    ((contDiff_const.mul (θ_smooth.comp contDiff_fst)).cos),fun _ _ => rfl⟩

theorem smooth_S : SmoothField S :=
  ⟨fun p => Real.sin (2*θ p.1),contDiff_infty.mp
    ((contDiff_const.mul (θ_smooth.comp contDiff_fst)).sin),fun _ _ => rfl⟩

theorem pullback_smooth {a : Coeffs} (h : a.Smooth) : (pullback a).Smooth := by
  have htk := smooth_reindex h.tk
  have hkk := smooth_reindex h.kk
  have hki := smooth_reindex h.ki
  have hkj := smooth_reindex h.kj
  have hii := smooth_reindex h.ii
  have hij := smooth_reindex h.ij
  have hjj := smooth_reindex h.jj
  have hk := smooth_sub htk (smooth_mul smooth_rate hkk)
  have hi := smooth_sub (smooth_reindex h.ti) (smooth_mul smooth_rate hki)
  have hj := smooth_sub (smooth_reindex h.tj) (smooth_mul smooth_rate hkj)
  have hci := smooth_add (smooth_mul smooth_C hii) (smooth_mul smooth_S hij)
  have hcj := smooth_add (smooth_mul smooth_C hij) (smooth_mul smooth_S hjj)
  have hsi := smooth_sub (smooth_mul smooth_C hij) (smooth_mul smooth_S hii)
  have hsj := smooth_sub (smooth_mul smooth_C hjj) (smooth_mul smooth_S hij)
  exact ⟨smooth_sub (smooth_sub (smooth_reindex h.tt) (smooth_mul smooth_rate htk))
    (smooth_mul smooth_rate hk), hk,
    smooth_add (smooth_mul smooth_C hi) (smooth_mul smooth_S hj),
    smooth_sub (smooth_mul smooth_C hj) (smooth_mul smooth_S hi), hkk,
    smooth_add (smooth_mul smooth_C hki) (smooth_mul smooth_S hkj),
    smooth_sub (smooth_mul smooth_C hkj) (smooth_mul smooth_S hki),
    smooth_add (smooth_mul smooth_C hci) (smooth_mul smooth_S hcj),
    smooth_sub (smooth_mul smooth_C hcj) (smooth_mul smooth_S hci),
    smooth_sub (smooth_mul smooth_C hsj) (smooth_mul smooth_S hsi)⟩

/-- All ten entries in the order T,K,I,J, including cross terms once. -/
def entriesAt (a : Coeffs) (t : ℝ) (q : Label) : Fin 10 → ℝ :=
  ![a.tt t q,a.tk t q,a.ti t q,a.tj t q,a.kk t q,a.ki t q,a.kj t q,a.ii t q,a.ij t q,a.jj t q]

theorem pullback_left (a : Coeffs) {t : ℝ} (ht : t < 1) (p : Label) :
    entriesAt (pullback a) t p = entriesAt a t p := by
  simp [entriesAt,pullback,rate,reindex,C,S,dθ_left ht,unshift,θ_left ht.le,spin_zero]

theorem pullback_right (a : Coeffs) {t : ℝ} (ht : 2 < t) (p : Label) :
    let q := spin (-(Real.pi/4)) p
    entriesAt (pullback a) t p =
      ![a.tt t q,a.tk t q,a.tj t q,-a.ti t q,a.kk t q,a.kj t q,-a.ki t q,
        a.jj t q,-a.ij t q,a.ii t q] := by
  simp [entriesAt,pullback,rate,reindex,C,S,dθ_right ht,unshift,θ_right ht.le,
    show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring]

theorem left_cylinder {t : ℝ} (ht : t < 1) (q : Label) :
    cylinder.chart t q = Hopf.cylinder.chart t q ∧ cylinder.point t q = Hopf.cylinder.point t q ∧
    cylinder.T t q = Hopf.cylinder.T t q ∧ cylinder.X t q = Hopf.cylinder.X t q := by
  simp [cylinder,shift,θ_left ht.le,dθ_left ht,spin_zero]

theorem right_cylinder {t : ℝ} (ht : 2 < t) (q : Label) :
    let p := spin (Real.pi/4) q
    cylinder.chart t q = Hopf.cylinder.chart t p ∧ cylinder.point t q = Hopf.cylinder.point t p ∧
    cylinder.T t q = Hopf.cylinder.T t p ∧ cylinder.X t q = Hopf.cylinder.X t p := by
  simp [cylinder,shift,θ_right ht.le,dθ_right ht]

open Hopf (source ρ slope angular radial)

/-- The coordinate derivative for the moving cylinder is taken in one
fixed chart near the point, even if selected chart indices would switch. -/
private theorem θ_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Label → E} {v : E} {q : Label} {t : ℝ}
    (h : HasDerivAt (fun x => f (spin x (shift t q))) v 0) :
    HasDerivAt (fun s => f (shift s q)) (deriv θ t • v) t := by
  have hh := (θ_smooth.differentiable (by simp) t).hasDerivAt.sub_const (θ t)
  have hc := h.scomp_of_eq t hh (sub_self _).symm
  simpa only [Function.comp_def,shift,←spin_add,sub_add_cancel] using hc

private theorem source_diff (c : Bool) (q : Label) (t : ℝ) :
    DifferentiableAt ℝ (fun s => source c (shift s q)) t := by
  cases c
  · exact (θ_comp (f := Hopf.a) (Hopf.a_hasDerivAt (shift t q))).differentiableAt
  · exact (θ_comp (f := Hopf.b) (Hopf.b_hasDerivAt (shift t q))).differentiableAt

private theorem patch_decompose (c : Bool) (s t : ℝ) (q : Label) :
    Hopf.patch c s q = pack 0 (((ρ s : ℂ) - ρ t) * source c q) + Hopf.patch c t q := by
  funext i
  cases c <;> fin_cases i <;> simp [pack,Hopf.patch,source] <;> ring

theorem T_patch {c : Bool} {q : Label} {t : ℝ} (ht : regular t) (hc : source c (shift t q) ≠ 0) :
    HasDerivAt (fun s => Hopf.patch c s (shift s q))
      (radial c t (shift t q) + deriv θ t • angular c t (shift t q)) t := by
  have ha := θ_comp (f := Hopf.patch c t) (Hopf.angular_deriv t hc)
  have hd := (((Hopf.ρ_hasDerivAt ht).ofReal_comp.sub_const (ρ t : ℂ)).fun_mul
    (source_diff c q t).hasDerivAt)
  simp only [sub_self,zero_mul,add_zero] at hd
  have hr := Hopf.pack_hasDerivAt (hasDerivAt_const t (0:ℂ)) hd
  exact (hr.fun_add ha).congr_of_eventuallyEq (Eventually.of_forall
    (fun s => patch_decompose c s t (shift s q)))

theorem T_deriv {t : ℝ} (ht : regular t) (q : Label) :
    HasDerivAt (fun s => Hopf.patch (cylinder.chart t q).1 s (shift s q)) (cylinder.T t q) t :=
  T_patch ht (Hopf.source_ne (shift t q))

theorem X_deriv (t : ℝ) (q : Label) :
    HasDerivAt (fun s => Hopf.patch (cylinder.chart t q).1 t (shift t (spin s q))) (cylinder.X t q) 0 := by
  simp_rw [shift_spin]
  exact Hopf.X_deriv t (shift t q)

def angularEquiv (t : ℝ) : Label ≃ Label :=
  ⟨shift t, unshift t, unshift_shift t, shift_unshift t⟩

theorem angularCharts : Hopf.AngularCharts cylinder angularEquiv :=
  ⟨fun _ _ _ => SamePoint.refl _ _⟩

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

theorem parameter_eq {c : Chart} (hc : c.2 = false) (t : ℝ) (q : Label) :
    Hopf.parameter c (t,q.val) = Hopf.patch c.1 t q := by
  rcases c with ⟨u,b⟩
  change b = false at hc
  subst b
  cases u <;> rfl

theorem chosenVelocities : Hopf.AngularCharts.ChosenVelocities cylinder angularEquiv := by
  intro t q ht
  have hc : (cylinder.chart t q).2 = false := Hopf.chart_fiber (shift t q)
  simp_rw [parameter_eq hc]
  exact ⟨T_deriv ht q,X_deriv t q⟩

theorem regularCharts : coordinates.RegularCharts :=
  angularCharts.regular_of_chosen smoothForward smoothInverse chosenVelocities

theorem radialCharts : Hopf.RadialCharts coordinates := angularCharts.radialCharts

theorem coreCharts : coordinates.CoreCharts := angularCharts.coreCharts

theorem read_known (c : Chart) {p : X} (hw : w p ≠ 0) :
    coordinates.read c p = some (OrbitCoordinates.inChart cylinder c
      (Hopf.time c p, unshift (Hopf.time c p) (Hopf.label c p hw))) :=
  angularCharts.read_known c hw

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
  ring

theorem σ₁_unshift (t : ℝ) (p : Label) (v : X) :
    σ₁ (unshift t p).val (rotate (-θ t) v) =
      C t p * σ₁ p.val v - S t p * σ₂ p.val v := by
  simp only [σ₁,σ₂,C,S,unshift,spin,rotate,Real.cos_neg,Real.sin_neg,Real.sin_two_mul,
    Real.cos_two_mul', Pi.add_apply,Pi.smul_apply,smul_eq_mul,Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  ring

theorem σ₂_unshift (t : ℝ) (p : Label) (v : X) :
    σ₂ (unshift t p).val (rotate (-θ t) v) =
      S t p * σ₁ p.val v + C t p * σ₂ p.val v := by
  simp only [σ₁,σ₂,C,S,unshift,spin,rotate,Real.cos_neg,Real.sin_neg,Real.sin_two_mul,
    Real.cos_two_mul', Pi.add_apply,Pi.smul_apply,smul_eq_mul,Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  ring

theorem σ₃_unshift (t : ℝ) (p : Label) (v : X) :
    σ₃ (unshift t p).val (rotate (-θ t) v) = σ₃ p.val v := by
  simp only [σ₃,unshift,spin,rotate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Hopf.gen0,Hopf.gen1,Hopf.gen2,Hopf.gen3]
  linear_combination (norm := (simp only [σ₃]; ring)) σ₃ p.val v * Real.sin_sq_add_cos_sq (-θ t)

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
  refine ⟨?_,by ring,by ring⟩
  linear_combination (norm := (simp only [σ₀]; ring)) -s * Hopf.σ₀_unit q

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
  ring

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

end Twisted.Relabel
end

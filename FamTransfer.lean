import FamCylinder
import GeoCovariant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

/-! The end-window estimate for the moving flow. First keep the actual
Section 5 source fixed. The only two convergence conditions left for
a variable source are radial boundedness and convergence at interior times. -/
namespace Twisted.Glide
open Filter Topology Hopf AngularCharts
def order (n : ℕ) := 2 * (n + 3) - 1
def amplitude (n : ℕ) := size (order n)

theorem order_eq (n : ℕ) : order n = 2*n+5 := by unfold order; omega
theorem large (n : ℕ) : (5:ℝ) ≤ order n := by
  exact_mod_cast (show 5 ≤ order n by rw [order_eq]; omega)

theorem decays : Tendsto amplitude atTop (𝓝 0) := by
  have hh : Tendsto order atTop atTop := tendsto_atTop_mono
    (f:=id) (fun n => by change n ≤ order n; rw [order_eq]; omega) tendsto_id
  have hd : Tendsto (fun n => (order n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  have he := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hd
  simpa only [Real.sqrt_zero] using he.sqrt

theorem high_modes (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Return7.Return (flow a (amplitude n)) (τ a (amplitude n)) (δ a (amplitude n)) (order n) ∧
    ∀ q : Label, Return7.multiplier (order n) (δ a (amplitude n) q) = 1 ↔
      a ≤ roundClairaut q ^ 2 :=
  ⟨returns ha (large n),resonance ha (by rw [order_eq];omega)⟩

theorem moving {a C : ℝ} (ha : 0 < a) {D : ℕ → Data}
    (hb : ∀ n, (D n).b.φ = flow a (amplitude n))
    (hm : ∀ n, (D n).b.clairaut = roundClairaut)
    (hr : ∀ᶠ n in atTop, OpenRadial (D n).Q C)
    (hs : ∀ t, regular t → ∀ q : Label, Tendsto (fun z : ℕ × Label => (D z.1).Q t z.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (Geo.base.Q t q))) :
    RoundLimit atTop D Geo.base C := by
  refine ⟨hr,hs,?_,?_⟩
  · intro t _ q
    simp_rw [hb]
    exact limit ha decays t q
  · intro q
    simp_rw [hm]
    have hc : Continuous roundClairaut := (smooth_m 0).continuous.comp continuous_subtype_val
    exact (hc.tendsto q).comp tendsto_snd

open First9

def frozen (a : ℝ) (ha : 0 < a) (n : ℕ) : Data :=
  { Geo.base with b := cylinder ha (amplitude n) Relabel.smoothForward Relabel.smoothInverse }

end Twisted.Glide

/-! Angular covering of the two annuli in the spin labels. The time-zero
meridian is fixed by x₀ > 0, x₂ < 0, x₁ = x₃ = 0. -/
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology Real

def clamp (u : ℝ) := max (-1) (min 1 u)
def r (u : ℝ) := √((1+u)/2)
def s (u : ℝ) := √((1-u)/2)
def meridian (u : ℝ) : Label :=
  ⟨![r (clamp u),0,-s (clamp u),0],by
    have hl : -1 ≤ clamp u := le_max_left _ _
    have hu : clamp u ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    simp [Fin.sum_univ_succ]
    unfold r s
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1+clamp u)/2),
      Real.sq_sqrt (by linarith : 0 ≤ (1-clamp u)/2)]
    poly_close⟩

theorem continuous_meridian : Continuous meridian := by
  unfold meridian
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [r,s,clamp] <;> fun_prop

theorem clamp_eq {u : ℝ} (hu : |u| < 1) : clamp u = u := by
  rw [clamp,min_eq_right (abs_lt.mp hu).2.le,max_eq_right (abs_lt.mp hu).1.le]

theorem meridian_level {u : ℝ} (hu : |u| < 1) : roundClairaut (meridian u) = u := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  change m (meridian u).val = _
  simp [m,meridian,clamp_eq hu]
  unfold r s
  rw [Real.sq_sqrt (by linarith : 0 ≤ (1+u)/2),
    Real.sq_sqrt (by linarith : 0 ≤ (1-u)/2)]
  poly_close

def point (a p : ℝ) (z : Coord) : Label :=
  L (z.2.1/2) (flow a p z.2.2 (meridian z.1))

theorem point_continuous {a : ℝ} (ha : 0 < a) (p : ℝ) : Continuous (point a p) := by
  have hf : Continuous (fun z : Coord => flow a p z.2.2 (meridian z.1)) :=
    (fixed_continuous ha p).comp (f := fun z : Coord => (z.2.2,meridian z.1)) (continuous_snd.snd.prodMk
      (continuous_meridian.comp continuous_fst))
  exact ((left_smooth 0).continuous.comp (f := fun z : Coord => (z.2.1/2,(flow a p z.2.2 (meridian z.1)).val)) ((continuous_snd.fst.div_const 2).prodMk
    (continuous_subtype_val.comp hf))).subtype_mk _

theorem point_level {z : Coord} (hz : |z.1| < 1) (a p : ℝ) :
    roundClairaut (point a p z) = z.1 := by
  change m (point a p z).val = _
  rw [point,L,m_left]
  exact (conserved a p _ _).trans (meridian_level hz)

theorem flow_left {a : ℝ} (ha : 0 < a) (p t θ : ℝ) (q : Label) :
    flow a p t (L θ q) = L θ (flow a p t q) := by
  let u := (clock a).read t (p,q.val)
  have ht : (clock a).time u (p,(L θ q).val) = t := by
    have h := time_add a p u 0 θ q
    rw [add_zero,Hopf.spin_zero] at h
    simpa [u,Clock.time_read] using h.symm
  have hb : bend a u (p,(L θ q).val) = bend a u (p,q.val) := by
    have h := bend_add ha p u 0 θ q
    rw [add_zero,Hopf.spin_zero] at h
    simpa [bend,elapsed] using h.symm
  conv_lhs => rw [← ht,at_time]
  change glide a p u (L θ q) = L θ (glide a p u q)
  rw [glide,hb,← L_spin,← L_add,add_comm,L_add]
  rfl

theorem point_spin {a : ℝ} (ha : 0 < a) (p : ℝ) (z : Coord) (t : ℝ) :
    point a p (z+(0,0,t)) = flow a p t (point a p z) := by
  simp [point,flow_left ha,← flow_add ha,add_comm t]

theorem phase_chart {w : ℂ} (hw : w ≠ 0) :
    ∃ f : ℂ → ℝ, ContinuousAt f w ∧ ∀ z : ℂ,
      ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact ⟨Complex.arg,Complex.continuousAt_arg hs,fun z =>
      ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩⟩
  have hn : -w ∈ Complex.slitPlane := by
    change ¬(0 < w.re ∨ w.im ≠ 0) at hs
    push Not at hs
    have hl : w.re ≠ 0 := fun h => hw (Complex.ext h hs.2)
    exact Or.inl (by rw [Complex.neg_re]; linarith [lt_of_le_of_ne hs.1 hl])
  refine ⟨fun z => (-z).arg + π,
    ((Complex.continuousAt_arg hn).comp (f := fun z => -z) continuousAt_id.neg).add
      continuousAt_const,?_⟩
  intro z
  simp only [cos_add_pi,sin_add_pi,mul_neg]
  simpa using And.intro (congrArg Neg.neg (Complex.norm_mul_cos_arg (-z)))
    (congrArg Neg.neg (Complex.norm_mul_sin_arg (-z)))

def A (q : Label) : ℂ := ⟨q.val 0,q.val 3⟩
def B (q : Label) : ℂ := ⟨-q.val 2,q.val 1⟩

theorem normA (q : Label) : ‖A q‖ = r (roundClairaut q) := by
  rw [Complex.norm_def]
  apply congrArg Real.sqrt
  have h := q.property
  simp [Fin.sum_univ_succ] at h
  change q.val 0 * q.val 0 + q.val 3 * q.val 3 = (1 + m q.val)/2
  unfold m
  linarith

theorem normB (q : Label) : ‖B q‖ = s (roundClairaut q) := by
  rw [Complex.norm_def]
  apply congrArg Real.sqrt
  have h := q.property
  simp [Fin.sum_univ_succ] at h
  change (-q.val 2) * (-q.val 2) + q.val 1 * q.val 1 = (1 - m q.val)/2
  unfold m
  linarith

theorem polar {u : ℝ} (hu : |u| < 1) (v t : ℝ) :
    (L v (Hopf.spin t (meridian u))).val =
      ![r u*cos (v+t),s u*sin (v-t),-s u*cos (v-t),r u*sin (v+t)] := by
  have hp (x y : ℝ) : left v (Hopf.rotate t ![x,0,-y,0]) =
      ![x*cos (v+t),y*sin (v-t),-y*cos (v-t),x*sin (v+t)] := by
    funext i
    fin_cases i <;> simp [left,leftGen,Hopf.rotate,Hopf.generator,Real.cos_add,Real.cos_sub,
      Real.sin_add,Real.sin_sub] <;> poly_close
  change left v (Hopf.rotate t ![r (clamp u),0,-s (clamp u),0]) = _
  rw [clamp_eq hu,hp]

def unwrap (a p : ℝ) (f g : ℂ → ℝ) (q : Label) : Coord :=
  let μ := roundClairaut q
  let t := (f (A q) - g (B q))/2
  let params := (p,(meridian μ).val)
  (μ, f (A q) + g (B q) - 2 * bend a t params, (clock a).time t params)

theorem unwrap_point (a p : ℝ) {f g : ℂ → ℝ}
    (hf : ∀ z : ℂ, ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im)
    (hg : ∀ z : ℂ, ‖z‖ * cos (g z) = z.re ∧ ‖z‖ * sin (g z) = z.im)
    (q : Label) (hq : |roundClairaut q| < 1) :
    point a p (unwrap a p f g q) = q := by
  let t := (f (A q) - g (B q))/2
  let u := roundClairaut q
  let sumarg := f (A q) + g (B q)
  change L ((sumarg - 2*bend a t (p,(meridian u).val))/2)
    (flow a p ((clock a).time t (p,(meridian u).val)) (meridian u)) = q
  rw [at_time,glide,← L_add,show ∀ v : ℝ, (sumarg-2*v)/2 + v = sumarg/2 by intro v; poly_close]
  apply Subtype.ext
  rw [polar hq,show sumarg/2+t = f (A q) by unfold t sumarg; poly_close,
    show sumarg/2-t = g (B q) by unfold t sumarg; poly_close,← normA,← normB]
  funext i
  fin_cases i <;> simp [hf (A q),hg (B q),neg_mul] <;> simp [A,B]

theorem continuous_level : Continuous roundClairaut :=
  (smooth_m 0).continuous.comp continuous_subtype_val

theorem continuous_unwrap {a : ℝ} (ha : 0 < a) (p : ℝ) {f g : ℂ → ℝ} {q : Label}
    (hf : ContinuousAt f (A q)) (hg : ContinuousAt g (B q)) :
    ContinuousAt (unwrap a p f g) q := by
  have ev (i : Fin 4) : Continuous (fun q : Label => q.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hc : Continuous A := by
    change Continuous (fun q : Label => (⟨q.val 0,q.val 3⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (ev 0)).add
      ((Complex.continuous_ofReal.comp (ev 3)).mul continuous_const)
  have hd : Continuous B := by
    change Continuous (fun q : Label => (⟨-q.val 2,q.val 1⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (ev 2).neg).add
      ((Complex.continuous_ofReal.comp (ev 1)).mul continuous_const)
  have hx := hf.comp hc.continuousAt
  have hy := hg.comp hd.continuousAt
  have hm := continuous_subtype_val.comp (continuous_meridian.comp continuous_level)
  have hu : ContinuousAt (fun q => ((f (A q)-g (B q))/2,p,(meridian (roundClairaut q)).val)) q :=
    ((hx.sub hy).div_const 2).prodMk (continuousAt_const.prodMk hm.continuousAt)
  let Z := fun q => ((f (A q)-g (B q))/2,p,(meridian (roundClairaut q)).val)
  have hz : ContinuousAt Z q := hu
  unfold unwrap
  exact continuous_level.continuousAt.prodMk
    (((hx.add hy).sub (continuousAt_const.mul
      ((elapsed_smooth (drift_smooth ha) 0).continuous.continuousAt.comp (f := Z) (x := q) hz))).prodMk
      ((elapsed_smooth (clock a).smooth 0).continuous.continuousAt.comp (f := Z) (x := q) hz))

theorem localLift {a : ℝ} (ha : 0 < a) (p : ℝ)
    (W : Set ℝ) (hW : IsOpen W) (hu : ∀ x ∈ W, |x| < 1)
    (q : Label) (h : roundClairaut q ∈ W) :
    ∃ U : Label → Coord, ContinuousAt U q ∧
      ∀ᶠ q' in 𝓝 q, (U q').1 ∈ W ∧ point a p (U q') = q' := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (hu _ h)
  have hA : A q ≠ 0 := norm_pos_iff.mp (by
    rw [normA,r]; exact Real.sqrt_pos.mpr (by linarith))
  have hB : B q ≠ 0 := norm_pos_iff.mp (by
    rw [normB,s]; exact Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f,hf,hf'⟩ := phase_chart hA
  obtain ⟨g,hg,hg'⟩ := phase_chart hB
  refine ⟨unwrap a p f g,continuous_unwrap ha p hf hg,?_⟩
  filter_upwards [continuous_level.continuousAt.eventually (hW.mem_nhds h)] with y hy
  exact ⟨hy,unwrap_point a p hf' hg' y (hu _ hy)⟩

/-! Identify all deck translations and check the longitude frequency
for both orientations, including the antipodal return. -/
theorem z_left (u : ℝ) (x : Atlas.X) : z (left u x) = z x := by
  calc
    _ = (sin u^2+cos u^2)*z x := by simp [z,left,leftGen,-sin_sq_add_cos_sq,-cos_sq_add_sin_sq]; poly_close
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

theorem left_free {q : Label} {u : ℝ} (h : L u q = q) : cos u = 1 := by
  have hs := q.property
  simp [Fin.sum_univ_succ] at hs
  have he (i : Fin 4) := congrArg (fun p : Label => p.val i) h
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  simp only [L,left,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₀ h₁ h₂ h₃
  simp [leftGen] at h₀ h₁ h₂ h₃
  linear_combination q.val 0 * h₀ + q.val 1 * h₁ + q.val 2 * h₂ + q.val 3 * h₃ -
    (cos u - 1) * hs

theorem left_fix {u : ℝ} (h : cos u = 1) (q : Label) : L u q = q := by
  have hs : sin u = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl h)
  apply Subtype.ext
  simp [L,left,h,hs]

theorem return_times {a p t w : ℝ} (ha : 0 < a) {q : Label} (hq : |roundClairaut q| < 1)
    (hp : a ≤ roundClairaut q ^ 2) (he : L w (flow a p t q) = q) :
    ∃ j : ℤ, t = j * τ a p q := by
  let u := (clock a).read t (p,q.val)
  have hc : cos (2*u) = 1 := by
    have hy := congrArg (fun y₀ : Label => y y₀.val) he
    have hz := congrArg (fun y₀ : Label => z y₀.val) he
    simp only [L,flow,glide,y_left,z_left,Hopf.spin,y_spin,z_spin] at hy hz
    have hn : 0 < z q.val^2 + y q.val^2 := by
      have h := unit q
      unfold W at h
      change |m q.val| < 1 at hq
      nlinarith [sq_abs (m q.val),abs_nonneg (m q.val)]
    apply (mul_right_cancel₀ hn.ne')
    unfold u
    linear_combination y q.val * hy + z q.val * hz
  obtain ⟨j,hj⟩ := (cos_eq_one_iff _).mp hc
  have hju : (j : ℝ)*π = u := by linarith
  have hc' (s : ℝ) : (clock a).time s (p,q.val) = s*(1+p^2) := by
    simp [Clock.time,clock,track,elapsed,cap_on_plateau ha q hp,intervalIntegral.integral_const]
    poly_close
  refine ⟨j,?_⟩
  have ht : (clock a).time u (p,q.val) = t := (clock a).time_read _ _
  rw [← ht,τ,tauExt,hc',hc',← hju]
  poly_close

def angle (a p : ℝ) (q : Label) := π + δ a p q/2

theorem multiples {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label) (j : ℤ) :
    flow a p (j*τ a p q) q = L (j*angle a p q) q := by
  let f := fun t : ℝ => L (-(t*angle a p q)) (flow a p (t*τ a p q) q)
  have hf : Function.Periodic f 1 := by
    intro t
    unfold f
    rw [add_mul,add_mul,one_mul,one_mul,flow_add ha,turn,flow_left ha,← L_add]
    unfold angle
    rw [neg_add_rev,add_assoc,add_comm (-(t*_)),← add_assoc,neg_add_cancel,zero_add]
  have he := hf.int_mul_eq j
  simp only [f,mul_one,zero_mul,neg_zero,start,L_zero] at he
  have h' := congrArg (L (j*angle a p q)) he
  rw [← L_add,add_neg_cancel,L_zero] at h'
  exact h'

theorem point_move {a : ℝ} (ha : 0 < a) (p : ℝ) (z d : Coord) (hd : d.1 = 0) :
    point a p (z+d) = L (d.2.1/2) (flow a p d.2.2 (point a p z)) := by
  simp only [point,Prod.fst_add,Prod.snd_add,hd,add_zero,flow_left ha,← L_add,← flow_add ha]
  rw [add_comm d.2.2,add_comm (d.2.1/2),add_div]

theorem signed_turn {a : ℝ} (ha : 0 < a) (p : ℝ)
    (q : Label) (hp : a ≤ roundClairaut q ^ 2) :
    angle a p q = π + (2*p^2*(if 0 < roundClairaut q then π else -π))/2 := by
  rw [angle,delta_eq]
  split
  · next h => rw [drift_plateau_pos ha q hp h]
  · next h =>
      have hn : m q.val ≤ 0 := le_of_not_gt h
      have hneg : (∫ u in (0:ℝ)..π, m q.val * quotient a (W (Hopf.rotate u q.val))) ≤ 0 := by
        apply neg_nonneg.mp
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_nonneg pi_pos.le
        intro u _
        have hu : 0 ≤ W (Hopf.rotate u q.val) := by unfold W; positivity
        apply neg_nonneg.mpr
        exact mul_nonpos_of_nonpos_of_nonneg hn
          (div_nonneg (Real.smoothTransition.nonneg _) hu)
      have he := abs_drift_plateau ha q hp
      rw [abs_of_nonpos hneg] at he
      rw [neg_eq_iff_eq_neg.mp he]

theorem frequency_turn {a : ℝ} (ha : 0 < a) (n : ℕ) (q : Label)
    (hp : a ≤ roundClairaut q ^ 2) :
    cos (order n * angle a (amplitude n) q) = 1 := by
  have ho : Odd (order n) := ⟨n+2,by rw [order_eq]; omega⟩
  have hz := (phase_odd (order n) ho (δ a (amplitude n) q)).trans ((high_modes n ha).2 q |>.mpr hp)
  rw [Level8.phase_formula] at hz
  simpa [angle,-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.re hz

theorem shift {ℓ : ℕ} {β : ℝ} {d : Coord} {j : ℤ}
    (h : cos (d.2.1/2+j*β) = 1) (ht : cos (ℓ*β) = 1) (hd : d.1 = 0) :
    PeriodicShift (ℓ/2) d := by
  obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h
  obtain ⟨l,hl⟩ := (cos_eq_one_iff _).mp ht
  have hh : cos ((ℓ:ℝ)/2 * d.2.1) = 1 := by
    apply (cos_eq_one_iff _).mpr
    refine ⟨(ℓ:ℤ)*k-j*l,?_⟩
    push_cast
    linear_combination (ℓ:ℝ)*hk - (j:ℝ)*hl
  exact ⟨hd,hh,sin_eq_zero_iff_cos_eq.mpr (Or.inl hh)⟩

def zone (a : ℝ) : Set ℝ := {x | a < x^2 ∧ |x| < 1}

theorem deck {a : ℝ} (ha : 0 < a) (n : ℕ) (x x' : Coord)
    (hx : x.1 ∈ zone a) (hx' : x'.1 ∈ zone a)
    (he : point a (amplitude n) x = point a (amplitude n) x') :
    ∃ d, PeriodicShift (order n/2) d ∧ x' = x + d ∧
      ∀ y : Coord, y.1 ∈ zone a → y.1 * x.1 > 0 →
        point a (amplitude n) (y+d) = point a (amplitude n) y := by
  let p := amplitude n
  let q := point a p x
  have hq : roundClairaut q = x.1 := point_level hx.2 _ _
  have h₀ : x'.1 = x.1 := (point_level hx'.2 a p).symm.trans ((congrArg roundClairaut he.symm).trans hq)
  let d := x' - x
  have hd : d.1 = 0 := sub_eq_zero.mpr h₀
  have hxD : x' = x + d := by unfold d; abel
  have hp : a ≤ roundClairaut q ^ 2 := by rw [hq]; exact hx.1.le
  have hf : L (d.2.1/2) (flow a p d.2.2 q) = q := by
    change L _ (flow _ _ _ (point a p x)) = _
    rw [← point_move ha p x d hd,← hxD]
    exact he.symm
  obtain ⟨j,hj⟩ := return_times ha (by rw [hq]; exact hx.2) hp hf
  rw [hj,multiples ha,← L_add] at hf
  have hcos := left_free hf
  refine ⟨d,shift hcos (frequency_turn ha n q hp) hd,hxD,?_⟩

  intro y hy hsign
  let r' := point a p y
  have hr : roundClairaut r' = y.1 := point_level hy.2 _ _
  have hp' : a ≤ roundClairaut r' ^ 2 := by rw [hr]; exact hy.1.le
  have hpos : 0 < (order n:ℝ) := by linarith [large n]
  have ht : τ a p q = τ a p r' :=
    (plateau_time ha hpos q hp).trans (plateau_time ha hpos r' hp').symm
  have hangle : angle a p q = angle a p r' := by
    rw [signed_turn ha p q hp,signed_turn ha p r' hp',hq,hr]
    rcases mul_pos_iff.mp hsign with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [if_pos h₁,if_pos h₂]
    · rw [if_neg (not_lt.mpr h₁.le),if_neg (not_lt.mpr h₂.le)]
  change point a p (y+d) = r'
  rw [point_move ha p y d hd]
  change L _ (flow a p d.2.2 r') = _
  rw [hj,ht,multiples ha,← L_add,← hangle]
  exact left_fix hcos _

theorem zone_open (a : ℝ) : IsOpen (zone a) := by
  exact (isOpen_lt continuous_const (continuous_id.pow 2)).inter
    (isOpen_lt continuous_id.abs continuous_const)

/-- Actual annulus for the smooth moving spin flow. The cap parameter a is
the square of the threshold in absolute Clairaut level. -/
def annulus {a ρ : ℝ} (ha : 0 < a) (hd : 0 < ρ) (hs : a < (ρ/2)^2)
    (n : ℕ) (b : Cylinder) (hb : b.φ = flow a (amplitude n))
    (hm : b.clairaut = roundClairaut) :
    Annulus b ρ (order n/2) where
  pos := hd
  levelContinuous := hm.symm ▸ continuous_level
  W := zone a
  wide := by
    intro x hx
    exact ⟨by nlinarith [hx.1,sq_abs x],by linarith [hx.2]⟩
  avoids := by
    intro x hx he
    have ht := hx.1
    rw [he] at ht
    linarith
  project := point a (amplitude n)
  chart := fun _ _ => (point_continuous ha _).continuousAt
  level := by intro x hx; rw [hm]; exact point_level hx.2 _ _
  spin := by intro x _ t; rw [hb]; exact point_spin ha _ x t
  localLift := by
    intro q hq
    rw [hm] at hq
    exact localLift ha _ (zone a) (zone_open _) (fun _ h => h.2) _ hq
  deck := deck ha n

theorem frequency_pos (n : ℕ) : 0 < (order n : ℝ)/2 := by linarith [large n]

end Twisted.Schedule.Spin

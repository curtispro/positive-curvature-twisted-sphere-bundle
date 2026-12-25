import FamBudgetCoordinates

/-! Identify all deck translations and check the longitude frequency
for both orientations, including the antipodal return. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology Real

theorem z_left (u : ℝ) (x : Atlas.X) : z (left u x) = z x := by
  calc
    _ = (sin u^2+cos u^2)*z x := by simp [z,left,leftGen,-sin_sq_add_cos_sq,-cos_sq_add_sin_sq]; ring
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
    ring
  refine ⟨j,?_⟩
  have ht : (clock a).time u (p,q.val) = t := (clock a).time_read _ _
  rw [← ht,τ,tauExt,hc',hc',← hju]
  ring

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

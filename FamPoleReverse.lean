import FamPassMix

noncomputable section
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1900000

/- Spin reversal, including its longitude on the specific westward
   section used in the angular ODE. -/
open Twisted.End8 (spinI rotateI)
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization

def rev := spinI (-(π/2))

lemma rev_m (q : Label) : m (rev q).val = -m q.val := by
  simp [rev,m,spinI,rotateI]
  poly_close

lemma rev_y (q : Label) : y (rev q).val = -y q.val := by simp [rev,y,spinI,rotateI];poly_close

lemma rev_energy (q : Label) : W (rev q).val = W q.val := by rw [W,W,rev_m,rev_y,neg_sq,neg_sq]

lemma rev_spin (q : Label) (t : ℝ) : Hopf.spin t (rev q) = rev (Hopf.spin (-t) q) := by
  apply Subtype.ext
  funext j; fin_cases j <;> simp [rev,spinI,rotateI,Hopf.spin,Hopf.rotate] <;> poly_close

lemma rev_W (q : Label) (t : ℝ) :
    W (Hopf.rotate t (rev q).val) = W (Hopf.rotate (-t) q.val) := by
  change W (Hopf.spin t (rev q)).val = W (Hopf.spin (-t) q).val
  rw [rev_spin,rev_energy]

lemma rev_time (a p : ℝ) (q : Label) (t : ℝ) :
    (Glide.clock a).time t (p,(rev q).val) = -(Glide.clock a).time (-t) (p,q.val) := by
  let f := fun s => 1+p^2 * Glide.cap a (W (Hopf.rotate s q.val))
  change (∫ s in (0:ℝ)..t, 1+p^2 * Glide.cap a (W (Hopf.rotate s (rev q).val))) =
    -(∫ s in (0:ℝ)..-t, f s)
  simp_rw [rev_W]
  change (∫ s in (0:ℝ)..t, f (-s)) = _
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

lemma rev_bend (a p : ℝ) (q : Label) (t : ℝ) :
    bend a t (p,(rev q).val) = bend a (-t) (p,q.val) := by
  let f := fun s => p^2*m q.val * quotient a (W (Hopf.rotate s q.val))
  change (∫ s in (0:ℝ)..t, p^2*m (rev q).val * quotient a (W (Hopf.rotate s (rev q).val))) =
    (∫ s in (0:ℝ)..-t, f s)
  simp_rw [rev_W,rev_m,mul_neg,neg_mul]
  change (∫ s in (0:ℝ)..t, -f (-s)) = _
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_symm,neg_neg]

lemma rev_flow (a p t : ℝ) (q : Label) :
    flow a p t (rev q) = rev (flow a p (-t) q) := by
  obtain ⟨s,hs⟩ := (Glide.clock a).onto t (p,(rev q).val)
  rw [← hs,at_time,rev_time,neg_neg,at_time,glide,glide,rev_bend,rev_spin]
  exact L_spinI _ _ _

lemma rev_meridian {v : ℝ} (hv : |v| < 1) :
    rev (meridian v) = L (-(π/2)) (meridian (-v)) := by
  apply Subtype.ext
  funext j; fin_cases j <;>
    simp [rev,spinI,rotateI,meridian,clamp_eq hv,clamp_eq (show |-v| < 1 by rwa [abs_neg]),
      L,left,r,s,sub_eq_add_neg]

lemma rev_chart {v u : ℝ} (hv : |v| < 1) (p α t : ℝ) :
    flow (u^2) p t (L (α/2) (meridian (-v))) =
      rev (flow (u^2) p (-t) (L ((α+π)/2) (meridian v))) := by
  rw [← rev_flow,show rev (L ((α+π)/2) (meridian v)) =
    L ((α+π)/2) (rev (meridian v)) from (L_spinI _ _ _).symm,
    rev_meridian hv,← L_add,show (α+π)/2+-(π/2) = α/2 by ring]

lemma rev_field {n : ℕ} {p : Choice} {ρ u : ℝ} (P : Profiles (n+3) p ρ u)
    (i : Side) (q : Label) :
    field P i (rev q).val = -Complex.I * field P i q.val := by
  simp only [rev,spinI,spin,show wave (-(π/2)) = -Complex.I by simp [wave_eq]]

/- Both resonant orientations reduce to the passage formula along a
   single eastward meridian. Even indices form a cofinal sequence. -/
section
variable {n : ℕ} {p : Choice} {ρ u : ℝ} (P : Profiles (n+3) p ρ u)

def Passage : Prop :=
  ∀ i : Side, ∀ m : ℝ, u ≤ m → m < 1 → ∀ α t : ℝ,
    field P i (flow (u^2) (amplitude n) t (L (α/2) (meridian m))).val =
      signal (n+3) P.f i m (order n/2*α) t

lemma west_phase (hn : Even n) (m α : ℝ) :
    p.angular ρ m (order n/2*(α+π)-π/2) = p.angular ρ m (order n/2*α) := by
  obtain ⟨k,hk⟩ := hn
  have he : (order n:ℝ)/2*(α+π)-π/2 = order n/2*α + (k+1:ℕ)*(2*π) := by
    rw [order_eq,hk]
    push_cast
    poly_close
  rw [he]
  simp only [Choice.angular,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

lemma point_right (hu : 0 < u) (n : ℕ) (m α t v : ℝ) :
    flow (u^2) (amplitude n) v (point (u^2) (amplitude n) (m,α,t)) =
    flow (u^2) (amplitude n) (t+v) (L (α/2) (meridian m)) := by
  rw [point,flow_left (sq_pos_of_pos hu),← flow_add (sq_pos_of_pos hu),
    flow_left (sq_pos_of_pos hu),add_comm v]

lemma both (hu : 0 < u) (hn : Even n) (hp : Passage P) (i : Side)
    {m : ℝ} (hl : u ≤ |m|) (hr : |m| < 1) (α t v : ℝ) :
    let a := p.angular ρ m (order n/2*α)
    ∃ z : ℂ, Mean (n+3) (fun s => field P i (flow (u^2) (amplitude n) (v+s)
      (point (u^2) (amplitude n) (m,α,t))).val) z ∧
      z.re = componentX a i ∧ z.im = componentY a i := by
  dsimp only
  simp_rw [point_right hu,← add_assoc t v]
  rcases le_total 0 m with hm|hm
  · rw [abs_of_nonneg hm] at hl hr
    simp_rw [hp i m hl hr α]
    exact ⟨_, (P.average i m _ hl hr.le).shift _,east_components p ρ i (hu.trans_le hl) _⟩
  · rw [abs_of_nonpos hm] at hl hr
    have he : |-m| < 1 := by rwa [abs_of_nonneg (neg_nonneg.mpr hm)]
    have h (s : ℝ) : flow (u^2) (amplitude n) (t+v+s) (L (α/2) (meridian m)) =
        rev (flow (u^2) (amplitude n) (-(t+v)-s) (L ((α+π)/2) (meridian (-m)))) := by
      simpa only [neg_neg,neg_add',sub_eq_add_neg] using
        (rev_chart (u:=u) he (amplitude n) α (t+v+s))
    simp_rw [h,rev_field,hp i (-m) hl hr (α+π)]
    have hh := west_components p ρ i (hu.trans_le hl) (order n/2*(α+π))
    rw [neg_neg,west_phase hn] at hh
    exact ⟨_, (P.average i (-m) _ hl hr.le).reverse _,hh⟩

lemma polar_label (a p : ℝ) (q : Label) (hq : |roundClairaut q| < 1) :
    ∃ α t : ℝ, point a p (roundClairaut q,α,t) = q := by
  have h (z : ℂ) : ‖z‖ * cos z.arg = z.re ∧ ‖z‖ * sin z.arg = z.im :=
    ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩
  exact ⟨_,_,unwrap_point a p h h q hq⟩

lemma on_point {b : Cylinder} {ω : ℝ} (c : Annulus b ρ ω)
    {z : Coord} (hz : z.1 ∈ c.W) :
    p.angles ρ b c.phase (c.project z) = p.angular ρ z.1 (ω*z.2.1) := by
  have hc := c.level z hz
  have hw : b.clairaut (c.project z) ∈ c.W := by rw [hc]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hw
  obtain ⟨d,⟨_,hk,hs⟩,he,_⟩ := c.deck z _ hz hu hp.symm
  rw [Choice.angles,hc,Annulus.phase,he]
  change p.angular ρ z.1 (ω*(z.2.1+d.2.1)) = _
  simp [Choice.angular,mul_add,Real.cos_add,Real.sin_add,hk,hs]
end

/- The tapered angle agrees with the physical normal shift. This avoids
   imposing the untapered rotation on pointwise zero-mean profiles. -/

variable {n : ℕ} {p : Choice} {ρ u t : ℝ} {d : Data}

lemma angles_at (H : Setup n d u) (p : Choice) {m α v : ℝ}
    (hm : |m| < 1) :
    p.angles d.δ d.b H.chart.phase (point (u^2) (amplitude n) (m,α,v)) =
      p.angular d.δ m (order n/2*α) := by
  by_cases h : active d.δ m
  · exact on_point H.chart (p:=p) (z:=(m,α,v)) (H.chart.wide m h)
  · rw [Choice.angles,H.level,point_level (z:=(m,α,v)) hm]
    simp [Choice.angular,inactive d.δpos h]

lemma shift_at (H : Setup n d u) {m α v : ℝ} (i : Side) (t : ℝ)
    (hm : |m| < 1) :
    Normal.shift H i t (point (u^2) (amplitude n) (m,α,v)) =
      Normal.argument i u d.δ t m (order n/2*α) := by
  by_cases h : Normal.support u d.δ m
  · exact Normal.shift_chart H i t (z:=(m,α,v)) (Normal.support_zone H.positive H.small h)
  · rw [Normal.shift,H.level,point_level (z:=(m,α,v)) hm]
    exact (Normal.argument_zero H.positive H.small h i t _).trans
      (Normal.argument_zero H.positive H.small h i t _).symm

lemma equator_zero (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side)
    (q : Label) (hq : 1 ≤ |roundClairaut q|) (s : ℝ) :
    field P i (flow (u^2) (amplitude n) s q).val = 0 := by
  apply south hρ
  have he := unit (flow (u^2) (amplitude n) s q)
  have hc : m (flow (u^2) (amplitude n) s q).val = m q.val := conserved _ _ _ _
  rw [Glide.W,hc] at he
  change 1 ≤ |m q.val| at hq
  nlinarith [sq_abs (m q.val),sq_nonneg (y (flow (u^2) (amplitude n) s q).val)]

lemma physical (H : Setup n d u) (hn : Even n)
    (ht : 0 < t) (ht' : t < 1) (P : Profiles (n+3) (smallChoice t ht) d.δ u)
    (hp : Passage P) (i : Side) (q : Label) (s : ℝ) :
    PoleData i ((smallChoice t ht).angles d.δ d.b H.chart.phase q)
      (fun v => (wave (-Normal.shift H i t q) *
        field P i (flow (u^2) (amplitude n) (s+v) q).val).re) := by
  rcases lt_or_ge |roundClairaut q| u with hl | hl
  · rw [Choice.angles,H.level]
    exact off H.positive d.δpos H.small P i q _ _ _ hl
  rcases lt_or_ge |roundClairaut q| 1 with hr | hr
  · obtain ⟨α,v,hq⟩ := polar_label (u^2) (amplitude n) q hr
    have hz := both P H.positive hn hp i hl hr α v s
    simp only [hq] at hz
    have ha := angles_at H (smallChoice t ht) (α:=α) (v:=v) hr
    have hs := shift_at H (α:=α) (v:=v) i t hr
    rw [hq] at ha hs
    rw [ha,hs]
    obtain ⟨z,hz,hx,hy⟩ := hz
    exact project_mean ht ht' d.δpos H.small i _ hz hx hy
  · simp_rw [equator_zero d.δpos P i q hr,mul_zero,Complex.zero_re]
    rw [Choice.angles,H.level]
    apply PoleData.nonresonant (τ:=0) (ρ:=-1) (U:=fun _ => 0) (V:=fun _ => 0)
    · rw [Choice.angular_size,cutoff_right d.δpos (by linarith [d.δpos])];norm_num
    · norm_num
    · simp
    · simp
    · simp
    · simp
end Twisted.Schedule.Spin.BandJet

/- Specialized end data entering the final averaging theorem. -/
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Resonant BandRealization Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active) (n : ℕ)
  (T : Tensors)

def poleSetup : Setup n (datum e T n) u := ⟨Y.hu,Y.hd,rfl,rfl⟩
def poleChoice (Y : Adaptive u ρ B Q) (n : ℕ) := smallChoice (Y.τ n) (Y.pos n)

lemma poleG : ((e.poleSetup n T).isotopy (poleChoice Y n)).G = (Y.x n).G :=
  (e.poleSetup n T).same_G (initialSetup n Y.hu Y.hρ Y.hs Y.hd) rfl (poleChoice Y n)

lemma shift_both {d d' : Data} (h : Setup n d u) (k : Setup n d' u)
    (he : d.δ = d'.δ) (i : Side) (t : ℝ) (q : Label) :
    Normal.shift h i t q = Normal.shift k i t q := by
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · have hq' : d.b.clairaut q ∈ h.chart.W := by rw [h.level]; exact hq
    obtain ⟨hz,hz'⟩ := h.chart.pick_spec hq'
    have h₃ : (h.chart.pick q).1 ∈ k.chart.W := hz
    have h₄ : k.chart.project (h.chart.pick q) = q := hz'
    conv_lhs => rw [← hz',Normal.shift_chart h i t hz]
    conv_rhs => rw [← h₄,Normal.shift_chart k i t h₃]
    rw [← he]
  · have hn : ¬Normal.support u d.δ (roundClairaut q) := fun h' =>
      hq (Normal.support_zone h.positive h.small h')
    have hn' : ¬Normal.support u d'.δ (roundClairaut q) := he ▸ hn
    rw [Normal.shift,Normal.shift,h.level,k.level,Normal.argument_zero h.positive h.small hn,
      Normal.argument_zero k.positive k.small hn']

theorem sample_pole (hn : Even n) (hp : BandJet.Passage (Y.x n).profile)
    (i : Side) (q : Label) (s : ℝ) :
    PoleData i ((poleChoice Y n).angles ρ (e.chart n) (e.poleSetup n T).chart.phase q)
      (fun t => sample Y n i q (s+t)) := by
  have hh := BandJet.physical (e.poleSetup n T) hn (Y.pos n)
    (lt_min_iff.mp (Y.small n).1).1 (Y.x n).profile hp i q s
  simp only [sample,(Y.x n).normShift_eq]
  rw [shift_both n (e.poleSetup n T) (initialSetup n Y.hu Y.hρ Y.hs Y.hd) rfl i _ q] at hh
  exact hh

theorem end_jets (hT : T.k n = e.band n) (hn : Even n) (hp : BandJet.Passage (Y.x n).profile) :
    Nonempty (EndJets (datum e T n) (poleChoice Y n) B) := by
  let a := poleChoice Y n
  let x := Y.x n
  let h := e.poleSetup n T
  let c := (initialSetup n Y.hu Y.hρ Y.hs Y.hd)
  let v := c.transport h rfl x.speeds
  have hl (q : Label) : (e.lower n).K q.val = v.L * (datum e T n).b.clairaut q ^ 2 := rfl
  have hr (q : Label) : (e.upper n).K q.val =
      v.L * (datum e T n).b.clairaut ((h.isotopy a).G (1/v.L) q) ^ 2 := by
    rw [e.upper_K]
    have he : (h.isotopy a).G = x.G := e.poleG n T
    rw [he]
    rfl
  refine ⟨fromPoles (ζ:=h.chart.phase) v (e.band_pulls n hT) hl hr ?_ ?_⟩
  · intro q
    have hm := e.sample_pole n T hn hp .minus q 0
    simp only [zero_add] at hm
    change PoleData _ _ (fun t => (e.lower n).J ((e.chart n).φ t q).val)
    simp_rw [e.lower_J]
    exact hm
  · intro q
    change PoleData _ (a.angles ρ (e.chart n) h.chart.phase ((h.isotopy a).G (1/v.L) q))
      (fun t => (e.upper n).J ((e.chart n).φ t q).val)
    have he : (h.isotopy a).G = x.G := e.poleG n T
    rw [he]
    simp_rw [e.upper_J]
    exact e.sample_pole n T hn hp .plus (x.G (1/x.L) q) (Real.pi/4)

end Twisted.Schedule.Spin.Adaptive.Active

/- The plateau clock and integrated longitude correction. -/
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background

lemma order_pos (n : ℕ) : 0 < (order n:ℝ) := by linarith [large n]

lemma ratio_eq (n : ℕ) : ratio (n+3) = 1+1/(order n : ℝ) := by
  have he : (order n : ℝ) = 2*((n:ℝ)+3)-1 := by rw [order_eq];push_cast;poly_close
  have hd : (order n:ℝ) ≠ 0 := (order_pos n).ne'
  unfold ratio
  push_cast
  rw [← he,show 2*((n:ℝ)+3)=order n+1 by linarith]
  field_simp

lemma period_eq {u : ℝ} (hu : 0 < u) (n : ℕ) (q : Label)
    (hq : u^2 ≤ roundClairaut q ^ 2) :
    τ (u^2) (amplitude n) q = Resonant.period (n+3) := by
  rw [Resonant.period,ratio_eq]
  exact plateau_time (sq_pos_of_pos hu) (order_pos n) _ hq

lemma at_clock {u : ℝ} (hu : 0 < u) (n : ℕ) (q : Label) (t : ℝ)
    (hq : u^2 ≤ roundClairaut q ^ 2) :
    flow (u^2) (amplitude n) (t*ratio (n+3)) q = glide (u^2) (amplitude n) t q := by
  have he : (Glide.clock (u^2)).time t (amplitude n,q.val) = t*ratio (n+3) := by
    simp [Clock.time,Glide.clock,track,elapsed,cap_on_plateau (sq_pos_of_pos hu) q hq,
      intervalIntegral.integral_const,ratio_eq,amplitude,sq_size (order_pos n)]
    ring
  rw [← he,at_time]

def height (v : ℝ) := √(1-v^2)

lemma meridian_z {v : ℝ} (hv : |v| < 1) : z (meridian v).val = height v := by
  have he : y (meridian v).val = 0 := by simp [y,meridian]
  have hm : m (meridian v).val = v := meridian_level hv
  have hs := unit (meridian v)
  rw [Glide.W,he,hm] at hs
  have hp : 0 ≤ z (meridian v).val := by simp [z,meridian,r,s]; positivity
  rw [height,show 1-v^2 = z (meridian v).val ^ 2 from by linarith,sqrt_sq hp]

lemma meridian_y (v : ℝ) : y (meridian v).val = 0 := by simp [y,meridian]

lemma meridian_drift {u v : ℝ} (hu : 0 < u) (hv : |v| < 1) (hl : u ≤ v)
    (n : ℕ) (t : ℝ) :
    bend (u^2) t (amplitude n,(meridian v).val) =
      (2*t + phaseAngle (height v * cos (2*t)) (-(height v * sin (2*t))) v) /
        (2*order n) := by
  let q := meridian v
  let Y := fun s => y (Hopf.rotate s q.val)
  let Z := fun s => z (Hopf.rotate s q.val)
  have hm : m q.val = v := meridian_level hv
  have hw : u^2 ≤ roundClairaut q ^ 2 := by rw [meridian_level hv];gcongr
  have h0 : 0 < v := hu.trans_le hl
  have he : bend (u^2) t (amplitude n,q.val) = amplitude n^2 *
      (∫ s in (0:ℝ)..t, v/(Y s^2+v^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change amplitude n^2*m q.val * quotient (u^2) (Glide.W (Hopf.rotate s q.val)) = _
    rw [quotient,cap_on_plateau (sq_pos_of_pos hu) q hw,Glide.W,m_spin,hm]
    unfold Y;poly_close
  have hh (s : ℝ) : HasDerivAt (fun r => phaseAngle (Z r) (Y r) v / 2 + r)
      (v/(Y s^2+v^2)) s := by
    have h := spin_energy q s
    rw [hm] at h
    apply (((phaseAngle_hasDerivAt h0 h (dz q.val s) (dy q.val s)).div_const 2).fun_add
      (hasDerivAt_id' s)).congr_deriv
    unfold Y;poly_close
  have cy : Continuous Y := continuous_iff_continuousAt.mpr (fun s => (dy q.val s).continuousAt)
  have hc : Continuous (fun s => v/(Y s^2+v^2)) :=
    continuous_const.div ((cy.pow 2).add continuous_const) (fun s => by positivity)
  have hz : phaseAngle (Z 0) (Y 0) v = 0 := by simp [phaseAngle,Y,y_spin,q,meridian_y]
  have hY : Y t = -(height v * sin (2*t)) := by simp [Y,q,y_spin,meridian_z hv,meridian_y]
  have hZ : Z t = height v * cos (2*t) := by simp [Z,q,z_spin,meridian_z hv,meridian_y]
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh s)
    (hc.intervalIntegrable _ _),hz,hY,hZ,amplitude,sq_size (order_pos n)]
  have ho := order_pos n
  field_simp
  poly_close

/- The meridian azimuth and the direction of the velocity. -/

lemma phaseAngle_trig {v d H b : ℝ} (hv : 0 < v) (hd : 0 < d) (hH : H^2=1-v^2)
    (he : d^2=1-(H*cos b)^2) :
    let B := phaseAngle (H*cos b) (-(H*sin b)) v
    cos (b+B) = v*cos b / d ∧ sin (b+B) = sin b / d := by
  let C := cos b
  let S := sin b
  let A := v*C^2+S^2
  let D := (1-v)*C*S
  have ht : S^2+C^2=1 := sin_sq_add_cos_sq b
  have hn : (-(H*S))^2+v^2+v=A*(1+v) := by
    unfold A;rw [neg_sq,mul_pow,hH];linear_combination -(v+v^2)*ht
  have ha : 0 < A := pos_of_mul_pos_left (hn ▸ (by positivity : 0 < (-(H*S))^2+v^2+v))
    (by positivity : 0 ≤ 1+v)
  have h₁ : C*A-S*D=v*C := by unfold A D;linear_combination v*C*ht
  have h₂ : S*A+C*D=S := by unfold A D;linear_combination S*ht
  have hd' : d^2=v^2*C^2+S^2 := by rw [he,mul_pow,hH];unfold C S; linarith [sin_sq_add_cos_sq b]
  have h₃ : A^2 + D^2 = d^2 := by
    unfold A D;rw [hd'];linear_combination (v^2*C^2+S^2)*ht
  have hb : phaseAngle (H*C) (-(H*S)) v = arctan (D/A) := by
    rw [phaseAngle,hn]
    congr 1
    have hc : 0 < 1+v := by positivity
    field_simp
    unfold D
    linear_combination C*S*hH
  have hx : 1+(D/A)^2=(d/A)^2 := by field_simp;linarith
  have h₄ : cos (arctan (D/A)) = A/d := by
    rw [cos_arctan,hx,sqrt_sq (by positivity)]
    field_simp
  have h₅ : sin (arctan (D/A)) = D/d := by
    rw [sin_arctan,hx,sqrt_sq (by positivity)]
    field_simp
  dsimp only
  rw [hb,cos_add,sin_add,h₄,h₅]
  change C*(A/d)-S*(D/d)=v*C/d ∧ S*(A/d)+C*(D/d)=S/d
  constructor <;> field_simp <;> linarith

/- The meridian azimuth and the direction of the velocity. -/

def az (v b : ℝ) :=
  b + phaseAngle (height v * cos b) (-(height v * sin b)) v

def signed (b x : ℝ) := if 0 ≤ sin b then x else -x
def dir (v d b : ℝ) := signed b (arccos (v/d))

lemma signed_bound {x b : ℝ} (hx : 0 ≤ x) :
    -(π/2) ≤ signed b (arccos x) ∧ signed b (arccos x) ≤ π/2 := by
  unfold signed
  have := arccos_nonneg x
  have := arccos_le_pi_div_two.mpr hx
  split <;> constructor <;> linarith

lemma height_sq {v : ℝ} (hv : 0 < v) (h1 : v < 1) : height v ^ 2 = 1-v^2 :=
  sq_sqrt (by nlinarith)

lemma height_pos {v : ℝ} (hv : 0 < v) (h1 : v < 1) : 0 < height v :=
  sqrt_pos.mpr (by nlinarith)

lemma north_range {b : ℝ} (hl : -π ≤ b) (hr : b ≤ π) (hc : 0 < cos b) :
    -(π/2) < b ∧ b < π/2 := by
  constructor
  · by_contra! h
    have hh := cos_nonpos_of_pi_div_two_le_of_le (x:=-b) (by linarith) (by linarith [pi_pos])
    rw [cos_neg] at hh
    exact hc.not_ge hh
  · exact lt_of_not_ge fun h => hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos]))

lemma az_eq {v d b : ℝ} (hv : 0 < v) (h1 : v < 1) (hd : 0 < d)
    (he : d^2=1-(height v*cos b)^2) (hl : -π ≤ b) (hr : b ≤ π) (hc : 0 < cos b) :
    az v b = signed b (arccos (Longitude.argument v d)) := by
  have hu := height_pos hv h1
  have hx := (phaseAngle_trig hv hd (height_sq hv h1) he).1
  have eq : Longitude.argument v d = cos (az v b) := by
    rw [Longitude.argument,az,hx,show 1-d^2=(height v*cos b)^2 by linarith,
      sqrt_sq (by positivity)]
    change v * (height v*cos b) / (d * height v) = _
    field_simp
  obtain ⟨hp,hq⟩ := north_range hl hr hc
  let D := -(height v * cos b) * -(height v * sin b) / ((-(height v * sin b))^2+v^2+v)
  change b + arctan D = _
  rw [eq,signed]
  change b + arctan D = if _ then arccos (cos (b+arctan D)) else -arccos (cos (b+arctan D))
  split
  · rename_i h
    have h₁ : 0 ≤ b := le_of_not_gt fun h' =>
      h.not_gt (sin_neg_of_neg_of_neg_pi_lt h' (by linarith [pi_pos]))
    have h₂ : 0 ≤ arctan D := arctan_nonneg.mpr (by unfold D;rw [neg_mul_neg]; positivity)
    rw [arccos_cos (by positivity) (by linarith [arctan_lt_pi_div_two D])]
  · rename_i h
    have h₁ : b < 0 := lt_of_not_ge fun h' => h (sin_nonneg_of_nonneg_of_le_pi h' hr)
    have h₂ : arctan D < 0 := lt_of_not_ge fun h' => by
      have h₃ := arctan_nonneg.mp h'
      unfold D at h₃
      exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity))
        (neg_pos.mpr (mul_neg_of_pos_of_neg hu (lt_of_not_ge h)))) (by positivity)).not_ge h₃
    rw [← cos_neg (b+arctan D),arccos_cos (by linarith) (by linarith [neg_pi_div_two_lt_arctan D]),neg_neg]

lemma dir_trig {v d b : ℝ} (hv : 0 < v) (h1 : v < 1) (hd : 0 < d)
    (he : d^2=1-(height v*cos b)^2) :
    cos (dir v d b) = v/d ∧ sin (dir v d b) = height v*sin b/d := by
  have h₁ : d^2=v^2+(height v*sin b)^2 := by
    rw [he,mul_pow,mul_pow,height_sq hv h1]
    linear_combination (v^2-1)*sin_sq_add_cos_sq b
  have hvd : v/d ≤ 1 := (div_le_one hd).mpr (by nlinarith [sq_nonneg (height v*sin b)])
  have h₂ : 1-(v/d)^2=(height v*sin b/d)^2 := by field_simp;linarith
  have h₃ : cos (arccos (v/d)) = v/d := cos_arccos (by have : 0 < v/d := (by positivity);linarith) hvd
  have h₄ : sin (arccos (v/d)) = |height v*sin b/d| := by rw [sin_arccos,h₂,sqrt_sq_eq_abs]
  unfold dir signed
  split
  · exact ⟨h₃, h₄.trans (abs_of_nonneg (by unfold height;positivity))⟩
  · rename_i hh
    have h : height v*sin b/d < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (height_pos hv h1) (lt_of_not_ge hh)) hd
    rw [cos_neg,sin_neg,h₃,h₄,abs_of_neg h,neg_neg]
    exact ⟨rfl,rfl⟩

/- The meridian azimuth and the direction of the velocity. -/

def raw (v t : ℝ) := Hopf.rotate t (meridian v).val

lemma raw_z {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    z (raw v t) = height v * cos (2*t) := by simp [raw,z_spin,meridian_z hv,meridian_y]

lemma raw_polar {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    raw v t = ![r v*cos t,-s v*sin t,-s v*cos t,r v*sin t] := by
  simpa [L_zero] using polar hv 0 t

lemma raw_uv {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    U (raw v t) * V (raw v t) = ⟨v*cos (2*t),sin (2*t)⟩ := by
  have hr : r v^2=(1+v)/2 := Real.sq_sqrt (by linarith [(abs_lt.mp hv).1])
  have hs : s v^2=(1-v)/2 := Real.sq_sqrt (by linarith [(abs_lt.mp hv).2])
  rw [raw_polar hv]
  apply Complex.ext <;> simp [U,V,Real.cos_two_mul,Real.sin_two_mul]
  · linear_combination (cos t^2-sin t^2)*(hr-hs) - v*sin_sq_add_cos_sq t
  · linear_combination 2*(cos t*sin t)*(hr+hs)

lemma raw_dir {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    U (raw v t) * conj (V (raw v t)) = ⟨v,-(height v*sin (2*t))⟩ := by
  have hx (x : Atlas.X) : U x * conj (V x) = ⟨m x,y x⟩ := by
    apply Complex.ext <;> simp [U,V,m,y] <;> poly_close
  have hm : m (meridian v).val = v := meridian_level hv
  simp [hx,raw,m_spin,hm,y_spin,meridian_z hv,meridian_y]

lemma raw_positive {v t : ℝ} (hv : |v| < 1) (ht : t ∈ Set.Ioo (-(π/2)) (π/2)) :
    0 < (U (raw v t)).re := by
  have hr : 0 < r v := sqrt_pos.mpr (by linarith [(abs_lt.mp hv).1])
  have hs : 0 < s v := sqrt_pos.mpr (by linarith [(abs_lt.mp hv).2])
  have hc := cos_pos_of_mem_Ioo ht
  rw [raw_polar hv]
  simp [U]
  nlinarith [mul_pos hr hc,mul_pos hs hc]

lemma V_norm (q : Label) (hq : z q.val < 1) :
    V q.val * conj (V q.val) = (k q.val : ℂ)^2 := by
  have h := q.property
  simp only [Fin.sum_univ_succ] at h
  change q.val 0^2 + (q.val 1^2 + (q.val 2^2 + (q.val 3^2 + 0))) = 1 at h
  rw [← Complex.ofReal_pow,k,sq_sqrt (by linarith)]
  apply Complex.ext <;> simp [V,z]
  · linear_combination h
  · poly_close

lemma wave_plus (a b : ℝ) : wave a * wave b = wave (a+b) :=
  (Level8.phase_add _ _).symm

lemma wave_re (a : ℝ) : (wave a).re = cos a := by
  simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma wave_im (a : ℝ) : (wave a).im = sin a := by
  simp [wave_eq, -Complex.ofReal_cos,-Complex.ofReal_sin]

lemma halves {P Q : ℂ} {a b : ℝ} (hv : Q * conj Q = 1)
    (h₁ : P * Q = wave a) (h₂ : P * conj Q = wave (-b))
    (hp : 0 < P.re) (ha : -(π/2) ≤ a ∧ a ≤ π/2) (hb : -(π/2) ≤ b ∧ b ≤ π/2) :
    P = wave ((a-b)/2) ∧ Q = wave ((a+b)/2) := by
  have he : P^2=wave ((a-b)/2)^2 := by
    rw [sq (wave _),wave_plus,show (a-b)/2 + (a-b)/2=a+-b by poly_close,← wave_plus,
      ← h₁,← h₂,mul_mul_mul_comm,hv,mul_one,sq]
  have hf : P = wave ((a-b)/2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
    · exact hh
    rw [hh,Complex.neg_re,wave_re] at hp
    have hn := Real.cos_nonneg_of_mem_Icc (x:=(a-b)/2)
      ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
    linarith
  refine ⟨hf, mul_left_cancel₀ (a:=P) ?_ ?_⟩
  · intro h
    rw [h,Complex.zero_re] at hp
    exact hp.false
  · rw [h₁,hf,wave_plus,show (a-b)/2+(a+b)/2=a by poly_close]

/- The meridian azimuth and the direction of the velocity. -/

lemma raw_bounds {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    0 < z (raw v t) ∧ z (raw v t) < 1 := by
  rw [raw_z (by rwa [abs_of_pos hv])]
  have hu := height_pos hv h1
  constructor
  · positivity
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hu.le (cos_le_one _))
      (by nlinarith [height_sq hv h1])

lemma raw_sq {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    let d := h (raw v t)
    0 < d ∧ d^2=1-(height v*cos (2*t))^2 := by
  obtain ⟨hs,hq⟩ := raw_bounds hv h1 hc
  have hu : 0 < 1-z (raw v t)^2 := by nlinarith
  dsimp only [h]
  rw [max_eq_left hs.le,sq_sqrt hu.le,← raw_z (by rwa [abs_of_pos hv] : |v|<1)]
  exact ⟨sqrt_pos.mpr hu,rfl⟩

lemma lon_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    lon (raw v t) = wave (az v (2*t)) := by
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  obtain ⟨hC,hS⟩ := phaseAngle_trig hv hd (height_sq hv h1) he
  rw [lon,raw_uv (by rwa [abs_of_pos hv] : |v|<1)]
  apply Complex.ext
  · rw [wave_re,az,hC,Complex.div_ofReal_re]
  · rw [wave_im,az,hS,Complex.div_ofReal_im]

lemma orient_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t)) :
    U (raw v t) * conj (V (raw v t)) / h (raw v t) =
      wave (-dir v (h (raw v t)) (2*t)) := by
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  obtain ⟨hC,hS⟩ := dir_trig hv h1 hd he
  rw [raw_dir (by rwa [abs_of_pos hv] : |v|<1)]
  apply Complex.ext
  · rw [wave_re,cos_neg,hC,Complex.div_ofReal_re]
  · rw [wave_im,sin_neg,hS,Complex.div_ofReal_im,← neg_div]

lemma raw_halves {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) :
    let x := raw v t
    let a := az v (2*t)
    let b := dir v (h x) (2*t)
    U x / g x = wave ((a-b)/2) ∧ V x / k x = wave ((a+b)/2) := by
  let x := raw v t
  have hv' : |v| < 1 := by rwa [abs_of_pos hv]
  obtain ⟨hs,hq⟩ := raw_bounds hv h1 hc
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  have hk : 0 < k x := sqrt_pos.mpr (by change 0 < 1-z (raw v t);linarith)
  have hg : 0 < g x := sqrt_pos.mpr (by change 0 < 1+z (raw v t);linarith)
  have hh : g x * k x = h x := by
    unfold x g k h
    rw [← Real.sqrt_mul (by linarith),max_eq_left hs.le,show (1+z (raw v t))*(1-z (raw v t))=
      1-z (raw v t)^2 by poly_close]
  apply halves
  · have hn : V x * conj (V x) = (k x : ℂ)^2 :=
      V_norm (Hopf.spin t (meridian v)) hq
    rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,hn,sq,div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') (Complex.ofReal_ne_zero.mpr hk.ne')
  · rw [div_mul_div_comm,← Complex.ofReal_mul,hh]
    exact lon_raw hv h1 hc
  · rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,← Complex.ofReal_mul,hh]
    exact orient_raw hv h1 hc
  · rw [Complex.div_ofReal_re]
    obtain ⟨h₁,h₂⟩ := north_range hl hr hc
    exact div_pos (raw_positive hv' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) hg
  · rw [az_eq hv h1 hd he hl hr hc]
    exact signed_bound (by unfold Longitude.argument; positivity)
  · exact signed_bound (by positivity)

/- The meridian azimuth and the direction of the velocity. -/

lemma mode_eq (n : ℕ) (σ v t : ℝ) (f : ℝ → ℂ) :
    let d := latitude (n+3) v (t * ratio (n+3))
    mode (n+3) σ v f (t * ratio (n+3)) =
      wave (σ * (((n+3:ℕ):ℝ) * signed (2*t) (arccos (Longitude.argument v d))) -
        dir v d (2*t) / 2) * f d := by
  have he : 2*(t * ratio (n+3))/ratio (n+3) = 2*t := by
    have hp := ratio_pos (n:=n+3) (by omega)
    field_simp
  dsimp only
  rw [mode,he]
  split <;> rename_i hh
  · simp only [signed,dir,if_pos hh,passageValue,Resonant.phase]
  · simp only [signed,dir,if_neg hh,Resonant.phase]
    congr 2
    poly_close

lemma latitude_raw {v : ℝ} (hv : 0 < v) (h1 : v < 1) (n : ℕ) (t : ℝ) :
    latitude (n+3) v (t * ratio (n+3)) = h (raw v t) := by
  have he : 2*(t*ratio (n+3))/ratio (n+3) = 2*t := by
    have hp := ratio_pos (n:=n+3) (by omega)
    field_simp
  have hv' : |v|<1 := by rwa [abs_of_pos hv]
  rw [latitude,north,he,h,raw_z hv',← height_sq hv h1,← mul_pow,
    mul_max_of_nonneg _ _ (height_pos hv h1).le,mul_zero]

lemma twisted_raw {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (n : ℕ) :
    let x := raw v t
    let a := az v (2*t)
    let b := dir v (h x) (2*t)
    let y := left (a/(2*order n)) x
    pos n y = wave ((n+3:ℕ)*a-b/2) ∧ neg n y = wave (-((n+3:ℕ)*a)-b/2) := by
  obtain ⟨hU,hV⟩ := raw_halves hv h1 hc hl hr
  have hp := order_pos n
  have he : (order n:ℝ)*(az v (2*t)/(2*order n))=az v (2*t)/2 := by field_simp
  have hw : wave (az v (2*t))^(n+2) = wave ((n+2:ℕ)*az v (2*t)) :=
    (Level8.phase_mul _ _).symm
  dsimp only
  rw [pos_left,neg_left,he,pos,neg,hU,hV,lon_raw hv h1 hc,hw,
    wave_plus,wave_plus,wave_plus,conj_wave,wave_plus]
  constructor <;> congr 1 <;> push_cast <;> poly_close

lemma northern_mode {v t : ℝ} (hv : 0 < v) (h1 : v < 1) (hc : 0 < cos (2*t))
    (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (n : ℕ) (f : ℝ → ℂ) :
    let x := raw v t
    let y := left (az v (2*t)/(2*order n)) x
    pos n y * f (h y) = mode (n+3) 1 v f (t*ratio (n+3)) ∧
    neg n y * f (h y) = mode (n+3) (-1) v f (t*ratio (n+3)) := by
  obtain ⟨hp,hn⟩ := twisted_raw hv h1 hc hl hr n
  obtain ⟨hd,he⟩ := raw_sq hv h1 hc
  simp only [mode_eq,latitude_raw hv h1,h_left,hp,hn,one_mul,neg_one_mul,
    ← az_eq hv h1 hd he hl hr hc,and_self]

/- The two spin phases agree with the chosen Abel data on the whole
   oscillation, including the clamped southern half and both turns. -/

variable {u ρ v t : ℝ} {n : ℕ} {p : Choice}

lemma passage_at (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side)
    (hv : u ≤ v) (h1 : v < 1) (hl : -π ≤ 2*t) (hr : 2*t ≤ π) (α : ℝ) :
    field P i (flow (u^2) (amplitude n) (t*ratio (n+3)) (L (α/2) (meridian v))).val =
      signal (n+3) P.f i v (order n/2*α) (t*ratio (n+3)) := by
  have h₀ := hu.trans_le hv
  have hv' : |v| < 1 := by rwa [abs_of_pos h₀]
  have hq : u^2 ≤ roundClairaut (meridian v) ^ 2 := by rw [meridian_level hv'];gcongr
  rw [flow_left (sq_pos_of_pos hu),at_clock hu _ _ _ hq,glide,meridian_drift hu hv' hv]
  let x := left (az v (2*t)/(2*order n)) (raw v t)
  change field P i (left (α/2) x) = _
  have he : (order n:ℝ)*(α/2) = order n/2*α := by poly_close
  by_cases hc : 0 < cos (2*t)
  · have hp : pos n x * P.f i true (h x) =
        mode (n+3) 1 v (P.f i true) (t*ratio (n+3)) :=
      (northern_mode h₀ h1 hc hl hr n _).1
    have hn : neg n x * P.f i false (h x) =
        mode (n+3) (-1) v (P.f i false) (t*ratio (n+3)) :=
      (northern_mode h₀ h1 hc hl hr n _).2
    rw [field,pos_left,neg_left,h_left,he,mul_assoc,mul_assoc _ (neg n x),hp,hn,signal]
  · have hz : z (raw v t) ≤ 0 := by
      rw [raw_z hv']
      exact mul_nonpos_of_nonneg_of_nonpos (height_pos h₀ h1).le (le_of_not_gt hc)
    have hs : z (left (α/2) x) ≤ 0 := by rw [z_left];unfold x;rw [z_left];exact hz
    have hf (e : Bool) : P.f i e 1 = 0 := by
      by_contra h
      have h' := P.support i e (subset_tsupport _ h)
      linarith [h'.2]
    rw [south hρ _ _ _ hs]
    simp [signal,mode_eq,latitude_raw h₀ h1,h,max_eq_right hz,hf]

theorem passage (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) : Passage P := by
  intro i v hv h1 α s
  have hv' : |v| < 1 := by rwa [abs_of_pos (hu.trans_le hv)]
  have hp := ratio_pos (n:=n+3) (by omega)
  have hc := Resonant.period_pos (n:=n+3) (by omega)
  let q := L (α/2) (meridian v)
  have hq : u^2 ≤ roundClairaut q ^ 2 := by
    change u^2 ≤ m (left (α/2) (meridian v).val)^2
    rw [m_left,show m (meridian v).val=v from meridian_level hv']
    gcongr
  have hf := period_field hu P i q hq
  rw [period_eq hu n q hq] at hf
  have hg := (P.average i v (order n/2*α) hv h1.le).periodic
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico hc s (-Resonant.period (n+3)/2)
  let s' := s-k • Resonant.period (n+3)
  have hl : -π ≤ 2*(s'/ratio (n+3)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    unfold s'
    unfold Resonant.period at *
    linarith
  have hr : 2*(s'/ratio (n+3)) ≤ π := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    unfold s'
    unfold Resonant.period at *
    linarith
  have he := passage_at hu hρ P i hv h1 hl hr α
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact (hf.sub_zsmul_eq k).symm.trans (he.trans (hg.sub_zsmul_eq k))
end Twisted.Schedule.Spin.BandJet

/- The two prescribed pole jets are realized by the same compatible tensor,
   at every even index. Hence no pole-matching hypothesis enters the result. -/
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Weighted Filter Topology

theorem certified_poles {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    {e : Y.Active} {T : Tensors} {n : ℕ} (hb : T.k n = e.band n) (hn : Even n) :
    Nonempty (EndJets (datum e T n) (poleChoice Y n) B) :=
  e.end_jets n T hb hn (BandJet.passage Y.hu Y.hρ (Y.x n).profile)

theorem even_frequently : ∃ᶠ n : ℕ in atTop, Even n := by
  rw [frequently_atTop]
  exact fun N => ⟨N+N,by omega,N,rfl⟩

variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop}
  {Y : Adaptive u ρ (R + ceilingLoss κ C) Q} {e : Y.Active} {T : Tensors}

end Twisted.Schedule.Spin.Adaptive.Active

set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

def Reads (n : ℕ) (t : ℝ) (ht : regular t) (q : Label)
    (L : Geo.Koszul.PointVec →ₗ[ℝ] PureTrace.V) :=
  ReadMatrix (P n (t,q.val)) (read ht q (metricField Y he hr n))
    (read ht q (firstField e n)) L

def Matches : Prop :=
  ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ v, Graph.Selected v →
    ∃ Z : ℕ × Label → Columns,
      Tendsto Z (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v)) ∧
      ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
        ∃ L, e.Reads he hr P z.1 t ht z.2 L ∧ follows L (Z z) v

theorem moving_samples (hr₀ : Tendsto r atTop (𝓝 0))
    (hm : e.Matches he hr P)
    (hs : ∀ n z, z ∈ regularLabels → ∀ v w, (P n z).B v w = (P n z).B w v)
    (hp : ∀ n, Probe.Regular (P n)) (t : ℝ) (ht : regular t) (q : Label) :
    ∃ f : ℕ × Label → Graph, (∀ z, (f z).p = P z.1 (t,z.2.val)) ∧
    ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label => (f z).poly v -
      Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
      (atTop ×ˢ 𝓝 q) (𝓝 0) := by
  have hz (z : ℕ × Label) : (t,z.2.val) ∈ regularLabels := ⟨ht,z.2.property⟩
  let f (z : ℕ × Label) : Graph :=
    ⟨P z.1 (t,z.2.val),hs z.1 _ (hz z),(hp z.1).pd _ (hz z)⟩
  refine ⟨f,fun _ => rfl,fun v hv => ?_⟩
  obtain ⟨Z,hZ,h⟩ := hm t ht q v hv
  apply sample_limit (r:=fun z => (f z).poly v) (background_limit Y he hr hr₀ ht q)
    (first_limit e ht q) hZ
  filter_upwards [h] with z hz'
  obtain ⟨L,hL,hc⟩ := hz'
  exact (ReadMatrix.coefficient (d:=input ht (metricField Y he hr) (firstField e) Z z) hL hc).symm

end Twisted.Schedule.Spin.Adaptive.Active

/-! It suffices to estimate a tail of the actual family. A fixed
earlier value of the label function is immaterial to all limits.
No geometric coframes or estimates are used at discarded indices. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

theorem Matches.congr {e : Y.Active} {P P' : ℕ → Probe.Domain → Probe}
    {he : ∀ n, 0 < ε n} {hr : ∀ n, 0 < r n} (h : e.Matches he hr P)
    (hP : P =ᶠ[atTop] P') : e.Matches he hr P' := by
  intro t ht q v hv
  obtain ⟨Z,hZ,hL⟩ := h t ht q v hv
  refine ⟨Z,hZ,?_⟩
  have hh : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  filter_upwards [hL,hh.eventually hP] with z hz hp
  obtain ⟨L,hl,hc⟩ := hz
  refine ⟨L,?_,hc⟩
  unfold Reads
  rw [← show P z.1 = P' z.1 from hp]
  exact hl

end Twisted.Schedule.Spin.Adaptive.Active

/-! Transition from T,-V,-E,X on the right to the inward collar frame
N,-E,V,X. The two label conventions have opposite flat bivectors. -/
namespace Twisted.Weighted.Probe
open ScaledBlocks LabelExtension Filter Topology

def turn : PureTrace.V →ₗ[ℝ] PureTrace.V where
  toFun u := ![-u 0,u 2,-u 1,u 3]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro r u; funext i; fin_cases i <;> simp

def undo : Vec →ₗ[ℝ] Vec where
  toFun u := ![u 4,-u 2,u 1,u 3,-u 0]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro r u; funext i; fin_cases i <;> simp

def move (u : Vec) : Vec := ![-u 4,u 2,-u 1,u 3,u 0]

theorem move_undo (u : Vec) : move (undo u) = u := by
  funext i
  fin_cases i <;> simp [move,undo]

theorem undo_move (u : Vec) : undo (move u) = u := by
  funext i
  fin_cases i <;> simp [move,undo]

theorem wedge_turn (u v : PureTrace.V) :
    transverse (wedge (turn u) (turn v)) = move (transverse (wedge u v)) ∧
    wedge (turn u) (turn v) 5 = - wedge u v 5 := by
  constructor
  · funext i
    fin_cases i <;> simp [wedge,transverse,turn,move,PureTrace.normalMinor,
      PureTrace.baseMinor] <;> poly_close
  · simp [wedge,turn]; poly_close

theorem turn_metric (u v : PureTrace.V) : PureTrace.dot (turn u) (turn v) = PureTrace.dot u v := by
  simp [PureTrace.dot,turn]
  ring

def idx : Six → Six := ![4,2,1,3,0,5]
def sign : Six → ℝ := ![-1,1,-1,1,1,-1]

def right (p : Probe) : Probe where
  B := (p.B.comp undo).compl₂ undo
  H := fun i j => sign i*sign j*p.H (idx i) (idx j)
  fixed := p.fixed

theorem right_B (p : Probe) (u v : Vec) : p.right.B u v = p.B (undo u) (undo v) := rfl

theorem right_row (p : Probe) (v : Vec) :
    mixedRow p.right.H v = -mixedRow p.H (undo v) := by
  simp [mixedRow_apply,Fin.sum_univ_succ,right,idx,sign,undo,Fin.castSucc]
  poly_close

theorem right_definite (p : Probe) (h : p.definite) : p.right.definite := by
  intro v hv
  apply h (undo v)
  intro he
  apply hv
  rw [← move_undo v,he]
  funext i
  fin_cases i <;> simp [move]

theorem right_value (p : Probe) (h : p.definite) (hs : ∀ u v, p.B u v = p.B v u) :
    p.right.value = p.value := by
  have hp := exact_value p h hs
  have hr := exact_value p.right (right_definite p h) (fun u v => hs (undo u) (undo v))
  apply le_antisymm
  · obtain ⟨v,hv,he⟩ := hp.1
    refine hr.2 ⟨-move v,show -v 3 = 0 by simp [hv],?_⟩
    rw [right_B,right_row,map_neg,undo_move,map_neg,map_neg,map_neg,
      LinearMap.neg_apply,neg_neg,neg_neg]
    exact he
  · obtain ⟨v,hv,he⟩ := hr.1
    refine hp.2 ⟨-undo v,show -v 3 = 0 by exact neg_eq_zero.mpr (show v 3 = 0 from hv),?_⟩
    rw [right_B,right_row] at he
    simp only [map_neg,LinearMap.neg_apply,neg_neg]
    exact he

theorem turn_signed (u v : PureTrace.V) (i : Six) :
    wedge (turn u) (turn v) i = sign i * wedge u v (idx i) := by
  fin_cases i <;> simp [idx,sign,turn,wedge,PureTrace.normalMinor,PureTrace.baseMinor] <;> poly_close

theorem idx_bijective : Function.Bijective idx :=
  Function.Involutive.bijective (show Function.Involutive idx from by
    intro i; fin_cases i <;> rfl)

theorem right_form (p : Probe) (u v : PureTrace.V) :
    Weighted.form p.right.H (wedge (turn u) (turn v)) = Weighted.form p.H (wedge u v) := by
  let e := Equiv.ofBijective idx idx_bijective
  have hs (i : Six) : sign i * sign i = 1 := by fin_cases i <;> norm_num [sign]
  unfold Weighted.form
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  rw [turn_signed,turn_signed]
  change sign i * sign j * p.H (idx i) (idx j) * _ * _ =
    p.H (idx i) (idx j) * wedge u v (idx i) * wedge u v (idx j)
  calc
    _ = (sign i*sign i)*(sign j*sign j)*
      (p.H (idx i) (idx j) * wedge u v (idx i) * wedge u v (idx j)) := by poly_close
    _ = _ := by rw [hs,hs,one_mul,one_mul]

theorem right_regular {P : Domain → Probe} (h : Regular P) : Regular (right ∘ P) where
  pd _ hz := right_definite _ (h.pd _ hz)
  matrix u v n := h.matrix (undo u) (undo v) n
  row i j n := contDiffOn_const.mul (h.row (idx i) (idx j) n)
  fixed n := h.fixed n

def side (i : Bool) (p : Probe) := if i then p.right else p

theorem side_reg {P : Domain → Probe} (h : Regular P) (i : Bool) : Regular (side i ∘ P) := by
  cases i
  · exact h
  · exact right_regular h

theorem side_val (p : Probe) (h : p.definite) (hs : ∀ u v, p.B u v = p.B v u)
    (i : Bool) : (side i p).value = p.value := by
  cases i
  · rfl
  · exact p.right_value h hs

theorem side_symm (p : Probe) (hs : ∀ u v, p.B u v = p.B v u)
    (i : Bool) (u v : Vec) : (side i p).B u v = (side i p).B v u := by
  cases i
  · exact hs u v
  · exact hs (undo u) (undo v)

theorem side_fixed (p : Probe) (i : Bool) : (side i p).fixed = p.fixed := by cases i <;> rfl

end Twisted.Weighted.Probe

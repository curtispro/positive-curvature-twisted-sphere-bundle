import FamPoleMeans

/- The tapered angle agrees with the physical normal shift. This avoids
   imposing the untapered rotation on pointwise zero-mean profiles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization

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
end

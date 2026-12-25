import FamPoleReverse

/- Both resonant orientations reduce to the passage formula along a
   single eastward meridian. Even indices form a cofinal sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization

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
    ring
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

end Twisted.Schedule.Spin.BandJet
end

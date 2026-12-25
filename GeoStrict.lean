import GeoCompare

/-! Strict positivity for the homogeneous form after the four-form adjustment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Geo
open PolarCalculation

def leading (t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  H * u^2 + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) * u +
    rad₁ t * η₁^2 + 2 * curv₁ t * η₁ * ξ₂ + ang₁ t * ξ₂^2 +
    rad₂ t * η₂^2 - 2 * curv₂ t * η₂ * ξ₁ + ang₂ t * ξ₁^2 +
    2 * curv₃ t * (ξ₁ * η₂ - ξ₂ * η₁)

private def quadratic (a d b x y : ℝ) : ℝ := a*x^2 - 2*d*x*y + b*y^2

private theorem quadratic_strict {a d b : ℝ} (ha : 0 < a) (hd : 0 < a*b-d^2)
    (x y : ℝ) :
    0 ≤ quadratic a d b x y ∧ (quadratic a d b x y = 0 → x = 0 ∧ y = 0) := by
  by_cases hy : y = 0
  · subst y
    simp only [quadratic,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,add_zero]
    refine ⟨mul_nonneg ha.le (sq_nonneg _), fun h => ⟨?_,trivial⟩⟩
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left ha.ne')
  have h : 0 < a * quadratic a d b x y := by
    rw [show a * quadratic a d b x y = (a*x-d*y)^2 + (a*b-d^2)*y^2 by
      unfold quadratic; ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  have hq := pos_of_mul_pos_right h ha.le
  exact ⟨hq.le,fun h0 => (hq.ne' h0).elim⟩

theorem leading_scale (t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ : ℝ) (hu : u ≠ 0) :
    leading t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ =
    graphJet t H e₁ e₂ g₁ g₂ (ξ₁/u) (ξ₂/u) (η₁/u) (η₂/u) * u^2 := by
  unfold leading graphJet
  field_simp


theorem leading_pos (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ c b : ℝ)
    (hc : c < graphMin t H e₁ e₂ g₁ g₂) (hb : 0 < b) (u ξ₁ ξ₂ η₁ η₂ k : ℝ)
    (hne : ¬(u = 0 ∧ ξ₁ = 0 ∧ ξ₂ = 0 ∧ η₁ = 0 ∧ η₂ = 0 ∧ k = 0)) :
    0 < leading t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ + b * k^2 - c * u^2 := by
  have hk := mul_nonneg hb.le (sq_nonneg k)
  by_cases hu : u = 0
  · subst u
    have h2 : 0 < rad₂ t := by
      rw [rad₂_eq ht]
      exact rad₁_pos (reflected_regular ht)
    have hd2 : 0 < rad₂ t * ang₂ t - (-off₂ t)^2 := by
      rw [neg_sq]
      exact det₂_pos ht
    have ha := quadratic_strict (rad₁_pos ht) (det₁_pos ht) η₁ ξ₂
    have hd := quadratic_strict h2 hd2 η₂ ξ₁
    rw [show leading t H e₁ e₂ g₁ g₂ 0 ξ₁ ξ₂ η₁ η₂ + b * k^2 - c * 0^2 =
      quadratic (rad₁ t) (off₁ t) (ang₁ t) η₁ ξ₂ +
      quadratic (rad₂ t) (-off₂ t) (ang₂ t) η₂ ξ₁ + b * k^2 by
        unfold leading quadratic off₁ off₂; ring]
    by_contra! hn
    obtain ⟨ha₁,ha₂⟩ := ha.2 (by linarith only [hn,ha.1,hd.1,hk])
    obtain ⟨hd₁,hd₂⟩ := hd.2 (by linarith only [hn,ha.1,hd.1,hk])
    have hk0 : b * k^2 = 0 := by linarith only [hn,ha.1,hd.1,hk]
    exact hne ⟨rfl,hd₂,ha₂,ha₁,hd₁,sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left hb.ne')⟩
  · rw [leading_scale t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ hu]
    have h := hc.trans_le ((graph_minimum t ht H e₁ e₂ g₁ g₂).1
      (ξ₁/u) (ξ₂/u) (η₁/u) (η₂/u))
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hu)).trans_le
      (le_add_of_nonneg_right hk))

end Twisted.Geo
end


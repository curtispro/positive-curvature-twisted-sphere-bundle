import FamCollar

/-! Strict positivity of the cyclic formula outside the active cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Twisted.FamCollar
open Filter Topology PolarCalculation
open ScaledBlocks hiding a b

def interiorBlocks (x : ℝ) : Blocks :=
  cyclic (f₁ x) (f₂ x) (rate₁ x) (rate₂ x) (rad₁ x) (rad₂ x)

variable {x ε r : ℝ}

theorem f_matches_near (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < x) :
    f (χ ε r) =ᶠ[𝓝 x] f₂ := by
  filter_upwards [Ioi_mem_nhds hrx,Iio_mem_nhds hx.2] with y hy hy'
  exact f_matches hε hr ⟨hr.trans hy,hy'⟩ hy.le

theorem interior_eq (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < x) :
    blocks ε r x = interiorBlocks x := by
  have he := f_matches_near hε hr hx hrx
  unfold blocks actual interiorBlocks rate rad rate₂ rad₂
  rw [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]

open Radial.Scaled in
private theorem third_aux {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    0 < (a y + (1 - b y))^2 - 4*(1 - b y) ∧ p₁ y * p₂ y < 0 := by
  have h₀ := hy.1
  have h₁ := sub_pos.mpr hy.2
  obtain ⟨hs,hF,hG,hP,_⟩ := pos hy
  constructor
  · have he : (a y + (1 - b y))^2 - 4*(1 - b y) = 12*y^4*(1-y)^4/(P y)^2 := by
      unfold a b
      field_simp
      unfold U V F G P s
      ring
    rw [he]
    positivity
  · have hp : 0 < p₁ y := by unfold p₁ p; positivity
    have hq : p₂ y < 0 := by
      rw [p₂,q,neg_mul,neg_mul,neg_div]
      exact neg_neg_of_pos (by positivity)
    exact mul_neg_of_pos_of_neg hp hq

theorem third_pos (hx : regular x) : 0 < (interiorBlocks x).A₃ := by
  obtain ⟨ha,hb⟩ := third_aux (Radial.Scaled.radial_interior hx)
  have h₁ := f₁_pos hx
  have h₂ := f₂_pos hx
  rw [interiorBlocks,rational_eq h₁ h₂]
  dsimp only [rational]
  rw [f₁_sq hx,f₂_sq hx,rate₁_eq hx,rate₂_eq hx]
  exact sub_pos.mpr (hb.trans (mul_pos ha (by positivity)))

private theorem form_positive {A B R : ℝ} (hr : 0 < R) (hd : 0 < R*A-B^2) (u v : ℝ) :
    0 ≤ form A B R u v ∧ (form A B R u v = 0 → u = 0 ∧ v = 0) := by
  by_cases h : v ≠ 0 ∨ u ≠ 0
  · have hh : 0 < form A B R u v := by
      rw [show form A B R u v = RoundBlocks.form R B A v u by
        unfold form RoundBlocks.form; ring]
      exact RoundBlocks.form_pos hr hd h
    exact ⟨hh.le,fun hz => (hh.ne' hz).elim⟩
  · push Not at h
    simp [form,h.1,h.2]

theorem interior_pos (hx : regular x) (ξ : Vec) (hξ : ξ ≠ 0) :
    0 < (interiorBlocks x).value ξ := by
  have he₁ : (interiorBlocks x).B₁ = -off₁ x := (neg_sub _ _).symm
  have he₂ : (interiorBlocks x).B₂ = -off₂ x := (neg_sub _ _).symm
  have hd₁ : 0 < (interiorBlocks x).R₁ * (interiorBlocks x).A₁ - (interiorBlocks x).B₁^2 := by
    rw [he₁,neg_sq]
    exact det₁_pos hx
  have hd₂ : 0 < (interiorBlocks x).R₂ * (interiorBlocks x).A₂ - (interiorBlocks x).B₂^2 := by
    rw [he₂,neg_sq]
    exact det₂_pos hx
  have hr₂ : 0 < (interiorBlocks x).R₂ := by
    change 0 < rad₂ x
    rw [rad₂_eq hx]
    exact rad₁_pos (reflected_regular hx)
  obtain ⟨h₁,z₁⟩ := form_positive (show 0 < (interiorBlocks x).R₁ from rad₁_pos hx) hd₁ (ξ 1) (ξ 0)
  obtain ⟨h₂,z₂⟩ := form_positive hr₂ hd₂ (ξ 2) (ξ 4)
  have h₃ := mul_nonneg (third_pos hx).le (sq_nonneg (ξ 3))
  unfold Blocks.value
  by_contra! h
  obtain ⟨b,a⟩ := z₁ (by linarith only [h,h₁,h₂,h₃])
  obtain ⟨c,e⟩ := z₂ (by linarith only [h,h₁,h₂,h₃])
  have d : ξ 3 = 0 := by
    by_contra hd
    linarith only [h,h₁,h₂,mul_pos (third_pos hx) (sq_pos_of_ne_zero hd)]
  apply hξ
  funext i
  fin_cases i <;> simp [a,b,c,d,e]

/-- The inward-coordinate model works for every regular radius whenever
the cutoff width is small enough, a threshold uniform in ε. -/
theorem punctured_pos :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < Real.pi / 2 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r, 0 < r → r ≤ ρ →
      ∀ x, regular x → ∀ ξ : Vec, ξ ≠ 0 → 0 < (blocks ε r x).value ξ := by
  obtain ⟨ε₀,ρ,h₀,hρ,h₁,h⟩ := uniform_expansion
  refine ⟨ε₀,ρ,h₀,hρ,by linarith [Real.pi_gt_three],?_⟩
  intro ε hε hε' r hr hr' x hx ξ hξ
  rcases le_or_gt x ρ with hxr | hxr
  · have hb := h ε hε hε' r hr x hx.1 hxr
    have hw := hb.cutoff.weight_pos (χ_pos ε r hx.1)
    exact lt_of_lt_of_le (mul_pos (by norm_num) (mass_pos hx.1 hw hξ))
      (hb.coercive hx.1 le_rfl ξ)
  · rw [interior_eq hε hr hx (hr'.trans_lt hxr)]
    exact interior_pos hx ξ hξ

end Twisted.FamCollar
end

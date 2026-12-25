import FamCollarInterior

/-! A single pair of radial profiles with both ends flattened, in the
same orientation on the full regular interval. All rate and radial
curvature arguments of the cyclic formula use ordinary derivatives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Twisted.FamCollar
open Filter Topology PolarCalculation ScaledBlocks
open scoped ContDiff
open RadialBlock (collar deficit)
variable {x ε r : ℝ}

def left (ε r x : ℝ) := f (χ ε r) (reflected x)
def right (ε r : ℝ) := f (χ ε r)
def full (ε r x : ℝ) : Blocks :=
  let u := left ε r
  let v := right ε r
  cyclic (u x) (v x) (deriv u x / u x) (deriv v x / v x)
    (-deriv (deriv u) x / u x) (-deriv (deriv v) x / v x)

theorem positive_square (ε r : ℝ) (hx : regular x) : 0 < collar (χ ε r) x := by
  have h : χ ε r x ≤ 1 := by
    rw [χ,Profile.extend_pos _ _ _ hx.1,Background.flatten,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Profile.psi_admissible.nonneg _)
  have ha := sq_pos_of_pos (f₂_pos hx)
  rw [f₂_orbit hx] at ha
  exact lt_of_lt_of_le ha (sub_le_sub_left
    (mul_le_of_le_one_right (RadialBlock.deficit_bound hx.1.le).1 h) 1)

theorem smooth_square (hε : 0 < ε) (hr : 0 < r) : ContDiff ℝ ∞ (collar (χ ε r)) := by
  have hd : ContDiff ℝ ∞ deficit := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rw [show deficit = fun y => y^4 * Δ y from funext deficit_factor]
    exact (contDiffAt_id.pow 4).mul (Δ_analytic x).contDiffAt
  exact contDiff_const.sub (hd.mul (χ_smooth hε hr))

theorem lengths (hε : 0 < ε) (hr : 0 < r) (hx : regular x) :
    0 < left ε r x ∧ 0 < right ε r x ∧
    ContDiffAt ℝ ∞ (left ε r) x ∧ ContDiffAt ℝ ∞ (right ε r) x := by
  have hs (y : ℝ) (hy : regular y) : ContDiffAt ℝ ∞ (right ε r) y :=
    (smooth_square hε hr).contDiffAt.sqrt (positive_square _ _ hy).ne'
  exact ⟨f_pos (positive_square _ _ (reflected_regular hx)),f_pos (positive_square _ _ hx),
    (hs _ (reflected_regular hx)).comp x (contDiffAt_const.sub contDiffAt_id),hs _ hx⟩

theorem left_matches (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < reflected x) :
    left ε r =ᶠ[𝓝 x] f₁ := by
  have hc : ContinuousAt reflected x := continuousAt_const.sub continuousAt_id
  filter_upwards [hc.eventually (f_matches_near hε hr (reflected_regular hx) hrx)] with y hy
  change left ε r y = f₂ (reflected y) at hy
  simpa only [f₂,reflect_twice] using hy

theorem full_left (hε : 0 < ε) (hr : 0 < r) (hx : regular x) (hrx : r < reflected x) :
    full ε r x = blocks ε r x := by
  have he := left_matches hε hr hx hrx
  dsimp only [full]
  rw [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
  rfl

def flip (ξ : Vec) : Vec := ![-ξ 4,ξ 2,ξ 1,ξ 3,-ξ 0]

@[simp] theorem flip_flip (ξ : Vec) : flip (flip ξ) = ξ := by
  funext i
  fin_cases i <;> simp [flip]

theorem flip_ne {ξ : Vec} (hξ : ξ ≠ 0) : flip ξ ≠ 0 := by
  intro h
  have h₀ : flip 0 = 0 := by funext i; fin_cases i <;> simp [flip]
  exact hξ (by rw [← flip_flip ξ,h,h₀])

theorem cyclic_reverse (u v p q a b : ℝ) (ξ : Vec) :
    (cyclic v u (-q) (-p) b a).value ξ = (cyclic u v p q a b).value (flip ξ) := by
  simp [cyclic,Blocks.value,form,flip,show v*u = u*v by ring]
  ring

private theorem reverse_first (g : ℝ → ℝ) :
    deriv (fun y => g (reflected y)) = fun y => -deriv g (reflected y) :=
  funext (deriv_comp_const_sub g Real.pi)

private theorem reverse_second (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y => g (reflected y))) x = deriv (deriv g) (reflected x) := by
  rw [reverse_first]
  simp only [← zero_sub]
  rw [deriv_const_sub,reverse_first,neg_neg]

theorem full_reflection (ε r x : ℝ) (ξ : Vec) :
    (full ε r x).value ξ = (full ε r (reflected x)).value (flip ξ) := by
  have he (y : ℝ) : deriv (left ε r) y = -deriv (right ε r) (reflected y) :=
    congrFun (reverse_first (right ε r)) y
  have hs (y : ℝ) : deriv (deriv (left ε r)) y = deriv (deriv (right ε r)) (reflected y) :=
    reverse_second (right ε r) y
  have hl (y : ℝ) : left ε r y = right ε r (reflected y) := rfl
  dsimp only [full]
  rw [hs,hs,he,he,hl,hl,reflect_twice]
  simp only [neg_div]
  rw [← cyclic_reverse,neg_neg]

/-- Positive definite on the five-dimensional complement for the explicit
two-ended reference profiles, at every regular point. This is a theorem
about the cyclic curvature formula. -/
theorem global_reference :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < Real.pi / 2 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ r, 0 < r → r ≤ ρ →
      ∀ x, regular x →
        0 < left ε r x ∧ 0 < right ε r x ∧
        ContDiffAt ℝ ∞ (left ε r) x ∧ ContDiffAt ℝ ∞ (right ε r) x ∧
        ∀ ξ : Vec, ξ ≠ 0 → 0 < (full ε r x).value ξ := by
  obtain ⟨ε₀,ρ,h₀,hρ,hπ,h⟩ := punctured_pos
  refine ⟨ε₀,ρ,h₀,hρ,hπ,?_⟩
  intro ε hε hε' r hr hr' x hx
  obtain ⟨hl,hv,hls,hvs⟩ := lengths hε hr hx
  refine ⟨hl,hv,hls,hvs,?_⟩
  intro ξ hξ
  have hb := h ε hε hε' r hr hr'
  rcases le_total x (Real.pi / 2) with hx' | hx'
  · rw [full_left hε hr hx (by unfold reflected; linarith)]
    exact hb x hx ξ hξ
  · rw [full_reflection,full_left hε hr (reflected_regular hx) (by rw [reflect_twice]; linarith)]
    exact hb _ (reflected_regular hx) _ (flip_ne hξ)

end Twisted.FamCollar
end



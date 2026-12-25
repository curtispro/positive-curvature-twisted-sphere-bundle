import FamBridge

/-! The limiting graph polynomial in the five transverse coordinates.
Only four coordinates are free at first order on the Grassmannian.
The unused fifth coefficient may be any strictly positive number. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace Twisted.Weighted.Probe
open ScaledBlocks Geo PolarCalculation

def pair (i j : Fin 5) : Quadratic where
  toFun v := v i • (LinearMap.proj j : Vec →ₗ[ℝ] ℝ)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [mul_smul]

def polar (t b : ℝ) : Quadratic :=
  rad₁ t • pair 0 0 + ang₁ t • pair 1 1 - off₁ t • (pair 0 1 + pair 1 0) +
  rad₂ t • pair 4 4 + ang₂ t • pair 2 2 - off₂ t • (pair 4 2 + pair 2 4) +
  b • pair 3 3

theorem polar_apply (t b : ℝ) (x y : Vec) :
    polar t b x y =
      rad₁ t*(x 0*y 0) + ang₁ t*(x 1*y 1) - off₁ t*(x 0*y 1+x 1*y 0) +
      rad₂ t*(x 4*y 4) + ang₂ t*(x 2*y 2) - off₂ t*(x 4*y 2+x 2*y 4) +
      b*(x 3*y 3) := by simp [polar,pair,mul_add]

theorem polar_symm (t b : ℝ) (x y : Vec) : polar t b x y = polar t b y x := by
  rw [polar_apply,polar_apply]; ring

theorem polar_pd {t b : ℝ} (ht : regular t) (hb : 0 < b) (v : Vec) (hv : v ≠ 0) :
    0 < polar t b v v := by
  have h := leading_pos t ht 0 0 0 0 0 (graphMin t 0 0 0 0 0 - 1) b
    (sub_lt_self _ one_pos) hb 0 (-v 2) (v 1) (v 0) (v 4) (v 3) (by
      rintro ⟨_,h₂,h₁,h₀,h₄,h₃⟩
      apply hv
      have h₂' := neg_eq_zero.mp h₂
      funext i
      fin_cases i <;> simp [h₀,h₁,h₂',h₃,h₄])
  rw [polar_apply,off₁,off₂]
  unfold leading at h
  linarith only [h]

def entries (e₁ e₂ g₁ g₂ : ℝ) : Six → Six → ℝ :=
  let l : Six → ℝ := ![-e₁,g₂,-g₁,0,-e₂,0]
  fun i j => if i = 5 then l j else if j = 5 then l i else 0

def reference (t b k e₁ e₂ g₁ g₂ : ℝ) : Probe :=
  ⟨polar t b,entries e₁ e₂ g₁ g₂,k⟩

theorem eval_reference (t b k e₁ e₂ g₁ g₂ : ℝ) (v : Vec) (hv : v 3 = 0) :
    k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v =
      graphJet t k e₁ e₂ g₁ g₂ (-v 2) (v 1) (v 0) (v 4) := by
  simp [polar_apply,mixedRow_apply,Fin.sum_univ_succ,entries,hv,off₁,off₂,graphJet]
  ring


theorem reference_value {t b : ℝ} (ht : regular t) (hb : 0 < b) (k e₁ e₂ g₁ g₂ : ℝ) :
    (reference t b k e₁ e₂ g₁ g₂).value = graphMin t k e₁ e₂ g₁ g₂ := by
  have hl := (reference t b k e₁ e₂ g₁ g₂).exact_value (polar_pd ht hb) (polar_symm t b)
  obtain ⟨lower,ξ₁,ξ₂,η₁,η₂,he⟩ := graph_minimum t ht k e₁ e₂ g₁ g₂
  apply le_antisymm
  · let v : Vec := ![η₁,ξ₂,-ξ₁,0,η₂]
    apply hl.2
    refine ⟨v,rfl,?_⟩
    change _ = k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v
    rw [eval_reference _ _ _ _ _ _ _ _ (by rfl)]
    simpa [v] using he.symm
  · obtain ⟨v,hv,he'⟩ := hl.1
    rw [he']
    change _ ≤ k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v
    rw [eval_reference _ _ _ _ _ _ _ _ hv]
    exact lower _ _ _ _

def actualReference (δ b : ℝ) {t : ℝ} (ht : regular t) (q : Label) : Probe :=
  reference t b (areaTerm ht q (physical δ)) (E1 ht q (physical δ))
    (E2 ht q (physical δ)) (G1 ht q (physical δ)) (G2 ht q (physical δ))

theorem actual_minimum {b t : ℝ} (δ : ℝ) (hb : 0 < b) (ht : regular t) (q : Label) :
    (actualReference δ b ht q).value = geometricQ δ t q := by
  rw [geometricQ_eq,coefficient_eq,geomQ_eq δ ht]
  exact reference_value ht hb _ _ _ _ _

end Twisted.Weighted.Probe
end

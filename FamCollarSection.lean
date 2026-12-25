import FamCollarCurvature
import GeoConclusion

/-! Exact sectional-curvature minimum of the flattened reference on
the open cylinder. The curvature used here is Geo.riemann, evaluated
with directional derivatives of the raised connection coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.FamCollar
open Geo Geo.Koszul
variable {t ε r : ℝ} (ht : regular t) (q : Label)

theorem metric_symmetric (u v : Radius) : ∀ i j, metric u v i j = metric u v j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sectional_formula (hε : 0 < ε) (hr : 0 < r) (x y : Idx → ℝ) :
    wedgeSquare x y (riemann ht q (diagonal hε hr)) =
      (full ε r t).value (transverse (left ε r t) (right ε r t) (minors x y)) := by
  rw [diagonal,riemann_eq _ _ _ (metric_symmetric _ _) (metric_posDef _ _ _ _),
    wedgeSquare_eq,curvature_formula,plucker x y,mul_zero,add_zero]
  rfl

theorem transverse_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : Idx → ℝ}
    (hxy : minors x y ≠ 0) :
    transverse a b (minors x y) = 0 ↔ x 2 = 0 ∧ x 3 = 0 ∧ y 2 = 0 ∧ y 3 = 0 := by
  constructor
  · intro h
    have hz (i : Fin 5) := congrFun h i
    have h₁ : minor x y 0 2 = 0 := (mul_eq_zero.mp (hz 0)).resolve_left ha.ne'
    have h₂ : minor x y 0 3 = 0 := (mul_eq_zero.mp (hz 4)).resolve_left hb.ne'
    have h₃ : minor x y 2 1 = 0 := (mul_eq_zero.mp (hz 2)).resolve_left (neg_ne_zero.mpr ha.ne')
    have h₄ : minor x y 3 1 = 0 := (mul_eq_zero.mp (hz 1)).resolve_left hb.ne'
    have h₅ : minor x y 2 3 = 0 := (mul_eq_zero.mp (hz 3)).resolve_left (mul_pos ha hb).ne'
    have hd : minor x y 0 1 ≠ 0 := by
      intro he
      apply hxy
      funext i
      fin_cases i <;> simp [minors,he,h₁,h₂,h₃,h₄,h₅]
    have aux (i : Idx) (hp : minor x y 0 i = 0) (hq : minor x y i 1 = 0) :
        x i = 0 ∧ y i = 0 := by
      constructor <;> apply mul_left_cancel₀ hd <;> unfold minor at *
      · linear_combination x 1 * hp + x 0 * hq
      · linear_combination y 1 * hp + y 0 * hq
    exact ⟨(aux 2 h₁ h₃).1,(aux 3 h₂ h₄).1,(aux 2 h₁ h₃).2,(aux 3 h₂ h₄).2⟩
  · rintro ⟨hx,hu,hy,hv⟩
    funext i
    fin_cases i <;> simp [transverse,minors,minor,hx,hu,hy,hv]

def sec (g : Form) (x y : Idx → ℝ) :=
  wedgeSquare x y (riemann ht q g) / area ht q g x y

theorem sectional_criterion (hε : 0 < ε) (hr : 0 < r)
    (hpos : ∀ ξ : ScaledBlocks.Vec, ξ ≠ 0 → 0 < (full ε r t).value ξ)
    (x y : Idx → ℝ) (hxy : minors x y ≠ 0) :
    0 ≤ sec ht q (diagonal hε hr) x y ∧
    (sec ht q (diagonal hε hr) x y = 0 ↔ x 2 = 0 ∧ x 3 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
  have hp := lengths hε hr ht
  have ha := (area_pos_iff ht q (diagonal hε hr) (metric_posDef _ _ _ _) x y).mpr hxy
  rw [sec,sectional_formula,← transverse_iff hp.1 hp.2.1 hxy]
  by_cases h : transverse (left ε r t) (right ε r t) (minors x y) = 0
  · simp [h,ScaledBlocks.Blocks.value,ScaledBlocks.form]
  · have hs := div_pos (hpos _ h) ha
    exact ⟨hs.le,iff_of_false hs.ne' h⟩

/-- On every regular orbit the minimum of sectional curvature equals
zero and occurs precisely on span(T,K). -/
theorem flat_locus :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < Real.pi / 2 ∧
      ∀ ε, ∀ hε : 0 < ε, ε ≤ ε₀ → ∀ r, ∀ hr : 0 < r, r ≤ ρ →
      ∀ t, ∀ ht : regular t, ∀ q : Label,
        let g := diagonal hε hr
        (atMat ht q g).PosDef ∧
        (∀ C, IsLeviCivita ht q g C ↔ C = raised ht q g) ∧
        IsLeast (sectionalValues ht q g) 0 ∧
        ∀ x y, minors x y ≠ 0 →
          (sec ht q g x y = 0 ↔ x 2 = 0 ∧ x 3 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
  obtain ⟨ε₀,ρ,h₀,hρ,hπ,h⟩ := global_reference
  refine ⟨ε₀,ρ,h₀,hρ,hπ,?_⟩
  intro ε hε hε' r hr hr' t ht q
  let g := diagonal hε hr
  have hp : (atMat ht q g).PosDef := metric_posDef _ _ _ _
  have hc := raised_leviCivita ht q (show ∀ i j, g i j = g j i from metric_symmetric _ _)
    hp.det_pos.ne'
  have hs := sectional_criterion ht q hε hr (h ε hε hε' r hr hr' t ht).2.2.2.2
  refine ⟨hp,fun C => ⟨fun hC => leviCivita_unique ht q hp.det_pos.ne' hC hc,
    fun e => e.symm ▸ hc⟩,⟨?_,?_⟩,fun x y hxy => (hs x y hxy).2⟩
  · let x : Idx → ℝ := ![1,0,0,0]
    let y : Idx → ℝ := ![0,1,0,0]
    have hxy : minors x y ≠ 0 := by
      intro he
      simpa [minors,minor,x,y] using congrFun he 0
    exact ⟨x,y,hxy,((hs x y hxy).2.mpr ⟨rfl,rfl,rfl,rfl⟩).symm⟩
  · rintro _ ⟨x,y,hxy,rfl⟩
    exact (hs x y hxy).1

end Twisted.FamCollar
end



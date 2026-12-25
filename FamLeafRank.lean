import FamLeafAxes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
open scoped ContDiff
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)


theorem independence (a p : ℝ) (q : Label) (r s u : ℝ)
    (h : r • field a p q.val + (s • End8.generatorI q.val + u • Gauge9.generatorJ q.val) = 0) :
    r = 0 ∧ s = 0 ∧ u = 0 := by
  let b := End8.generatorI q.val
  let d := Gauge9.generatorJ q.val
  let l := Hopf.generator q.val
  have hb : b ⬝ᵥ l = 0 := by simp [b,l,dotProduct,Fin.sum_univ_succ];ring
  have hd : d ⬝ᵥ l = 0 := by simp [d,l,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ];ring
  have he : b ⬝ᵥ d = 0 := by simp [b,d,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ];ring
  have h₁ : b ⬝ᵥ b = 1 := by
    refine Eq.trans ?_ q.property
    simp [b,dotProduct,Fin.sum_univ_succ]
    ring
  have h₂ : d ⬝ᵥ d = 1 := by
    refine Eq.trans ?_ q.property
    simp [d,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ]
    ring
  change r • field a p q.val + (s • b + u • d) = 0 at h
  have hh := congrArg (fun z => z ⬝ᵥ l) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hb,hd,mul_zero,add_zero,
    zero_dotProduct] at hh
  have hr := (mul_eq_zero.mp hh).resolve_right (dot_K_pos a p q).ne'
  subst r
  simp only [zero_smul,zero_add] at h
  have hu := congrArg (fun z => z ⬝ᵥ d) h
  have hs := congrArg (fun z => z ⬝ᵥ b) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,he,h₁,h₂,dotProduct_comm d b,
    mul_zero,add_zero,zero_add,mul_one,zero_dotProduct] at hs hu
  exact ⟨rfl,hs,hu⟩

include ha in
theorem injective (p t : ℝ) (q : Label) :
    Function.Injective (fderiv ℝ (coord a p t q) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [← sum_basis x, map_sum] at hx
  have hh : (∑ i : I4, fderiv ℝ (coord a p t q) 0 (x i • e i)) =
      (x 0, x 1 • field a p q.val + (x 2 • End8.generatorI q.val + x 3 • Gauge9.generatorJ q.val)) := by
    simp only [I4,Fin.sum_univ_succ,map_smul,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    let B := fderiv ℝ (coord a p t q) 0
    change x 0 • B (e 0) + (x 1 • B (e 1) + (x 2 • B (e 2) + x 3 • B (e 3))) = _
    unfold B
    rw [dt ha,dx ha,label_zero,
      trans_zero ha p t q 2 (by decide), trans_zero ha p t q 3 (by decide)]
    simp [vec]
  rw [hh] at hx
  obtain ⟨ha₀,h'⟩ := Prod.mk.inj hx
  obtain ⟨hb,hc,hd⟩ := independence a p q _ _ _ h'
  funext i
  fin_cases i <;> first | exact ha₀ | exact hb | exact hc | exact hd

include ha hf hi in
theorem Valid.full (h : Valid A c a p t q 0) : Function.Surjective (fderiv ℝ F 0) := by
  change Function.Surjective (fderiv ℝ F 0).toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro x y e
  apply injective ha p t q
  rw [← h.velocity ha hf hi,← h.velocity ha hf hi]
  exact congrArg (fderiv ℝ (inverseMap A c) (F 0)) e

end Twisted.LeafChart
end

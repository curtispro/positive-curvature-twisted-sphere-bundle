import FamCoreBackScale
/- Reduction to the usual connection metric without a singular angular form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


lemma gram (q u : X) (a b c d : ℝ) (hq : σ₀ q q=1) (hu : σ₀ q u=0) :
    let z := a • q + b • generatorI q
    let v := (c • q + a • u) + (d • generatorI q + b • generatorI u)
    σ₀ z v = a*c+b*d ∧
    σ₁ z v = a*d-b*c+(a^2+b^2)*σ₁ q u ∧
    σ₀ v v = c^2+d^2+2*(a*d-b*c)*σ₁ q u+(a^2+b^2)*σ₀ u u := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (simp [σ₀,generatorI];ring)) (a*c+b*d)*hq+(a^2+b^2)*hu
  · linear_combination (norm := (simp [σ₁,σ₀,generatorI];ring)) (a*d-b*c)*hq
  · linear_combination (norm := (simp [σ₁,σ₀,generatorI];ring)) (c^2+d^2)*hq+2*(c*a+d*b)*hu

def round (c : Chart) (x v : X) := (v 0^2+v 1^2)/Core.D c x^4

lemma tangent (c : Chart) (x v : X) : σ₀ (Core.sectionValue c x) (qvel c x v)=0 := by
  simpa only [zero_smul,add_zero] using σ₀_tangent (along (Core.section_smooth c) x v)
    (Eventually.of_forall fun t => σ₀_unit (Core.sectionLabel c _))

lemma qvel_length (c : Chart) (x v : X) :
    σ₀ (qvel c x v) (qvel c x v) = omega c x v ^2+round c x v := by
  have hd := σ_norm (Core.sectionValue c x) (qvel c x v)
  rw [tangent,show σ₀ (Core.sectionValue c x) (Core.sectionValue c x)=1 from
    σ₀_unit (Core.sectionLabel c x)] at hd
  rw [round,←horizontal_norm,omega]
  simp [Core.horizontal,Core.tangent,qvel,dotProduct,Fin.sum_univ_succ] at hd ⊢
  linarith

lemma spin_data (c : Chart) (x v : X) :
    let d := fderiv ℝ (B c) x v
    let f := lam c x^2
    let l := radial c x v
    let A := omega c x v
    let s := orient c
    σ₀ (B c x) d = f * (innerF x v + l * norm2 x) ∧
    iB c v x = f * (s*areaF x v + norm2 x*A) ∧
    σ₀ d d = f * (norm2 v + 2*(l*innerF x v+s*A*areaF x v)
      + norm2 x*(l^2+A^2+round c x v)) := by
  let L := lam c x
  let l := radial c x v
  let s := orient c
  have hh : slope c x v = L*l := by
    unfold L l radial
    have := lam_pos c x
    field_simp
  have h := gram (Core.sectionValue c x) (qvel c x v)
    (L*x 2) (L*(s*x 3)) ((L*l)*x 2 + L*v 2) ((L*l)*(s*x 3)+L*(s*v 3))
    (σ₀_unit (Core.sectionLabel c x)) (tangent c x v)
  dsimp only at h ⊢
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [qvel_length] at h₃
  have ho : s^2=1 := orient_sq c
  rw [iB,dB,hh,b_repr]
  rw [h₁,h₂,h₃]
  unfold innerF norm2 areaF omega
  refine ⟨?_,?_,?_⟩
  · linear_combination L^2*x 3*(l*x 3+v 3)*ho
  · linear_combination L^2*x 3^2*σ₁ (Core.sectionValue c x) (qvel c x v)*ho
  · linear_combination L^2*((l*x 3+v 3)^2+x 3^2*(σ₁ (Core.sectionValue c x) (qvel c x v) ^2+round c x v))*ho

end Twisted.Metric10.CoreBack
end

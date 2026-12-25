import FamPoleClock
/- The meridian azimuth and the direction of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 Filter Topology Real Resonant BandRealization Background
open scoped ComplexConjugate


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

end Twisted.Schedule.Spin.BandJet
end

import FamPolarRowsBase
import FamEndFrameAtlas
/- In either inward frame the two normal axes are precisely the affine
vertical tangent space, without approximating the angular gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open EndFrame (frame coords radial coform_at)
open TiltBound (depth)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

lemma vertical_tangent (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    Core.tangent (labelValue c x) (fderiv ℝ (ambientCoords c) x v).2 = 0 ↔
      v 0 = 0 ∧ v 1 = 0 := by
  let q := labelValue c x
  let w := (fderiv ℝ (ambientCoords c) x v).2
  have he : σ₃ q w^2 + σ₂ q w^2 = (v 0 ^2+v 1 ^2)/Core.D c x^4 :=
    RoundAtlas.base_length c hw v
  have hp := pow_ne_zero 4 (Core.D_pos c x).ne'
  constructor
  · intro h
    have h₃ : σ₃ q w = 0 := congrFun h 0
    have h₂ : σ₂ q w = 0 := congrFun h 1
    rw [h₃,h₂,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    have hl := (div_eq_zero_iff.mp he.symm).resolve_right hp
    constructor <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  rintro ⟨h₀,h₁⟩
  simp only [h₀,h₁,zero_pow (by decide : 2 ≠ 0),zero_add,zero_div] at he
  have h₃ : σ₃ q w = 0 := by nlinarith [sq_nonneg (σ₂ q w)]
  have h₂ : σ₂ q w = 0 := by nlinarith [sq_nonneg (σ₃ q w)]
  change Core.tangent q w = 0
  funext i;fin_cases i <;> simp [Core.tangent,h₃,h₂]

lemma vert_iff (hi : SmoothInverse A) (ht : Ends A G) (hg : Strict G)
    (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient G (t,q.val)) (ε b : ℝ)
    (hw : Atlas.w x ≠ 0) (hd : chartDepth c x < 1/2) (v : X) :
    (frame c.2 (axes G A ε b c x v) 2 = 0 ∧ frame c.2 (axes G A ε b c x v) 3 = 0) ↔
      v 0 = 0 ∧ v 1 = 0 := by
  let z := fderiv ℝ (inverseMap A c) x v
  obtain ⟨s,hs,hv,_,hl,hp⟩ := end_path hi ht c hw hd v
  let q := Q G c.2 (s 0)
  let w := dQ G c.2 (s 0) z.2
  have hh : depth c.2 (time c x) = chartDepth c x := (chartDepth_eq c hw).symm
  have hf : frame c.2 (axes G A ε b c x v) =
      coords a p ε b (chartDepth c x) (l G c.2) q (radial c.2 z.1) w := by
    simp only [axes,if_neg hw,regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      inverseMap_eq A c hw,← hs]
    rw [← hh]
    exact coform_at hg ε b (time_regular c hw) c.2 (by linarith)
      (s:=s) (v:=z) hv (ho _ _)
  have hu := (push_forms ht c.2 hv).1
  rw [hp,hl] at hu
  let Y := label c x hw
  let V := Core.tangent Y.val (fderiv ℝ (ambientCoords c) x v).2
  let θ := -(2*shift G c.2 (s 0))
  have hh' : warp a p Y.val V = Pole.rotate θ ![alpha a p q.val w,beta a p q.val w] := hu
  have hn := (Real.sqrt_pos.mpr (coeff_pos ε b (depth_reg c hw))).ne'
  rw [hf,← vertical_tangent c hw v]
  change (Real.sqrt (coeff ε b (chartDepth c x))*beta a p q.val w = 0 ∧
      alpha a p q.val w = 0) ↔ V=0
  rw [mul_eq_zero,or_iff_right hn]
  constructor
  · rintro ⟨hβ,hα⟩
    apply warped_inj a p Y
    rw [hh',hβ,hα]
    ext i;fin_cases i <;> simp [Pole.rotate]
  intro hz
  have he := congrArg (Pole.rotate (-θ)) hh'.symm
  rw [Pole.rotate_add,neg_add_cancel,Pole.rotate_zero,hz] at he
  have hz' : Pole.rotate (-θ) (warp a p Y.val 0) = 0 := by
    ext i;fin_cases i <;> simp [Pole.rotate,warp]
  rw [hz'] at he
  exact ⟨congrFun he 1,congrFun he 0⟩

end Twisted.Metric10.PolarRows
end

import GeoKoszulGamma
import GeoKoszulExtra

/-!
# Background curvature in the nonunit frame

The wedge of first-order tilts is expanded in 02, 03, 21, 31. Its normal
term contributes also through 01 paired with 23. Both orders are evaluated
directly from the Koszul formula, keeping the signs of the ordered wedges.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem second_weight {u : R} {f : ℝ → ℝ} (hf : SmoothTime f)
    (he : ∀ r (hr : regular r), atR hr q (D u) = 2*f r*deriv f r) :
    atR ht q (D (D u)) = 2*f t*deriv (deriv f) t + 2*(deriv f t)^2 := by
  obtain ⟨g,hg,eg⟩ := exists_liftR (D u)
  rw [eg, D_lift]
  have heq : (fun r => g r q) =ᶠ[𝓝 t] (fun r => 2*f r*deriv f r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (congrArg (atR hr q) eg.symm).trans (he r hr)
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((hf.derivative t ht).differentiableAt (by simp)).hasDerivAt
  refine heq.deriv_eq.trans ?_
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  ring

theorem DDa_at : atR ht q (D (D a)) = 2*f₁ t*deriv (deriv f₁) t + 2*(deriv f₁ t)^2 :=
  second_weight ht q f₁_smooth (fun _ hr => Da_at hr q)

theorem DDb_at : atR ht q (D (D b)) = 2*f₂ t*deriv (deriv f₂) t + 2*(deriv f₂ t)^2 :=
  second_weight ht q f₂_smooth (fun _ hr => Db_at hr q)

set_option linter.unusedSimpArgs false

attribute [local simp] gamma_back_00 gamma_back_01 gamma_back_02 gamma_back_03
  gamma_back_10 gamma_back_11 gamma_back_12 gamma_back_13
  gamma_back_20 gamma_back_21 gamma_back_22 gamma_back_23
  gamma_back_30 gamma_back_31 gamma_back_32 gamma_back_33
  DDa_at DDb_at

local macro "reduce_back" : tactic => `(tactic|
  simp [curvature,linear,pair_back,dir,bracket,← D_U,← D_L,← D_M,
    rad₁,rad₂,ang₁,ang₂,curv₁,curv₂,curv₃,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂])

theorem back_0202 : curvature ht q back 0 2 0 2 = rad₁ t * f₁ t ^ 2 := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_0203 : curvature ht q back 0 2 0 3 = 0 := by
  reduce_back

theorem back_0221 : curvature ht q back 0 2 2 1 = 0 := by
  reduce_back

theorem back_0231 : curvature ht q back 0 2 3 1 = curv₁ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_0302 : curvature ht q back 0 3 0 2 = 0 := by
  reduce_back

theorem back_0303 : curvature ht q back 0 3 0 3 = rad₂ t * f₂ t ^ 2 := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_0321 : curvature ht q back 0 3 2 1 = -curv₂ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_0331 : curvature ht q back 0 3 3 1 = 0 := by
  reduce_back

theorem back_2102 : curvature ht q back 2 1 0 2 = 0 := by
  reduce_back

theorem back_2103 : curvature ht q back 2 1 0 3 = -curv₂ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_2121 : curvature ht q back 2 1 2 1 = ang₂ t * f₁ t ^ 2 := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_2131 : curvature ht q back 2 1 3 1 = 0 := by
  reduce_back

theorem back_3102 : curvature ht q back 3 1 0 2 = curv₁ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_3103 : curvature ht q back 3 1 0 3 = 0 := by
  reduce_back

theorem back_3121 : curvature ht q back 3 1 2 1 = 0 := by
  reduce_back

theorem back_3131 : curvature ht q back 3 1 3 1 = ang₁ t * f₂ t ^ 2 := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_0123 : curvature ht q back 0 1 2 3 = curv₃ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

theorem back_2301 : curvature ht q back 2 3 0 1 = curv₃ t * f₁ t * f₂ t := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  reduce_back
  field_simp
  ring

end Twisted.Geo.Koszul
end

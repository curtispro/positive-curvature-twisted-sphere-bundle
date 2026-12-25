import FamCoreBackRoundK
/- Exterior derivative of the spin connection, including orientation.
   This avoids choosing a gauge for the section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


lemma cancel (c : Chart) (x : X) (i j : I4) :
    partialD i (fun y => omega c y (Atlas.e j)) x -
    partialD j (fun y => omega c y (Atlas.e i)) x =
      2*σ₁ (qvel c x (Atlas.e i)) (qvel c x (Atlas.e j)) := by
  let q := fun k (x : X) => Core.sectionValue c x k
  have h (k : I4) : ContDiff ℝ ∞ (q k) := contDiff_pi.mp (Core.section_smooth c) k
  have hD (i k : I4) := CoreRow.pd_cont (h k) i
  have hv (x : X) (i k : I4) : qvel c x (Atlas.e i) k = partialD i (q k) x :=
    (hasDerivAt_pi.mp (along (Core.section_smooth c) x (Atlas.e i)) k).unique
      (along (h k) x (Atlas.e i))
  let F := fun b d (l : I4) (y : X) => q b y * partialD l (q d) y
  have hs (b d l : I4) : ContDiff ℝ ∞ (F b d l) := (h b).mul (hD l d)
  have he (l : I4) : (fun y => omega c y (Atlas.e l)) = fun y =>
      (-1)*F 1 0 l y+F 0 1 l y+F 3 2 l y+(-1)*F 2 3 l y := by
    ext y
    simp only [F,omega,σ₁,hv,q]
    ring
  have hd (l m : I4) (b d : I4) : partialD l (F b d m) x =
      partialD l (q b) x * partialD m (q d) x + q b x * partialD l (partialD m (q d)) x :=
    pd_mul (h b) (hD m d) _ _
  rw [he,he]
  simp (disch := fun_prop) only [pd_add,pd_mul,pd_const,hd,σ₁,hv]
  simp only [pd_swap (h _) x i j]
  ring

lemma area_q (q v w : X) (hq : σ₀ q q = 1) (hv : σ₀ q v=0) (hw : σ₀ q w=0) :
    σ₁ v w = σ₃ q v*σ₂ q w-σ₂ q v*σ₃ q w := by
  linear_combination (norm := (unfold σ₁ σ₀ σ₂ σ₃;ring))
    -σ₁ v w*hq + σ₁ q w*hv - σ₁ q v*hw

lemma omega_area (c : Chart) (x : X) :
    σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1)) ^ 2 = f x^2 := by
  let B := baseLinear 1 0 c x
  let u := B (Atlas.e 0)
  let v := B (Atlas.e 1)
  have he (w : X) : B w = Core.horizontal c x w := by simp [B,baseLinear,Lift.horizontal,warp]
  have hn (w : X) : (B w 0)^2+(B w 1)^2 = (w 0^2+w 1^2)*f x := by
    have h := baseLinear_norm 1 0 c x w
    simpa only [B,stretchTerm,latitude,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
      zero_add,add_zero,Dsq,f,div_eq_mul_inv,one_mul] using h
  have hu : u 0^2+u 1^2=f x := by simpa [u,Atlas.e] using hn (Atlas.e 0)
  have hv : v 0^2+v 1^2=f x := by simpa [v,Atlas.e] using hn (Atlas.e 1)
  have h : (u 0+v 0)^2 + (u 1+v 1)^2 = (1+1)*f x := by
    simpa [u,v,Atlas.e] using hn (Atlas.e 0+Atlas.e 1)
  have hd : u 0*v 0 + u 1*v 1 = 0 := by linarith
  have hm : σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1)) = u 0*v 1-u 1*v 0 := by
    rw [area_q _ _ _ (σ₀_unit (Core.sectionLabel c x)) (tangent c x _) (tangent c x _)]
    unfold u v
    rw [he,he]
    rfl
  rw [hm]
  calc
    _ = (u 0^2+u 1^2)*(v 0^2+v 1^2)-(u 0*v 0+u 1*v 1)^2 := by ring
    _ = _ := by rw [hu,hv,hd];ring

end Twisted.Metric10.CoreBack
end

import FamCoreBackTwist
/- Determinants of the two blocks at zero amplitude. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def detB (a p : ℝ) (c : Chart) (x : X) :=
  area (baseLinear a p c x (Atlas.e 0)) (baseLinear a p c x (Atlas.e 1))

lemma det_sq (a : ℝ) (c : Chart) (x : X) : detB a 0 c x^2 = f x^2 := by
  rw [← omega_area c x]
  rw [area_q _ _ _ (σ₀_unit (Core.sectionLabel c x)) (tangent c x _) (tangent c x _)]
  simp [detB,area,baseLinear,Lift.horizontal,warp,Core.horizontal,Core.tangent,qvel,Core.sectionValue]

lemma curl0 (a : ℝ) (ha : 0 < a) (c : Chart) (x : X) :
    curl a 0 c 0 1 x ^2 = 4*(scale c x)^2*f x^2 := by
  have he (i : I4) : (fun y => W a 0 c y (Atlas.e i)) =
      fun y => orient c * omega c y (Atlas.e i) := by
    ext; simp [W,spinC,addSpin]
  have hs (i : I4) : ContDiff ℝ ∞ (fun y => omega c y (Atlas.e i)) := by
    have h := Core.section_smooth c
    have hd : ContDiff ℝ ∞ (fun y => qvel c y (Atlas.e i)) :=
      (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=Atlas.e i))
    unfold omega σ₁
    fun_prop
  have hd (i j : I4) : partialD i (Q a 0 c j) x =
      2*P c i x*W a 0 c x (Atlas.e j) +
      scale c x * (orient c * partialD i (fun y => omega c y (Atlas.e j)) x) := by
    unfold Q
    rw [pd_mul (scale_smooth c) (W_smooth ha 0 c _),pd_scale,he,
      pd_mul contDiff_const (hs _),pd_const]
    simp
  have h : curl a 0 c 0 1 x = scale c x * orient c *
      (2*σ₁ (qvel c x (Atlas.e 0)) (qvel c x (Atlas.e 1))) := by
    rw [curl,hd,hd,←cancel]
    unfold P U;ring
  rw [h,mul_pow,mul_pow,mul_pow,orient_sq,omega_area]
  ring

def kappa : ℝ := 1/100
def left (c : Chart) (x : X) := 37*K c x - kappa*scale c x^2
def right (a p : ℝ) (c : Chart) (x : X) := tensor a p c x 0 1 0 1 - kappa*detB a p c x^2
def disc (a p : ℝ) (c : Chart) (x : X) :=
  4*left c x*right a p c x-9*curl a p c 0 1 x^2

lemma left_eq (c : Chart) (x : X) : left c x = (37/16-kappa)*scale c x^2 := by
  unfold left scale K;ring

lemma left_pos (c : Chart) (x : X) : 0 < left c x := by
  rw [left_eq]
  exact mul_pos (by norm_num [kappa]) (sq_pos_of_pos (scale_pos c x))

lemma disc_pos {a : ℝ} (ha : 0 < a) (c : Chart) {x : X} (hx : Atlas.w x=0) :
    0 < disc a 0 c x := by
  rw [disc,left_eq,right,base_curvature ha c hx,det_sq,curl0 a ha]
  have h : 0 < (4*(37/16-kappa)*(4-kappa)-9*4)*scale c x^2*f x^2 :=
    mul_pos (mul_pos (by norm_num [kappa]) (sq_pos_of_pos (scale_pos c x))) (sq_pos_of_pos (fpos x))
  linarith

end Twisted.Metric10.CoreBack
end

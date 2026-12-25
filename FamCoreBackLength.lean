import FamCoreBackGram
/- Exact Cartesian length and coefficients of the Taylor polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def R (z : ℝ) := (z+4)/denom z
def J (z : ℝ) := (7-2*z-z^2)/((1+z)^2*denom z)
def horiz (a p : ℝ) (c : Chart) (x v : X) := round c x v + stretchTerm a p c x v
def coupling (a p : ℝ) (c : Chart) (x v : X) :=
  2*(radial c x v*innerF x v+W a p c x v*areaF x v) +
    norm2 x*(radial c x v^2+W a p c x v^2)

lemma conn_eq (a p : ℝ) (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    let z := fiberSquare c x
    let f := lam c x ^ 2
    connLength a p c v x =
      horiz a p c x v + R z*f*(norm2 v + coupling a p c x v)
      + J z*f^2*(innerF x v + radial c x v*norm2 x)^2 := by
  have h : eval RoundAtlas.extended c x v v = RoundAtlas.cart c x v := by
    by_cases he : Atlas.w x = 0
    · exact RoundAtlas.cart_core c he v
    · rw [RoundAtlas.eval_regular c he]
      exact RoundAtlas.cart_eq c he hx v
  obtain ⟨hf,hi,hd⟩ := spin_data c x v
  dsimp only
  rw [connLength,h,RoundAtlas.cart,hf,hd,hi]
  unfold horiz coupling W R J round jB
  rw [square_eq c x]
  linear_combination -(lam c x ^ 2 * norm2 x) * ((lam c x ^ 2 * norm2 x + 4) /
    denom (lam c x ^ 2 * norm2 x)) * (omega c x v - spinC a p c x v)^2 * orient_sq c

def tr (a p : ℝ) (c : Chart) (v x : X) :=
  horiz a p c x v + scale c x*(norm2 v+coupling a p c x v) +
    (lam c x^2)^2*(-15*norm2 x*norm2 v + 7*(innerF x v)^2)

lemma R_err (z : ℝ) (hz : 0 ≤ z) : R z-4+15*z = z^2*((56+15*z)/denom z) := by
  have hd := denom_pos hz
  rw [R];field_simp;unfold denom; ring

def E (z : ℝ) := (56+15*z)/denom z

lemma rema (z f L h t y M : ℝ) (hz : 0 ≤ z) (he : z=f*y) :
    R z*f*(M+t) + J z*f^2*(h+L*y)^2 -
      (4*f*(M+t)+f^2*(-15*y*M+7*h^2)) =
    (f^2*E z*(f*(M+t))*y - 15*f^2*t + J z*f^2*L*(2*h+L*y))*y +
      ((J z-7)*f^2)*h*h := by
  have h₀ : R z - 4 + 15*z = z^2*E z := R_err z hz
  subst z
  linear_combination f*(M+t)*h₀

lemma radial_smooth (c : Chart) (v : X) : ContDiff ℝ ∞ (fun x => radial c x v) :=
  (((lam_smooth c).fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const (c:=v))).div (lam_smooth c) fun x => (lam_pos c x).ne'

lemma W_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => W a p c x v) := by
  have h := Core.section_smooth c
  have hd : ContDiff ℝ ∞ (fun x => qvel c x v) :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hs := spin_smooth ha p c v
  unfold W omega σ₁
  fun_prop

lemma coupling_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => coupling a p c x v) := by
  have h := radial_smooth c v
  have hs := W_smooth ha p c v
  unfold coupling innerF norm2 areaF
  fun_prop

lemma horiz_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => horiz a p c x v) := by
  have h := Core.D_smooth c
  exact (contDiff_const.div (h.pow 4) (fun x => pow_ne_zero _ (Core.D_pos c x).ne')).add
    (stretch_smooth ha p c v)

end Twisted.Metric10.CoreBack
end

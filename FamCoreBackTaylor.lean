import FamCoreBackLength
/- Terms discarded in the Cartesian expression have zero two-jet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def high (a p : ℝ) (c : Chart) (v x : X) :=
  let f := lam c x^2
  let z := fiberSquare c x
  let t := coupling a p c x v
  let h := innerF x v
  let L := radial c x v
  f^2*E z*(f*(norm2 v+t))*norm2 x - 15*f^2*t + J z*f^2*L*(2*h+L*norm2 x)

lemma tr_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (tr a p c v) := by
  have hl := lam_smooth c
  have hs := scale_smooth c
  have hh := horiz_smooth ha p c v
  have ht := coupling_smooth ha p c v
  unfold tr innerF norm2
  fun_prop

lemma je (c : Chart) :
    ContDiff ℝ ∞ (fun x => J (fiberSquare c x)) ∧
    ContDiff ℝ ∞ (fun x => E (fiberSquare c x)) := by
  have hs := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom;fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hc (x : X) : 1+fiberSquare c x ≠ 0 := by linarith [fiberSquare_nonneg c x]
  exact ⟨(show ContDiff ℝ ∞ (fun x => 7-2*fiberSquare c x-fiberSquare c x^2) by fun_prop).div
    (((contDiff_const (c:=(1:ℝ))).add hs |>.pow 2).mul hd)
    (fun x => mul_ne_zero (pow_ne_zero _ (hc x)) (hn x)),
    (contDiff_const.add (contDiff_const.mul hs)).div hd hn⟩

lemma high_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (high a p c v) := by
  have hl := lam_smooth c
  have hr := radial_smooth c v
  have ht := coupling_smooth ha p c v
  obtain ⟨hj,he⟩ := je c
  unfold high innerF norm2
  dsimp only
  fun_prop

lemma error1 {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X)
    {x : X} (hx : Atlas.w x = 0) :
    JetEq x (fun y => high a p c v y*norm2 y) (fun _ => 0) := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  have h : high a p c v x = 0 := by simp [high,coupling,areaF,innerF,norm2,h₂,h₃]
  have hh := high_smooth ha p c v
  have h1 := JetEq.triple hh (contDiff_apply ℝ ℝ 2) (contDiff_apply ℝ ℝ 2) h h₂ h₂
  have h2 := JetEq.triple hh (contDiff_apply ℝ ℝ 3) (contDiff_apply ℝ ℝ 3) h h₃ h₃
  simpa only [norm2,mul_add,sq,mul_assoc,add_zero] using h1.add h2

lemma taylor {a : ℝ} (ha : 0 < a) (p : ℝ) (c : Chart) (v : X)
    {x : X} (hx : Atlas.w x = 0) (hc : ContDiff ℝ ∞ (connLength a p c v)) :
    JetEq x (connLength a p c v) (tr a p c v) := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  have hh : innerF x v=0 := by simp [innerF,h₂,h₃]
  have hi : ContDiff ℝ ∞ (fun y => innerF y v) := by unfold innerF;fun_prop
  have hz : (J (fiberSquare c x)-7)*(lam c x ^2)^2=0 := by
    simp [fiberSquare,hx,J,denom]
  have ht := JetEq.triple (((je c).1.sub (contDiff_const (c:=(7:ℝ)))).mul
    (((lam_smooth c).pow 2).pow 2)) hi hi hz hh hh
  have he := (JetEq.refl x (tr_smooth ha p c v)).add ((error1 ha p c v hx).add ht)
  simp only [add_zero] at he
  apply he.congr hc
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1 by rw [chartDepth_zero c hx];norm_num))] with y hy
  rw [conn_eq a p c hy]
  unfold tr high scale
  linear_combination rema (fiberSquare c y) (lam c y^2) (radial c y v) (innerF y v)
    (coupling a p c y v) (norm2 y) (norm2 v) (fiberSquare_nonneg c y) (square_eq c y)

end Twisted.Metric10.CoreBack
end

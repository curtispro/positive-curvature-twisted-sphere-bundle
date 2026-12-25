import FamLeafDetect

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Weighted Glide Hopf.AngularCharts Filter Topology

variable {a p t κ C η : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}
variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)
set_option quotPrecheck false
local notation "D" => (fderiv ℝ (chartChange ((Cyl).chart t q) c) ((Cyl).point t q))
local notation "U" => (D ((Cyl).T t q))
local notation "V" => (D ((Cyl).X t q))

theorem pushed_unit (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {z : X} (hp : SamePoint ((Cyl).chart t q) ((Cyl).point t q) c z)
    (hz : z ∈ Metric.closedBall (0 : X) 1) :
    (z,U,V) ∈ unitFrames mtr c := by
  obtain ⟨ho,rfl⟩ := samePoint_iff_change.mp hp
  refine ⟨hz,?_,?_,?_⟩
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.T_dual ha G hf hi ε b ht,readT ha p hf hi ht]
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.X_dual ha G hf hi ε b ht,readX ha p hf hi ht]
    exact alpha_field ha p q
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.T_dual ha G hf hi ε b ht,readX ha p hf hi ht]

theorem unique (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {z u v : X} {h : Tensor} (hp : SamePoint ((Cyl).chart t q) ((Cyl).point t q) c z)
    (B : Coframe mtr h κ C c z) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ B.x) (hw : η ≤ B.W₀) (hu : (z,u,v) ∈ unitFrames mtr c)
    (hz : frameSection mtr h 0 c (z,u,v) 0 ≤ 0) :
    InPlane Cyl c (z,u,v) t q := by
  have he := (leaves ha hf hi G ε b ht q hg).2.1
  have hu' := pushed_unit ha hf hi G ε b ht hg hp hu.1
  have hz' : frameSection mtr h 0 c (z,U,V) 0 ≤ 0 := by
    simp only [frameSection,family_at_zero] at he ⊢
    rw [← hg.sectionalAt_samePoint hp]
    exact he.le
  obtain ⟨hU,hV,hD⟩ := axial B hk hη hx hw hu' hz'
  obtain ⟨ha,hb,_⟩ := axial B hk hη hx hw hu hz
  obtain ⟨r,s,he₁⟩ := span_axial B hg hU hV hD ha
  obtain ⟨m,l,he₂⟩ := span_axial B hg hU hV hD hb
  refine ⟨hp,r,s,m,l,?_,he₁,he₂⟩
  intro hh
  have H : areaSquared mtr c z u v = 1 := by
    rw [areaSquared,show eval mtr c z u u = 1 from hu.2.1,
      show eval mtr c z v v = 1 from hu.2.2.1,show eval mtr c z u v = 0 from hu.2.2.2]
    norm_num
  rw [he₁,he₂,areaSquared_frameMix (hg.symmetry c z),hh] at H
  norm_num at H

theorem InPlane.quadratic {g h : Tensor} {B : Cylinder} {x : Triple}
    (hx : InPlane B c x t q) (hg : IsMetric g (inverseField g)) (hh : Variation h) :
    quadraticAt g h 0 c x = quadraticAt g h 0 (B.chart t q) (B.point t q,B.T t q,B.X t q) := by
  unfold quadraticAt
  rw [(hx.section hg hh).deriv.deriv_eq]

end Twisted.LeafChart
end

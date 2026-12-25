import FamLeafDual
import FamGap

/-! First variation in the actual four-chart metric. The agreement
holds for every smooth compatible variation and all changes of basis
in the distinguished plane, without a curvature comparison hypothesis. -/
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

variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)

include ha hf hi in
theorem chosen_valid (ht : regular t) (q : Label) :
    Valid A ((Cyl).chart t q) a p t q 0 := by
  simpa only [Valid,Pi.zero_apply,add_zero,label_zero] using
    And.intro ht ((angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)).2

include ha hf hi in
theorem leaves (ht : regular t) (q : Label) (hg : IsMetric mtr (inverseField mtr)) :
    let c := (Cyl).chart t q
    let f := mapAt A c a p t q
    Parallel mtr c f 0 (e 0) (e 1) ∧
    frameSection mtr 0 0 c ((Cyl).point t q,(Cyl).T t q,(Cyl).X t q) 0 = 0 ∧
    ∀ k, Variation k → HasDerivAt (frameSection mtr k 0 c ((Cyl).point t q,(Cyl).T t q,(Cyl).X t q)) ((Cyl).lin k t q) 0 := by
  let c := (Cyl).chart t q
  let f := mapAt A c a p t q
  have hv := chosen_valid (p:=p) ha hf hi ht q
  have hu := hv.units ha hf hi G ε b
  have H := hv.data ha hf hi
  have hp := hu.parallel hg H.smooth (hv.full ha hf hi) (hv.dual ha hf hi G ε b)
  have he := hu.flat hg.variation H.smooth
  have h₀ : f 0 = (Cyl).point t q := by
    have h := (angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)
    simpa only [f,mapAt,Function.comp_apply,coord_zero,c,chartChange_refl,id_eq] using h.1
  have h₁ : transD f 0 (e 0) = (Cyl).T t q ∧ transD f 0 (e 1) = (Cyl).X t q := by
    simpa only [label_zero,Pi.zero_apply,add_zero,chartChange_refl,fderiv_id,
      ContinuousLinearMap.id_apply] using hv.tangent ha hf hi
  unfold f c at h₀ h₁
  refine ⟨hp,?_,?_⟩
  · have hh := gauss (d:=(Cyl).chart t q) hg H.smooth (e 0) (e 1)
    dsimp only at hh
    rw [he.1,pair,pair,hp.ii,hp.ij] at hh
    simp only [map_zero,add_zero,sub_zero] at hh
    rw [frameSection,family_at_zero,← h₀,← h₁.1,← h₁.2,sectionalAt_directional hg,hh,zero_div]
  · intro k hk
    have hd := first_variation hg hk H.smooth hp he.1 he.2
    rw [H.lin hk,h₀,h₁.1,h₁.2] at hd
    exact hd

def InPlane (b : Cylinder) (c : Chart) (x : Triple) (t : ℝ) (q : Label) :=
  SamePoint (b.chart t q) (b.point t q) c x.1 ∧
  let D := fderiv ℝ (chartChange (b.chart t q) c) (b.point t q)
  ∃ r s u v : ℝ, r*v-s*u ≠ 0 ∧
    x.2.1 = frameMix (D (b.T t q)) (D (b.X t q)) r s ∧
    x.2.2 = frameMix (D (b.T t q)) (D (b.X t q)) u v

theorem InPlane.section {g h k : Tensor} {B : Cylinder} {x : Triple}
    (hx : InPlane B c x t q) (hg : IsMetric g h) (hk : Variation k) :
    frameSection g k 0 c x =ᶠ[𝓝 0]
      frameSection g k 0 (B.chart t q) (B.point t q,B.T t q,B.X t q) := by
  rcases hx with ⟨hp,r,s,u,v,hd,he,hf'⟩
  filter_upwards [nearby hg hk] with w hw
  simp only [frameSection,he,hf']
  rw [sectionalAt_inverse_frameMix (hw.symmetry _ _) _ _ hd]
  exact (hw.sectionalAt_samePoint hp _ _).symm

include ha hf hi in
theorem variation (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {x : Triple} (hx : InPlane Cyl c x t q) (k : Tensor) (hk : Variation k) :
    deriv (frameSection mtr k 0 c x) 0 = (Cyl).lin k t q :=
  (hx.section hg hk).deriv_eq.trans ((leaves ha hf hi G ε b ht q hg).2.2 k hk).deriv

end Twisted.LeafChart
end

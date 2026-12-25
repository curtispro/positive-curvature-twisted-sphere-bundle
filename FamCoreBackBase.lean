import FamCoreBackTaylor
/- Base dependence and linearity of the three covectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def Base {E : Type*} (f : X → E) : Prop :=
  ∀ x y : X, x 0=y 0 → x 1=y 1 → f x=f y

lemma Base.vel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : Base f) (hs : ContDiff ℝ ∞ f) (v : X) :
    Base (fun x => fderiv ℝ f x v) := by
  intro x y h₀ h₁
  exact (along hs x v).unique ((along hs y v).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h _ _ (by simp [h₀]) (by simp [h₁])))

lemma Base.vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : Base f) (hs : ContDiff ℝ ∞ f) (x v : X) (h₀ : v 0=0) (h₁ : v 1=0) :
    fderiv ℝ f x v = 0 :=
  (along hs x v).unique ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h _ _ (by simp [h₀]) (by simp [h₁])))

lemma Base.pd {f : X → ℝ} (h : Base f) (hs : ContDiff ℝ ∞ f) (i : I4) :
    Base (partialD i f) := h.vel hs _

lemma Base.zero {f : X → ℝ} (h : Base f) (hs : ContDiff ℝ ∞ f) {i : I4}
    (hi : 2 ≤ i.val) : partialD i f = fun _ => 0 := by
  ext x
  exact h.vanish hs x _ (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi])
    (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi])

lemma sec_base (c : Chart) : Base (Core.sectionValue c) := by
  intro x y h₁ h₂
  have he : Core.base x = Core.base y := by simp [Core.base,Atlas.z,h₁,h₂]
  change labelValue _ (Core.base x) = labelValue _ (Core.base y)
  rw [he]

lemma lam_base (c : Chart) : Base (lam c) := by
  intro x y h₁ h₂
  simp [lam,Core.D,Core.base,Atlas.z,h₁,h₂]

lemma scale_base (c : Chart) : Base (scale c) := by
  intro x y h₁ h₂;rw [scale,scale,lam_base c x y h₁ h₂]

lemma radial_base (c : Chart) (v : X) : Base (fun x => radial c x v) := by
  intro x y h₁ h₂
  unfold radial slope
  simp only [(lam_base c).vel (lam_smooth c) v x y h₁ h₂,lam_base c x y h₁ h₂]

lemma W_base (a p : ℝ) (c : Chart) (v : X) : Base (fun x => W a p c x v) := by
  intro x y h₁ h₂
  unfold W omega spinC Core.horizontal qvel
  simp only [(sec_base c).vel (Core.section_smooth c) v x y h₁ h₂,sec_base c x y h₁ h₂]

lemma horiz_base (a p : ℝ) (c : Chart) (v : X) : Base (fun x => horiz a p c x v) := by
  intro x y h₁ h₂
  simp only [horiz,round,stretchTerm,baseZ,LinearMap.coe_mk,AddHom.coe_mk,Core.horizontal]
  simp only [(sec_base c).vel (Core.section_smooth c) v x y h₁ h₂,sec_base c x y h₁ h₂]
  simp [Core.D,Core.base,Atlas.z,h₁,h₂]

lemma radial_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    radial c x (Atlas.e i) = 0 := by
  rw [radial,slope,(lam_base c).vanish (lam_smooth c) x _
    (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi]) (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi]),zero_div]

lemma section_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    fderiv ℝ (Core.sectionValue c) x (Atlas.e i) = 0 :=
  (sec_base c).vanish (Core.section_smooth c) x _
    (by simp [Atlas.e,show i ≠ 0 from by intro e;subst i;norm_num at hi]) (by simp [Atlas.e,show i ≠ 1 from by intro e;subst i;norm_num at hi])

lemma W_zero (a p : ℝ) (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    W a p c x (Atlas.e i) = 0 := by
  simp [W,omega,qvel,spinC,addSpin,Core.horizontal,section_zero c x hi,area,Core.tangent,σ₃,σ₂,σ₁]

lemma baseZ_zero (c : Chart) (x : X) {i : I4} (hi : 2 ≤ i.val) :
    baseZ c x (Atlas.e i) = 0 := by
  simp [baseZ,Core.horizontal,section_zero c x hi,dotProduct,Fin.sum_univ_succ,
    Core.tangent,σ₃,σ₂]

lemma radial_add (c : Chart) (x v u : X) :
    radial c x (v+u) = radial c x v + radial c x u := by simp [radial,slope,add_div]

lemma W_add (a p : ℝ) (c : Chart) (x v u : X) :
    W a p c x (v+u) = W a p c x v + W a p c x u := by
  simp [W,omega,qvel,spinC,addSpin,Core.horizontal,area,Core.tangent,σ₃,σ₂,σ₁]
  ring

end Twisted.Metric10.CoreBack
end

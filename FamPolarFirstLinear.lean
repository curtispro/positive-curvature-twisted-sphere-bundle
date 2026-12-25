import FamPolarFirstWindow
/- In physical Cartesian normal coordinates the first variation is linear.
   Its covectors depend only on the point of the zero section and on the
   two base components of the test vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
open scoped ContDiff ComplexConjugate


lemma label_at (c : Chart) (x : X) :
    Core.sectionLabel c (Core.base x) = Core.sectionLabel c x := by
  apply Subtype.ext
  exact CoreBack.sec_base c _ _ (by simp [Core.base,pack,Atlas.z]) (by simp [Core.base,pack,Atlas.z])

lemma linear_at (a p : ℝ) (c : Chart) (x v : X) :
    baseLinear a p c (Core.base x) v = baseLinear a p c x v := by
  have h₁ : Core.base x 0=x 0 := by simp [Core.base,pack,Atlas.z]
  have h₂ : Core.base x 1=x 1 := by simp [Core.base,pack,Atlas.z]
  simp only [baseLinear,LinearMap.coe_mk,AddHom.coe_mk,Lift.horizontal,Core.horizontal,
    CoreBack.sec_base c _ _ h₁ h₂,
    (CoreBack.sec_base c).vel (Core.section_smooth c) v _ _ h₁ h₂]

def coeff (a p : ℝ) (c : Chart) (z : ℂ) (v w : X) : Pole.Pair →ₗ[ℝ] ℝ where
  toFun ν := CoreRow.endTensor c (Core.sectionLabel c (pack z 1)) ν
    (baseLinear a p c (pack z 1) v) (baseLinear a p c (pack z 1) w)
  map_add' r s := by simp
  map_smul' r s := by simp

lemma coeff_at (a p : ℝ) (c : Chart) (y v w : X) :
    coeff a p c (Atlas.z y) v w (Core.normal c y) =
      Lift.cartesian a p (CoreRow.endTensor c) c y v w := by
  change CoreRow.endTensor c (Core.sectionLabel c (Core.base y)) (Core.normal c y)
    (baseLinear a p c (Core.base y) v) (baseLinear a p c (Core.base y) w) = _
  rw [label_at,linear_at,linear_at]
  rfl

lemma coeff_base (a p : ℝ) (c : Chart) (z : ℂ) {v w v' w' : X}
    (hv : Atlas.z v = Atlas.z v') (hw : Atlas.z w = Atlas.z w') :
    coeff a p c z v w = coeff a p c z v' w' := by
  have hv₀ : v 0 = v' 0 := congrArg Complex.re hv
  have hv₁ : v 1 = v' 1 := congrArg Complex.im hv
  have hw₀ : w 0 = w' 0 := congrArg Complex.re hw
  have hw₁ : w 1 = w' 1 := congrArg Complex.im hw
  ext ν
  simp only [coeff,CoreBack.base_linear a p c _ v,
    CoreBack.base_linear a p c _ v',CoreBack.base_linear a p c _ w,CoreBack.base_linear a p c _ w',
    hv₀,hv₁,hw₀,hw₁]

lemma coeff_normal (a p : ℝ) (c : Chart) (z : ℂ) {v w : X}
    (h : Atlas.z v = 0 ∨ Atlas.z w = 0) :
    coeff a p c z v w = 0 := by
  rcases h with h|h
  · rw [coeff_base a p c z (v':=0) (w':=w) h rfl]
    ext; simp [coeff]
  · rw [coeff_base a p c z (v':=v) (w':=0) rfl h]
    ext; simp [coeff]

open Schedule.Spin
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem eval_at (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x ≤ First9.width) (v w : X) :
    eval (e.first n) c x v w =
      coeff (u^2) (amplitude n) c (Atlas.z x) v w (Core.normal c x) := by
  have he : e.first n c x = Lift.tangential (u^2) (amplitude n) c x :=
    funext fun i => funext fun j => chosen e n c hx i j
  have hv : eval (e.first n) c x v w = eval (Lift.tangential (u^2) (amplitude n)) c x v w :=
    by simp only [eval,he]
  rw [hv,Lift.tangential,Kernel9.eval_add,Lift.eval_lift,Lift.eval_lift,coeff_at]
  exact Lift.local_eq _ _ _ (hx.trans_lt First9.width_spec.2.1) _ _

theorem germ (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ v w, eval (e.first n) c y v w =
      coeff (u^2) (amplitude n) c (Atlas.z y) v w (Core.normal c y) := by
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact eval_at e n c hy.le

theorem entry_germ (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j =
      coeff (u^2) (amplitude n) c (Atlas.z y) (Atlas.e i) (Atlas.e j) (Core.normal c y) := by
  filter_upwards [germ e n c hx] with y hy i j
  rw [← hy]
  simp [eval,Atlas.e,mul_ite]

theorem tang_germ (n : ℕ) (c : Chart) {x : X} (hx : chartDepth c x < First9.width) :
    ∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j = CoreRow.tang (u^2) (amplitude n) c y i j := by
  filter_upwards [window e n c hx,(depth_cont c).continuousAt.eventually (gt_mem_nhds hx)] with y h hy i j
  rw [h]
  exact Lift.local_eq _ _ c (hy.trans First9.width_spec.2.1) (Pi.single i 1) (Pi.single j 1)

end Twisted.Metric10.PolarFirst
end

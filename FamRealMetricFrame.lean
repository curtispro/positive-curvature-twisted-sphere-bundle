import FamRealMetricPlane

/-! The chosen linear map in the actual regular chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff
open PureTrace (V dot)

theorem tangent_axes (a p : ℝ) (q : Label) (v : Params) (h : q.val ⬝ᵥ v.2 = 0) :
    ∃ d r s : ℝ, v = v.1 • ((1:ℝ),(0:X)) + d • ((0:ℝ),field a p q.val) +
      r • ((0:ℝ),generatorI q.val) + s • ((0:ℝ),Gauge9.generatorJ q.val) := by
  let d := (v.2 ⬝ᵥ generator q.val)/(field a p q.val ⬝ᵥ generator q.val)
  let w := v.2 - d • field a p q.val
  have hK : w ⬝ᵥ generator q.val = 0 := by
    unfold w
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (dot_K_pos a p q).ne').symm
  have hq : w ⬝ᵥ q.val = 0 := by
    simp [w,sub_dotProduct,smul_dotProduct,field_tangent,dotProduct_comm v.2 q.val,h]
  have hW : w = (w ⬝ᵥ generatorI q.val) • generatorI q.val +
      (w ⬝ᵥ Gauge9.generatorJ q.val) • Gauge9.generatorJ q.val := by
    calc
      _ = (∑ i, q.val i ^ 2) • w - (w ⬝ᵥ generator q.val) • generator q.val -
          (w ⬝ᵥ q.val) • q.val := by simp [hq,hK,q.property]
      _ = _ := by
        funext i
        fin_cases i <;> simp [dotProduct,Fin.sum_univ_succ,generatorI,Gauge9.generatorJ] <;> ring
  refine ⟨d,w ⬝ᵥ generatorI q.val,w ⬝ᵥ Gauge9.generatorJ q.val,Prod.ext ?_ ?_⟩
  · simp
  · simp only [Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,add_assoc,← hW]
    exact (add_sub_cancel _ _).symm

variable {a p : ℝ} (G : Gluing a p) (ε b : ℝ)

def coform (z : Params) : Params →ₗ[ℝ] V where
  toFun u := ![u.1,(plane G ε b z).first u,(plane G ε b z).second u,Mix.K a p z u]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r u := by funext i; fin_cases i <;> simp

theorem coform_norm (ha : 0 < a) {t : ℝ} (ht : regular t) (q : Label)
    (ho : 0 < orient G (t,q.val)) (u : Params) (hu : q.val ⬝ᵥ u.2 = 0) :
    dot (coform G ε b (t,q.val) u) (coform G ε b (t,q.val) u) =
      forms G ε b (t,q.val) u u := by
  let M := plane G ε b (t,q.val)
  have hg : M.Good := plane_good G ε b ht ho
  have hT (v : Params) : M.B (1,0) v = 0 := by
    unfold M
    rw [plane_B,forms_T]
    simp [alpha,radialZ]
  have hX (v : Params) : M.B (0,field a p q.val) v = 0 := by
    unfold M
    rw [plane_B,forms_X ha,alpha_field ha]
    simp
  have h : M.first u ^ 2 + M.second u ^ 2 = M.B u u := by
    apply hg.split
    obtain ⟨d,r,s,h⟩ := tangent_axes a p q u hu
    refine ⟨r,s,fun v => ?_⟩
    rw [h]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hT,hX,mul_zero,zero_add]
    rfl
  change M.first u ^ 2 + M.second u ^ 2 = (plane G ε b (t,q.val)).B u u at h
  rw [plane_B] at h
  change u.1 * u.1 + M.first u * M.first u + M.second u * M.second u +
    alpha a p q.val u.2 * alpha a p q.val u.2 = _
  linear_combination h

def regBasis (A : ℝ → Label ≃ Label) (c : Chart) (x : X) : X →ₗ[ℝ] V :=
  (coform G ε b (inverseMap A c x)).comp (fderiv ℝ (inverseMap A c) x).toLinearMap

theorem regBasis_metric (ha : 0 < a) {A : ℝ → Label ≃ Label} (hi : SmoothInverse A)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (ho : 0 < orient G (inverseMap A c x))
    (u v : X) : dot (regBasis G ε b A c x u) (regBasis G ε b A c x v) =
      eval (metric G A ε b) c x u v := by
  refine pair_metric (symmetric G A ε b c x) ?_ u v
  intro t
  obtain ⟨s,hs,hd,_⟩ := read_path hi c hw t
  rw [eval_regular G A ε b c hw]
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    inverseMap_eq A c hw,← hs] at ho ⊢
  exact coform_norm G ε b ha (time_regular c hw) (s 0) ho _ (path_tangent hd)

end Twisted.Metric10
end

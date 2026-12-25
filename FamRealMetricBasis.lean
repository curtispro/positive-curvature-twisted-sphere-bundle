import FamRealMetricCore

/-! Orthonormal coordinates for the actual metric at both cores.
    The first pair is normal, the second pair is the stretched coframe. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff
open PureTrace (V dot)

theorem pair_metric {g : Atlas.Tensor} {c : Chart} {x : X} {L : X →ₗ[ℝ] V}
    (hs : ∀ i j, g c x i j = g c x j i)
    (hl : ∀ u, dot (L u) (L u) = eval g c x u u) (u v : X) :
    dot (L u) (L v) = eval g c x u v := by
  have he := hl (frameMix u v 1 1)
  have hv : frameMix u v 1 1 = u + v := by funext i; simp [frameMix]
  rw [eval_frameMix,eval_symm_at hs u v,hv,map_add,
    ← hl,← hl] at he
  unfold dot at he ⊢
  simp only [Pi.add_apply] at he
  linear_combination he/2

theorem horizontal_norm (c : Chart) (x v : X) :
    Core.horizontal c x v ⬝ᵥ Core.horizontal c x v = (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 := by
  have hr (p : X) (hw : Atlas.w p ≠ 0) : Core.horizontal c p v ⬝ᵥ Core.horizontal c p v =
      (v 0 ^ 2 + v 1 ^ 2) / Core.D c p ^ 4 := by
    rw [← Core.rotate_angular c hw,rot_inner,← RoundAtlas.base_length c hw v]
    change Core.tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 ⬝ᵥ
      Core.tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = _
    simp [dotProduct,Fin.sum_univ_succ,Core.tangent,sq]
  by_cases hw : Atlas.w x = 0
  · let γ : ℝ → X := fun s => x + s • Atlas.e 2
    have hγ : Continuous γ := by unfold γ; fun_prop
    have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 x) := by
      have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [γ] using ht'
    have ha := (Core.horizontal_smooth c v).continuous
    have hf : Continuous (fun p => Core.horizontal c p v ⬝ᵥ Core.horizontal c p v) := by
      simp [dotProduct,Fin.sum_univ_succ]
      fun_prop
    have hg : Continuous (fun p => (v 0 ^ 2 + v 1 ^ 2) / Core.D c p ^ 4) :=
      continuous_const.div ((Core.D_smooth c).continuous.pow 4)
        (fun p => pow_ne_zero _ (Core.D_pos c p).ne')
    apply tendsto_nhds_unique ((hf.continuousAt.tendsto.comp ht).congr' _)
      (hg.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply hr
    intro hh
    have h2 : x 2 = 0 := congrArg Complex.re hw
    have hx : (γ s) 2 = 0 := congrArg Complex.re hh
    exact hs (by simpa [γ,Atlas.e,h2] using hx)
  · exact hr x hw

def baseLinear (a p : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] Pole.Pair where
  toFun := Lift.horizontal a p c x
  map_add' u v := by
    have h : Core.horizontal c x (u+v) = Core.horizontal c x u + Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> ring
    simp only [Lift.horizontal,h,warp,dotProduct_add,mul_add,add_smul]
    abel
  map_smul' r v := by
    have h : Core.horizontal c x (r • v) = r • Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> ring
    simp only [Lift.horizontal,h,warp,dotProduct_smul,RingHom.id_apply,smul_add,
      smul_eq_mul,smul_smul,mul_left_comm r]

theorem baseLinear_norm (a p : ℝ) (c : Chart) (x v : X) :
    (baseLinear a p c x v 0)^2 + (baseLinear a p c x v 1)^2 =
      (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 + stretchTerm a p c x v := by
  have he := warp_norm a p (Core.sectionLabel c x) (Core.horizontal c x v)
  rw [horizontal_norm] at he
  have h : baseLinear a p c x v ⬝ᵥ baseLinear a p c x v = (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 + stretchTerm a p c x v := he
  simpa only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,Fin.succ_zero_eq_one,← sq] using h

def coreBasis (a p : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] V where
  toFun v := ![Real.sqrt (fiberScale c x) * v 2, Real.sqrt (fiberScale c x) * v 3,
    baseLinear a p c x v 0, baseLinear a p c x v 1]
  map_add' v w := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by funext i; fin_cases i <;> simp [mul_left_comm r]

theorem fiberScale_eq (c : Chart) (x : X) :
    fiberScale c x = 4 * RoundAtlas.vertical c x := by
  rw [fiberScale,RoundAtlas.vertical,Core.D_sq]
  split <;> simp [div_eq_mul_inv]

theorem coreBasis_normal (a p : ℝ) (c : Chart) (x v : X) :
    normalForm c x v v = (coreBasis a p c x v 0)^2 + (coreBasis a p c x v 1)^2 := by
  have hh : 0 ≤ fiberScale c x := by
    rw [fiberScale_eq]
    have hv := RoundAtlas.vertical_pos c x
    positivity
  simp [normalForm,coreBasis,sq]
  nlinarith only [congrArg (fun t => t * (v 2*v 2 + v 3*v 3)) (Real.sq_sqrt hh)]

theorem coreBasis_metric {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label)
    (ε b : ℝ) (c : Chart) {x : X} (hw : Atlas.w x = 0) (u v : X) :
    dot (coreBasis a p c x u) (coreBasis a p c x v) = eval (metric G A ε b) c x u v := by
  refine pair_metric (symmetric G A ε b c x) ?_ u v
  intro t
  have h := coreBasis_normal a p c x t
  rw [normalForm,fiberScale_eq] at h
  have h' : (coreBasis a p c x t 2)^2 + (coreBasis a p c x t 3)^2 = _ :=
    baseLinear_norm a p c x t
  rw [eval_core G A ε b c hw,RoundAtlas.eval_core c hw,dot]
  linear_combination h' - h

end Twisted.Metric10
end

import FamRealMetricCartesian

/-! Exact identification of the regular metric with its Cartesian formula
    in a punctured neighborhood of each pole. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff
open FamCollar (χ)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem end_label (he : Ends A G) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0)
    (hl : chartDepth c x < 1/2) :
    A (time₀ c.2) (inverseLabel A c x hw) = label c x hw := by
  rw [turn_at he]
  rw [chartDepth_eq c hw] at hl
  have hd : A (time c x) (inverseLabel A c x hw) = label c x hw :=
    Equiv.apply_symm_apply _ _
  split at hl
  · next h =>
      rw [he.right _ (time_regular c hw) (by linarith)] at hd
      simp only [shift,l,Q,h,if_true]
      exact hd
  · next h =>
      rw [he.left _ (time_regular c hw) hl] at hd
      simp only [shift,l,Q,h]
      exact hd

theorem end_path (hi : SmoothInverse A) (he : Ends A G) (c : Chart)
    {x : X} (hw : Atlas.w x ≠ 0) (hl : chartDepth c x < 1/2) (v : X) :
    let u := fderiv ℝ (inverseMap A c) x v
    let w := fderiv ℝ (ambientCoords c) x v
    ∃ s : ℝ → Label, s 0 = inverseLabel A c x hw ∧
      HasDerivAt (fun t => (s t).val) u.2 0 ∧ u.1 = w.1 ∧
      A (time₀ c.2) (s 0) = label c x hw ∧ pushV G c.2 (s 0) u.2 = w.2 := by
  obtain ⟨s,hs,hd,hc⟩ := read_path hi c hw v
  refine ⟨s,hs,hd,?_,by rw [hs,end_label he c hw hl],?_⟩
  · have hD := ((coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt.fst
    have hI := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt.fst
    exact DFunLike.congr_fun (hI.unique hD) v
  let γ : ℝ → X := fun t => x + t • v
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg := ((coord_smooth c (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw)).differentiableAt
      (by simp)).hasFDerivAt.snd.comp_hasDerivAt 0 hγ
  rw [h0] at hg
  apply (push_path he c.2 hd).unique
  apply hg.congr_of_eventuallyEq
  have hx : chartDepth c (γ 0) < 1/2 := by rw [h0]; exact hl
  filter_upwards [hc,hγ.continuousAt.eventually
    ((depth_cont c).continuousAt.eventually (gt_mem_nhds hx))] with y hy hl'
  obtain ⟨hy,hh⟩ := hy
  rw [hh,end_label he c hy hl']
  rfl

theorem end_energy (hg : Strict G) (ε b : ℝ) (c : Chart)
    {x : X} (hw : Atlas.w x ≠ 0) (hl : chartDepth c x < 1/2)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    forms G ε b (time c x,(s 0).val) v v =
      energy a p ε b (chartDepth c x) (l G c.2) (Q G c.2 (s 0)) (v.1,dQ G c.2 (s 0) v.2) := by
  rw [split hg ε b (time c x) hs,chartDepth_eq c hw]
  rw [chartDepth_eq c hw] at hl
  split at hl
  · next h =>
      rw [ramp_right (by linarith [Real.pi_gt_three] : 2 ≤ time c x)]
      simp only [l,Q,dQ,h,if_true,sub_self,zero_mul,zero_add,one_mul]
  · next h =>
      rw [ramp_left (by linarith : time c x ≤ 1)]
      simp only [l,Q,dQ,h,sub_zero,one_mul,zero_mul,add_zero]
      rfl

theorem rotate_energy (he : Ends A G) (ε b t : ℝ) (j : Bool)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    let y := (A (time₀ j) (s 0)).val
    let w := pushV G j (s 0) v.2
    let z := Core.tangent y w
    let H := warp a p y z
    energy a p ε b t (l G j) (Q G j (s 0)) (v.1,dQ G j (s 0) v.2) =
      v.1^2 + H ⬝ᵥ H + fSquared t * (-σ₁ y w + addSpin a p y z)^2 -
        defect t * χ ε b t * rotBeta G A j z y ^2 := by
  obtain ⟨hα,hγ⟩ := push_forms he j hs
  dsimp only
  rw [energy,hγ,rotBeta,angle_eq,hα,rot_inner,Pole.rotate_add,add_neg_cancel,Pole.rotate_zero]
  simp [dotProduct,Fin.sum_univ_succ,coeff]
  ring

theorem cart_eq (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (ε b : ℝ) (c : Chart) {x : X} (hl : chartDepth c x < 1/2) (v : X) :
    eval (metric G A ε b) c x v v = cart G A ε b c v x := by
  by_cases hw : Atlas.w x = 0
  · exact cart_core _ _ _ _ _ hw _
  obtain ⟨s,hs,hd,h1,h2,h3⟩ := end_path hi he c hw hl v
  rw [eval_regular _ _ _ _ c hw,inverseMap_eq A c hw,← hs,
    end_energy hg ε b c hw hl (s:=s) hd,rotate_energy he ε b _ c.2 (s:=s) hd,
    cart_regular G A ε b c hw (by linarith) v]
  rw [h1,h2,h3]
  rfl

end Twisted.Metric10
end


import FamBandSmooth

/-! Variation of the flow with respect to the initial value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Resonant.Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E}

theorem variation (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (x a : E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (F.G s) x a)
      (fderiv ℝ v (F.G t x) (fderiv ℝ (F.G t) x a)) t := by
  let g := fun q : ℝ × E => F.G q.1 q.2
  have hg : ContDiff ℝ 2 g := contDiff_infty.mp (F.smooth hv) 2
  have dg := hg.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hx (s : ℝ) : fderiv ℝ (F.G s) x a = fderiv ℝ g (s,x) (0,a) := by
    have h : HasFDerivAt (fun y : E => (s,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have he := (dg (s,x)).hasFDerivAt.comp x (f := fun y => (s,y)) h
    exact congrArg (fun l : E →L[ℝ] E => l a) he.fderiv
  have ht (q : ℝ × E) : fderiv ℝ g q (1,0) = v (g q) := by
    have h : HasDerivAt (fun s => (s,q.2)) (1,0) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((dg q).hasFDerivAt.comp_hasDerivAt_of_eq _ h rfl).unique (F.ode q.2 q.1)
  have hE (z : ℝ × E) :
      HasFDerivAt (fun q => fderiv ℝ g q z)
        ((ContinuousLinearMap.apply ℝ E z).comp (fderiv ℝ (fderiv ℝ g) (t,x))) (t,x) :=
    (ContinuousLinearMap.apply ℝ E z).hasFDerivAt.comp _ (hD (t,x)).hasFDerivAt
  have h₁ : HasDerivAt (fun s => (s,x)) (1,0) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ := (hE (0,a)).comp_hasDerivAt_of_eq t h₁ rfl
  have h₃ := hE (1,0)
  rw [show (fun q => fderiv ℝ g q (1,0)) = v ∘ g from funext ht] at h₃
  have h₄ := h₃.unique ((((hv 1).differentiable le_rfl) (g (t,x))).hasFDerivAt.comp _ (dg (t,x)).hasFDerivAt)
  have he : fderiv ℝ (fderiv ℝ g) (t,x) (0,a) (1,0) =
      fderiv ℝ v (g (t,x)) (fderiv ℝ g (t,x) (0,a)) :=
    congrArg (fun l : ℝ × E →L[ℝ] E => l (0,a)) h₄
  have hs := hg.contDiffAt.isSymmSndFDerivAt (x := (t,x)) (by simp) (1,0) (0,a)
  simp_rw [hx]
  exact h₂.congr_deriv (hs.trans he)

end Twisted.Resonant.Flow
end

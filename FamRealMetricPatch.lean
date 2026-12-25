import FamRealMetricLie

/-! The spin frame in a fixed affine chart. The discrete rule choosing
    one of four charts is never differentiated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}

def Patch (A : ℝ → Label ≃ Label) (c : Chart) (t : ℝ) (q : Label) :=
  primary c.1 (A t q).val ≠ 0

variable (hf : SmoothForward A) (ht : regular t) (hx : Patch A c t q)

include hf ht hx in
theorem smooth : ContDiffAt ℝ ∞ (fixedMap A c) (t,q.val) := by
  have h : primary c.1 (forwardExt A (t,q.val)) ≠ 0 := by rw [forwardExt_eq]; exact hx
  exact (parameter_smooth c (x := (t,forwardExt A (t,q.val))) ht h).comp (t,q.val)
    (contDiffAt_fst.prodMk (forwardExt_smooth hf ht q))

include hf ht hx in
theorem near (i : Idx) :
    ∀ᶠ s in 𝓝 (0:ℝ), Patch A c (framePath t q i s).1 (pathLabel q i s) := by
  have hu := (framePath_hasDerivAt t q i).continuousAt
  have hp : ContinuousAt (primary c.1 ∘ forwardExt A) (framePath t q i 0) := by
    rw [framePath_zero]
    exact (primary_smooth _).continuous.continuousAt.comp (forwardExt_smooth hf ht q).continuousAt
  have hs : (primary c.1 ∘ forwardExt A ∘ framePath t q i) 0 ≠ 0 := by
    simp only [Function.comp_apply,framePath_zero,forwardExt_eq]
    exact hx
  filter_upwards [(hp.comp hu).eventually_ne hs] with s hs'
  change primary c.1 (forwardExt A (framePath t q i s)) ≠ 0 at hs'
  rw [show framePath t q i s = ((framePath t q i s).1,(pathLabel q i s).val) by
    rw [pathLabel_val t]] at hs'
  rw [forwardExt_eq] at hs'
  exact hs'

include hf ht hx in
theorem jet {F : Domain → ℝ} {u : R} (hF : DifferentiableAt ℝ F (t,q.val))
    (hu : ∀ r, ∀ hr : regular r, ∀ p : Label, Patch A c r p → F (r,p.val) = atR hr p u)
    (i : Idx) : atR ht q (dir i u) = d i F (t,q.val) := by
  have he : F ∘ framePath t q i =ᶠ[𝓝 0] pathEntry t q i u := by
    filter_upwards [path_regular ht q i,near hf ht hx i] with s hs hp
    rw [pathEntry,dif_pos hs,← hu _ hs _ hp,pathLabel_val t,Function.comp_apply]
  have hk : DifferentiableAt ℝ F (framePath t q i 0) := by rw [framePath_zero]; exact hF
  have hd := hk.hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt t q i)
  rw [framePath_zero] at hd
  exact ((pathEntry_jet ht q i u).2.congr_of_eventuallyEq he).unique hd

include hx ht in
theorem represents : SamePoint (chart (A t q)) (point (Real.tan (t/2)) (A t q))
    c (fixedMap A c (t,q.val)) := by
  rw [fixedMap_eq]
  exact parameter_rep ht hx

include hf ht hx in
theorem transition (i : Idx) :
    d i (fixedMap A c) (t,q.val) =
      fderiv ℝ (chartChange (chart (A t q)) c) (point (Real.tan (t/2)) (A t q))
        (Glide.push A t q (frameVelocity q i)) := by
  let j := chart (A t q)
  let y := point (Real.tan (t/2)) (A t q)
  have hh : Patch A j t q := by
    let b : Cylinder := { Hopf.cylinder with
      chart := fun r x => chart (A r x)
      point := fun r x => point (Real.tan (r/2)) (A r x) }
    have hb : AngularCharts b A := ⟨fun _ _ _ => .refl _ _⟩
    exact (hb.fixedMap_rep (q:=q) ht (overlap_refl _ _)).2
  have h₀ : fixedMap A j (t,q.val) = y := by
    have he := (samePoint_iff_change.mp (represents ht hh)).2
    rw [← he,chartChange_refl,id_eq]
  have he : fixedMap A c ∘ framePath t q i =ᶠ[𝓝 0]
      chartChange j c ∘ (fixedMap A j ∘ framePath t q i) := by
    filter_upwards [path_regular ht q i,near hf ht hx i,near hf ht hh i] with s hs h₁ h₂
    have h := (samePoint_iff_change.mp ((represents hs h₂).symm.trans (represents hs h₁))).2
    rw [pathLabel_val t] at h
    exact h.symm
  have H {l : Chart} (h : Patch A l t q) :
      HasDerivAt (fixedMap A l ∘ framePath t q i) (d i (fixedMap A l) (t,q.val)) 0 := by
    have hs : ContDiffAt ℝ ∞ (fixedMap A l) (framePath t q i 0) := by
      rw [framePath_zero]; exact smooth hf ht h
    have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (framePath_hasDerivAt t q i)
    rw [framePath_zero] at hd
    exact hd
  have hd : DifferentiableAt ℝ (chartChange j c) ((fixedMap A j ∘ framePath t q i) 0) := by
    rw [Function.comp_apply,framePath_zero,h₀]
    exact chartChange_differentiable (samePoint_iff_change.mp (represents ht hx)).1
  have hu := hd.hasFDerivAt.comp_hasDerivAt 0 (H hh)
  rw [Function.comp_apply,framePath_zero,h₀] at hu
  exact (H hx).unique (hu.congr_of_eventuallyEq he)

end Twisted.PacketChart
end

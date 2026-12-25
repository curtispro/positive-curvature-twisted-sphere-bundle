import FamReturnTensor

/-! A single ambient formula gives the radial solution at all the
    deformations p=1/√(2N−1) and at p=0. It has no small denominator,
    vanishes on a fixed pair of collars, and its jets converge uniformly
    on compact subsets (for jointly regular angle and pullback data). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Twisted.Glide
open Return7 End8 Kernel9 Filter Topology
open scoped ContDiff

variable {a p d : ℝ}
variable {α β : E → ℝ} {P : E → Atlas.X}

def radialFamily (ha : 0 < a) (α β : E → ℝ) (P : E → Atlas.X)
    (w : ℝ × ℝ × Atlas.X) : ℝ :=
  -secondD bMinus w.2.1 * (returnFamily ha).leftExt α (w.1,w.2.2) -
    secondD bPlus w.2.1 * (returnFamily ha).rightExt β P (w.1,w.2.2)

theorem radial_smooth (ha : 0 < a) {k : ℕ}
    (hα : ContDiff ℝ k α) (hβ : ContDiff ℝ k β) (hP : ContDiff ℝ k P) :
    ContDiff ℝ k (radialFamily ha α β P) := by
  have hl := contDiff_infty.mp (secondD_smooth bMinus_smooth) k
  have hr := contDiff_infty.mp (secondD_smooth bPlus_smooth) k
  have hz : ContDiff ℝ k (fun w : ℝ × ℝ × Atlas.X => (w.1,w.2.2)) :=
    contDiff_fst.prodMk contDiff_snd.snd
  exact (((hl.comp contDiff_snd.fst).neg).mul
    (((returnFamily ha).leftExt_smooth hα).comp hz)).sub
    ((hr.comp contDiff_snd.fst).mul (((returnFamily ha).rightExt_smooth hβ hP).comp hz))

theorem radial_support (ha : 0 < a) (α β : E → ℝ) (P : E → Atlas.X)
    (p t : ℝ) (x : Atlas.X) (ht : t < 1/4 ∨ Real.pi-1/4 < t) :
    radialFamily ha α β P (p,t,x) = 0 := by
  rcases ht with ht|ht
  · obtain ⟨_,_,hl,hr⟩ := left_profiles ht
    simp [radialFamily,hl,hr]
  · obtain ⟨_,_,hl,hr⟩ := right_profiles ht
    simp [radialFamily,hl,hr]

theorem radial_round (ha : 0 < a)
    (hα : ∀ q : Label, α (0,q.val) = 0) (hβ : ∀ q : Label, β (0,q.val) = 0)
    (hP : ∀ q : Label, P (0,q.val) = q.val) (t : ℝ) (q : Label) :
    radialFamily ha α β P (0,t,q.val) = kTT minus plus t q := by
  rw [radialFamily,left_round ha hα,right_round ha hβ hP,kTT]

theorem radial_jet_limit (ha : 0 < a) {k : ℕ}
    (hα : ContDiff ℝ k α) (hβ : ContDiff ℝ k β) (hP : ContDiff ℝ k P)
    {K : Set (ℝ × Atlas.X)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N w => iteratedFDeriv ℝ k (radialFamily ha α β P) (scaled N,w))
      (fun w => iteratedFDeriv ℝ k (radialFamily ha α β P) (0,w)) atTop K := by
  let B := ContinuousMap.curry
    (⟨_,(radial_smooth ha hα hβ hP).continuous_iteratedFDeriv'⟩ :
      C(ℝ × E, (ℝ × E) [×k]→L[ℝ] ℝ))
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((B.continuous.tendsto 0).comp scaled_limit) K hK

variable {l r : Label → ℝ} {Q : Label → Label}

theorem radial_eval (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hl : ∀ t q, l (flow a p t q) = l q) (hα : ∀ q : Label, α (p,q.val) = l q)
    (hr : ∀ t q, r (flow a p t q) = r q) (hβ : ∀ q : Label, β (p,q.val) = r q)
    (hQ : ∀ t q, Q (flow a p t q) = flow a p t (Q q)) (hP : ∀ q : Label, P (p,q.val) = (Q q).val)
    (t : ℝ) (q : Label) :
    radialFamily ha α β P (p,t,q.val) =
      Return7.correction (h.leftSolution hl) (h.rightSolution hr Q hQ) t q := by
  rw [radialFamily,(return_slice ha p).leftExt_eq h hl hα,
      (return_slice ha p).rightExt_eq h hr hβ hQ hP,Return7.correction]

theorem radial_kernel (ha : 0 < a) {N : ℕ} (hn : 3 ≤ N)
    (hl : ∀ t q, l (flow a (scaled N) t q) = l q) (hα : ∀ q : Label, α (scaled N,q.val) = l q)
    (hr : ∀ t q, r (flow a (scaled N) t q) = r q) (hβ : ∀ q : Label, β (scaled N,q.val) = r q)
    (hQ : ∀ t q, Q (flow a (scaled N) t q) = flow a (scaled N) t (Q q))
    (hP : ∀ q : Label, P (scaled N,q.val) = (Q q).val) (t : ℝ) (q : Label) :
    secondD (fun s => kXX (tilted l minus) (fun u => tilted r plus (Q u)) s q) t +
      along (flow a (scaled N)) (along (flow a (scaled N))
        (fun u => radialFamily ha α β P (scaled N,t,u.val))) q = 0 := by
  simp only [radial_eval ha (N_return ha hn) hl hα hr hβ hQ hP]
  exact kernel_identity _ _ (start a (scaled N)) t q

end Twisted.Glide

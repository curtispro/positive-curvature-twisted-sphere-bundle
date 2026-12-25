import FamReturnFamily

/-! Explicit extensions of the tilted solutions and arbitrary finite
    regularity under a jointly regular change of angle and label. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Twisted.Return7.Family
open End8 MeasureTheory Filter Topology
open scoped ContDiff

def quarter : Atlas.X → Atlas.X := rotateI (Real.pi/2)

theorem quarter_smooth (n : ℕ) : ContDiff ℝ n quarter :=
  (contDiff_infty.mp rotateI_smooth n).comp
    (f := fun x : Atlas.X => (Real.pi/2,x)) (contDiff_const.prodMk contDiff_id)

theorem quarter_continuous : Continuous (spinI (Real.pi/2)) :=
  spinI_continuous.comp (f := fun q : Label => (Real.pi/2,q))
    (continuous_const.prodMk continuous_id)

variable (A : Family)

def leftExt (α : E → ℝ) (z : E) : ℝ :=
  Real.cos (α z) * A.mExt id z + -Real.sin (α z) * A.mExt quarter z

def rightExt (β : E → ℝ) (P : E → Atlas.X) (z : E) : ℝ :=
  let w := (z.1,P z)
  Real.cos (β w) * A.pExt id w + -Real.sin (β w) * A.pExt quarter w

variable {α β : E → ℝ} {P : E → Atlas.X} {k : ℕ}

theorem leftExt_smooth (hα : ContDiff ℝ k α) : ContDiff ℝ k (A.leftExt α) :=
  (hα.cos.mul (A.mExt_smooth (fun _ => contDiff_id) k)).add
    (hα.sin.neg.mul (A.mExt_smooth quarter_smooth k))

theorem rightExt_smooth (hβ : ContDiff ℝ k β) (hP : ContDiff ℝ k P) :
    ContDiff ℝ k (A.rightExt β P) := by
  have h : ContDiff ℝ k (fun w => Real.cos (β w) * A.pExt id w +
      -Real.sin (β w) * A.pExt quarter w) :=
    (hβ.cos.mul (A.pExt_smooth (fun _ => contDiff_id) k)).add
      (hβ.sin.neg.mul (A.pExt_smooth quarter_smooth k))
  exact h.comp (f := fun z : E => (z.1,P z)) (contDiff_fst.prodMk hP)

variable {A} {p d : ℝ} {φ : SpinFlow} {τ δ a b : Label → ℝ} {Q : Label → Label}

theorem Slice.leftExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (ha : ∀ t q, a (φ t q) = a q) (hv : ∀ r : Label, α (p,r.val) = a r) (q : Label) :
    A.leftExt α (p,q.val) = (h.leftSolution ha).u q := by
  rw [leftExt,hv,hs.mExt_eq h (R := id) (P := id) (fun _ => contDiff_id)
       (fun _ => rfl) continuous_id (fun _ _ => rfl),
      hs.mExt_eq h quarter_smooth (P := spinI (Real.pi/2))
       (fun _ => rfl) quarter_continuous (fun u r => L_spinI u _ r)]
  rfl

theorem Slice.rightExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hb : ∀ t q, b (φ t q) = b q) (hv : ∀ r : Label, β (p,r.val) = b r)
    (hQ : ∀ t q, Q (φ t q) = φ t (Q q)) (hw : ∀ r : Label, P (p,r.val) = (Q r).val)
    (q : Label) : A.rightExt β P (p,q.val) = (h.rightSolution hb Q hQ).u q := by
  simp only [rightExt,hw,hv]
  rw [hs.pExt_eq h (R := id) (P := id) (fun _ => contDiff_id)
       (fun _ => rfl) continuous_id (fun _ _ => rfl),
      hs.pExt_eq h quarter_smooth (P := spinI (Real.pi/2))
       (fun _ => rfl) quarter_continuous (fun u r => L_spinI u _ r)]
  rfl

end Twisted.Return7.Family

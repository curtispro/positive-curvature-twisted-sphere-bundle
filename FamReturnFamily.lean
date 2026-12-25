import FamReturnSmooth

/-! The two actual end inverses, including their normal quarter turns,
    are restrictions of smooth functions of the deformation and label.
    On compact sets all ambient derivatives converge uniformly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.Return7
open Level8 End8 MeasureTheory Filter Topology
open scoped ContDiff

theorem uniform_jets {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : E → Y} {k : ℕ} (h : ContDiff ℝ k G) (p : ℝ) {K : Set Atlas.X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun a x => iteratedFDeriv ℝ k G (a,x))
      (fun x => iteratedFDeriv ℝ k G (p,x)) (𝓝 p) K := by
  let B := ContinuousMap.curry (⟨_,h.continuous_iteratedFDeriv'⟩ :
    C(ℝ × Atlas.X, E [×k]→L[ℝ] Y))
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (B.continuous.tendsto p) K hK

namespace Family

variable (A : Family)

def base (R : Atlas.X → Atlas.X) (ℓ : ℕ) (z : E) : ℂ :=
  ambient ℓ (R z.2)

def mExt (R : Atlas.X → Atlas.X) (z : E) : ℝ :=
  (A.twice 3 (base R 3) z).re + (A.twice 1 (base R 1) z).re

def pExt (R : Atlas.X → Atlas.X) (z : E) : ℝ :=
  (1 / Real.sqrt 2) * A.mExt (fun x => Hopf.rotate (Real.pi/2) (R x)) z +
    (-1 / Real.sqrt 2) * A.mExt R z

variable {R : Atlas.X → Atlas.X}

theorem base_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (ℓ n : ℕ) :
    ContDiff ℝ n (base R ℓ) :=
  (contDiff_infty.mp (ambient_smooth ℓ) n).comp ((hR n).comp contDiff_snd)

theorem mExt_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (n : ℕ) :
    ContDiff ℝ n (A.mExt R) :=
  (Complex.reCLM.contDiff.comp (A.twice_smooth 3 (base_smooth hR 3) n)).add
    (Complex.reCLM.contDiff.comp (A.twice_smooth 1 (base_smooth hR 1) n))

theorem pExt_smooth (hR : ∀ n : ℕ, ContDiff ℝ n R) (n : ℕ) :
    ContDiff ℝ n (A.pExt R) := by
  have h : ∀ j : ℕ, ContDiff ℝ j (fun x => Hopf.rotate (Real.pi/2) (R x)) :=
    fun j => (Hopf.rotate_smooth j).comp (f := fun x => (Real.pi/2,R x)) (contDiff_const.prodMk (hR j))
  exact (contDiff_const.mul (A.mExt_smooth h n)).add (contDiff_const.mul (A.mExt_smooth hR n))


variable {A} {φ : SpinFlow} {τ δ : Label → ℝ} {d p : ℝ}
variable {P : Label → Label}

theorem Slice.mExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hR : ∀ n : ℕ, ContDiff ℝ n R) (hv : ∀ q : Label, R q.val = (P q).val)
    (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) (q : Label) :
    A.mExt R (p,q.val) = (h.minusAt P hp he).u q := by
  rw [mExt,hs.twice_eq h (by decide : 3 ≤ 3) (base_smooth hR 3),
    hs.twice_eq h (by decide : 1 ≤ 3) (base_smooth hR 1)]
  simp only [base,hv,Return.minusAt,Solution.rewrite,Solution.linear,Solution.combine,
    Return.solve,Mode.solve,F,one_mul]

theorem Slice.pExt_eq (hs : A.Slice p φ τ δ) (h : Return φ τ δ d)
    (hR : ∀ n : ℕ, ContDiff ℝ n R) (hv : ∀ q : Label, R q.val = (P q).val)
    (hp : Continuous P) (he : ∀ u q, L u (P q) = P (L u q)) (q : Label) :
    A.pExt R (p,q.val) = (h.plusAt P hp he).u q := by
  have hr : ∀ j : ℕ, ContDiff ℝ j (fun x => Hopf.rotate (Real.pi/2) (R x)) :=
    fun j => (Hopf.rotate_smooth j).comp (f := fun x => (Real.pi/2,R x)) (contDiff_const.prodMk (hR j))
  have hv' : ∀ r : Label, Hopf.rotate (Real.pi/2) (R r.val) =
      (Hopf.spin (Real.pi/2) (P r)).val := by intro r; rw [hv]; rfl
  have cp : Continuous (fun r => Hopf.spin (Real.pi/2) (P r)) :=
    Hopf.spin_continuous.comp (f := fun r => (Real.pi/2,P r)) (continuous_const.prodMk hp)
  have ep (u : ℝ) (r : Label) : L u (Hopf.spin (Real.pi/2) (P r)) =
      Hopf.spin (Real.pi/2) (P (L u r)) := by rw [L_spin,he]
  rw [pExt,hs.mExt_eq h hr (P := fun r => Hopf.spin (Real.pi/2) (P r)) hv' cp ep,
    hs.mExt_eq h hR hv hp he]
  rfl

end Family
end Twisted.Return7

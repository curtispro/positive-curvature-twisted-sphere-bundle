import FamAdaptive
import FamTiltBase

/-!
# Restriction of an ambient normal rotation to the spin sphere

Both directions preserve the parameter and squared norm. A smooth
extension in the parameter lets the two endpoint rotations be used
at any smooth radial schedule.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Glide
open Hopf.AngularCharts End8
open scoped ContDiff

def ambientTilt (c : ℝ → ℝ) (l : Atlas.X → ℝ) (z : ℝ × Atlas.X) :=
  (z.1,rotateI (-(c z.1 * l z.2)) z.2)

namespace TiltFamily
variable {l : Atlas.X → ℝ} {c : ℝ → ℝ}

theorem inverse_parameter {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    (G (t,x)).1 = t := congrArg Prod.fst (hj (t,x))

theorem inverse_value {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    rotateI (-(c t * l (G (t,x)).2)) (G (t,x)).2 = x := by
  have h := congrArg Prod.snd (hj (t,x))
  simp only [ambientTilt,inverse_parameter hj] at h
  exact h

theorem inverse_norm {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    (∑ i, (G (t,x)).2 i ^ 2) = ∑ i, x i ^ 2 := by
  rw [← rotateI_sq (-(c t * l (G (t,x)).2)), inverse_value hj]

def restriction (G : ℝ × Atlas.X → ℝ × Atlas.X)
    (hi : Function.LeftInverse G (ambientTilt c l))
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) : Label ≃ Label where
  toFun := fun q => spinI (-(c t*l q.val)) q
  invFun := fun q => ⟨(G (t,q.val)).2,(inverse_norm hj t q.val).trans q.property⟩
  left_inv := fun q => Subtype.ext (congrArg Prod.snd (hi (t,q.val)))
  right_inv := fun q => Subtype.ext (inverse_value hj t q.val)

theorem forward_smooth (hl : ∀ q : Label, ContDiffAt ℝ ∞ l q.val)
    (hc : ContDiff ℝ ∞ c) (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere (fun t q => rotateI (-(c (r t)*l q.val)) q.val))
      LabelExtension.regularLabels := by
  have hL : ContDiffOn ℝ n (fun z : ℝ × Atlas.X => l z.2)
      LabelExtension.regularLabels := by
    intro z hz
    let q : Label := ⟨z.2,hz.2⟩
    exact ((contDiffAt_infty.mp (hl q) n).comp z contDiffAt_snd).contDiffWithinAt
  have hc' : ContDiff ℝ n (fun z : ℝ × Atlas.X => c (r z.1)) :=
    (contDiff_infty.mp (hc.comp hr) n).comp contDiff_fst
  have hA := ((hc'.contDiffOn.mul hL).neg.prodMk contDiff_snd.contDiffOn)
  refine ((contDiff_infty.mp rotateI_smooth n).comp_contDiffOn hA).congr ?_
  intro z hz
  exact onSphere_eq _ z.1 (⟨z.2,hz.2⟩ : Label)


theorem backward_smooth (G : ℝ × Atlas.X → ℝ × Atlas.X) (hg : ∀ k : ℕ, ContDiff ℝ k G)
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere (fun t q => (G (r t,q.val)).2))
      LabelExtension.regularLabels := by
  have h : ContDiff ℝ n (fun z : ℝ × Atlas.X => (G (r z.1,z.2)).2) :=
    ((hg n).comp (((contDiff_infty.mp hr n).comp contDiff_fst).prodMk contDiff_snd)).snd
  refine h.contDiffOn.congr ?_
  intro z hz
  exact onSphere_eq _ z.1 (⟨z.2,hz.2⟩ : Label)

def ofInverse (hl : ∀ q : Label, ContDiffAt ℝ ∞ l q.val)
    (hc : ContDiff ℝ ∞ c) (he : ∀ t, |t| ≤ 1 → c t = t)
    (G : ℝ × Atlas.X → ℝ × Atlas.X)
    (hi : Function.LeftInverse G (ambientTilt c l))
    (hj : Function.RightInverse G (ambientTilt c l))
    (hg : ∀ k : ℕ, ContDiff ℝ k G) : TiltFamily l where
  map := restriction G hi hj
  eq := fun t ht q => by
    change spinI (-(c t * l q.val)) q = _
    rw [he t ht]
  forward := forward_smooth hl hc
  inverse := backward_smooth G hg

theorem exists_of_inverse (hl : ∀ q : Label, ContDiffAt ℝ ∞ l q.val)
    (hc : ContDiff ℝ ∞ c) (he : ∀ t, |t| ≤ 1 → c t = t)
    (h : ∃ G, Function.LeftInverse G (ambientTilt c l) ∧
      Function.RightInverse G (ambientTilt c l) ∧ ∀ k : ℕ, ContDiff ℝ k G) :
    Nonempty (TiltFamily l) := by
  obtain ⟨G,hi,hj,hg⟩ := h
  exact ⟨ofInverse hl hc he G hi hj hg⟩

end TiltFamily
end Twisted.Glide
end

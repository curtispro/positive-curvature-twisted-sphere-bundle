import FamReturnJets
import FamReturnConvergence

/-! Section 9 at exactly finite regularity. The angle and gluing data
    may vary with N without any smooth interpolation in N. Their C²
    convergence suffices for C² convergence of the radial correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Glide
open Return7 Return7.Jets End8 Kernel9 Filter Topology
open scoped ContDiff
variable {a : ℝ}

/-- p, radial and spin coordinates, transported spin, and the two angles. -/
abbrev Args := ℝ × E × Atlas.X × ℝ × ℝ

def evalRadial (ha : 0 < a) (w : Args) : ℝ :=
  let x := (w.1,w.2.1.2)
  let y := (w.1,w.2.2.1)
  let l := w.2.2.2.1
  let r := w.2.2.2.2
  (-secondD bMinus w.2.1.1 *
     (Real.cos l * (returnFamily ha).mExt id x +
       -Real.sin l * (returnFamily ha).mExt Family.quarter x)) -
   secondD bPlus w.2.1.1 *
     (Real.cos r * (returnFamily ha).pExt id y +
       -Real.sin r * (returnFamily ha).pExt Family.quarter y)

theorem evalRadial_smooth (ha : 0 < a) : ContDiff ℝ 2 (evalRadial ha) := by
  have hl : ContDiff ℝ 2 (fun w : Args => w.2.2.2.1) := by fun_prop
  have hr : ContDiff ℝ 2 (fun w : Args => w.2.2.2.2) := by fun_prop
  have hx : ContDiff ℝ 2 (fun w : Args => (w.1,w.2.1.2)) := by fun_prop
  have hy : ContDiff ℝ 2 (fun w : Args => (w.1,w.2.2.1)) := by fun_prop
  have ht : ContDiff ℝ 2 (fun w : Args => w.2.1.1) := by fun_prop
  have h1 : ContDiff ℝ 2 (secondD bMinus) :=
    by simpa using contDiff_infty.mp (secondD_smooth bMinus_smooth) 2
  have h2 : ContDiff ℝ 2 (secondD bPlus) :=
    by simpa using contDiff_infty.mp (secondD_smooth bPlus_smooth) 2
  let C := returnFamily ha
  have hi : ∀ k : ℕ, ContDiff ℝ k (id : Atlas.X → Atlas.X) := fun _ => contDiff_id
  have hm := (hl.cos.mul ((C.mExt_smooth hi 2).comp hx)).add
    (hl.sin.neg.mul ((C.mExt_smooth Family.quarter_smooth 2).comp hx))
  have hp := (hr.cos.mul ((C.pExt_smooth hi 2).comp hy)).add
    (hr.sin.neg.mul ((C.pExt_smooth Family.quarter_smooth 2).comp hy))
  exact (((h1.comp ht).neg).mul hm).sub ((h2.comp ht).mul hp)

def spatialRadial (ha : 0 < a) (p : ℝ) (α β : Atlas.X → ℝ)
    (P : Atlas.X → Atlas.X) (z : E) : ℝ :=
  radialFamily ha (fun w => α w.2) (fun w => β w.2) (fun w => P w.2) (p,z)

theorem spatial_round (ha : 0 < a) (t : ℝ) (q : Label) :
    spatialRadial ha 0 (fun _ => 0) (fun _ => 0) id (t,q.val) = kTT minus plus t q :=
  radial_round ha (α := fun _ => 0) (β := fun _ => 0) (P := Prod.snd)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) t q

theorem spatial_limit {I : Type*} {l : Filter I} {p : I → ℝ}
    {α β : I → Atlas.X → ℝ} {P : I → Atlas.X → Atlas.X}
    (ha : 0 < a) (hp : Tendsto p l (𝓝 0))
    (hα : Converges l α (fun _ => 0)) (hβ : Converges l β (fun _ => 0))
    (hP : Converges l P id) :
    Converges l (fun i => spatialRadial ha (p i) (α i) (β i) (P i))
      (spatialRadial ha 0 (fun _ => 0) (fun _ => 0) id) := by
  have hx := fixed l (show ContDiff ℝ 2 (Prod.snd : E → Atlas.X) from contDiff_snd)
  have hz := fixed l (show ContDiff ℝ 2 (id : E → E) from contDiff_id)
  have hc := constant (X := E) hp
  have hy := hP.comp hx
  exact (fixed l (evalRadial_smooth ha)).comp
    (hc.prod (hz.prod (hy.prod ((hα.comp hx).prod (hβ.comp hy)))))

theorem C2_convergence {α β : ℕ → Atlas.X → ℝ} {P : ℕ → Atlas.X → Atlas.X}
    (ha : 0 < a) (hα : Converges atTop α (fun _ => 0)) (hβ : Converges atTop β (fun _ => 0))
    (hP : Converges atTop P id) {K : Set (J E)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N => jet (spatialRadial ha (scaled N) (α N) (β N) (P N)))
      (jet (spatialRadial ha 0 (fun _ => 0) (fun _ => 0) id)) atTop K :=
  (spatial_limit ha scaled_limit hα hβ hP).uniform hK

end Twisted.Glide

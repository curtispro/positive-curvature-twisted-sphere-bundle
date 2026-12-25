import FamTiltBase

/-! Smooth interpolation of the two physical normal relabelings, after
    the contact deformation and geodesic translation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Twisted.Glide
open Hopf.AngularCharts LabelExtension Filter Topology
open scoped ContDiff

theorem compose_on_sphere {f g : ℝ → Label → Label}
    (hf : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (f t q).val) regularLabels)
    (hg : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (g t q).val) regularLabels)
    (k : ℕ) : ContDiffOn ℝ k (onSphere fun t q => (g t (f t q)).val) regularLabels := by
  let F := fun z : ℝ × Atlas.X => (z.1,onSphere (fun t q => (f t q).val) z)
  have hF : ContDiffOn ℝ k F regularLabels := contDiffOn_fst.prodMk (hf k)
  have hv (t : ℝ) (q : Label) : F (t,q.val) = (t,(f t q).val) :=
    Prod.ext rfl (onSphere_eq (fun s y => (f s y).val) t q)
  have hm : Set.MapsTo F regularLabels regularLabels := by
    rintro ⟨t,x⟩ hx
    let q : Label := ⟨x,hx.2⟩
    change F (t,q.val) ∈ regularLabels
    rw [hv]
    exact ⟨hx.1,(f t q).property⟩
  apply ((hg k).comp hF hm).congr
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  change onSphere _ (t,q.val) = onSphere _ (F (t,q.val))
  rw [hv,onSphere_eq,onSphere_eq]

theorem smooth_trans {A B : ℝ → Label ≃ Label}
    (hA : SmoothForward A ∧ SmoothInverse A) (hB : SmoothForward B ∧ SmoothInverse B) :
    SmoothForward (fun t => (A t).trans (B t)) ∧ SmoothInverse (fun t => (A t).trans (B t)) :=
  ⟨compose_on_sphere (f:=fun t q => A t q) (g:=fun t q => B t q) hA.1 hB.1,
   compose_on_sphere (f:=fun t q => (B t).symm q) (g:=fun t q => (A t).symm q) hB.2 hA.2⟩

def ramp (t : ℝ) := Real.smoothTransition (t-1)

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem ramp_left {t : ℝ} (h : t ≤ 1) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_right {t : ℝ} (h : 2 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)


variable {l r : Atlas.X → ℝ} (L : TiltFamily l) (R : TiltFamily r)

def tiltedAtlas (A : ℝ → Label ≃ Label) (t : ℝ) :=
  ((A t).trans (L.map (1-ramp t))).trans (R.map (ramp t))

theorem tiltedAtlas_smooth {A : ℝ → Label ≃ Label} (hA : SmoothForward A ∧ SmoothInverse A) :
    SmoothForward (tiltedAtlas L R A) ∧ SmoothInverse (tiltedAtlas L R A) := by
  have h : ContDiff ℝ ∞ (fun t => 1-ramp t) := contDiff_const.sub ramp_smooth
  exact smooth_trans (smooth_trans hA
    ⟨L.forward _ h,L.inverse _ h⟩) ⟨R.forward _ ramp_smooth,R.inverse _ ramp_smooth⟩

theorem tilted_left (A : ℝ → Label ≃ Label) {t : ℝ} (ht : t ≤ 1) (q : Label) :
    tiltedAtlas L R A t q = End8.spinI (-l (A t q).val) (A t q) := by
  simp only [tiltedAtlas,Equiv.trans_apply,ramp_left ht,sub_zero,
    L.eq 1 (by norm_num),R.eq 0 (by norm_num),one_mul,zero_mul,neg_zero,End8.spinI_zero]

theorem tilted_right (A : ℝ → Label ≃ Label) {t : ℝ} (ht : 2 ≤ t) (q : Label) :
    tiltedAtlas L R A t q = End8.spinI (-r (A t q).val) (A t q) := by
  simp only [tiltedAtlas,Equiv.trans_apply,ramp_right ht,sub_self,
    L.eq 0 (by norm_num),R.eq 1 (by norm_num),one_mul,zero_mul,neg_zero,End8.spinI_zero]

end Twisted.Glide

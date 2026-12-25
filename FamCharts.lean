import FamCocycle

/-! Produce chart velocities for any smooth angular family and a nonsingular
spin flow. Differentiate the inverse on the two curves through the point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace Twisted.Glide
open Hopf AngularCharts Atlas Filter Topology

variable {A : ℝ → Label ≃ Label}
private def guide (A : ℝ → Label ≃ Label) : Cylinder :=
  { Hopf.cylinder with
    chart := fun t q => chart (A t q)
    point := fun t q => point (Real.tan (t/2)) (A t q) }

private theorem charts (A : ℝ → Label ≃ Label) :
    AngularCharts (guide A) A := ⟨fun _ _ _ => .refl _ _⟩

def push (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :=
  fderiv ℝ (fixedMap A (chart (A t q))) (t,q.val)

def pull (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :=
  fderiv ℝ (inverseMap A (chart (A t q))) ((guide A).point t q)

theorem along_path (ha : SmoothForward A) (hi : SmoothInverse A)
    {τ : ℝ → ℝ} {σ : ℝ → Label} {s t : ℝ} {q : Label} {v : ℝ × X}
    (hs : HasDerivAt (fun u => (τ u, (σ u).val)) v s)
    (ht : regular t) (he : τ s = t) (hq : σ s = q) :
    HasDerivAt (fun u => parameter (chart (A t q)) (τ u,(A (τ u) (σ u)).val))
      (push A t q v) s ∧ pull A t q (push A t q v) = v := by
  subst t q
  let c := chart (A (τ s) (σ s))
  let b := guide A
  have ho : overlap (b.chart (τ s) (σ s)) c (b.point (τ s) (σ s)) := overlap_refl _ _
  have hw : w (b.point (τ s) (σ s)) ≠ 0 := (charts A).nonzero (q:=σ s) ht (.refl _ _)
  have hx : (τ s,(σ s).val) ∈ frameDomain b c := ⟨σ s,rfl,ht,ho⟩
  have hD := (((charts A).fixedMap_smooth ha hx).differentiableAt (by simp)).hasFDerivAt
  have hd := hD.comp_hasDerivAt (f := fun u => (τ u,(σ u).val)) s hs
  have hp : HasDerivAt (fun u => parameter c (τ u,(A (τ u) (σ u)).val))
      (push A (τ s) (σ s) v) s := by
    simpa only [Function.comp_def,fixedMap_eq] using hd
  refine ⟨hp,?_⟩
  obtain ⟨he,hn⟩ := (charts A).fixedMap_rep ht ho
  change fixedMap A c _ = chartChange c c (b.point (τ s) (σ s)) at he
  rw [chartChange_refl,id_eq] at he
  have hi' := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt
  have hi'' : HasFDerivAt (inverseMap A c) (pull A (τ s) (σ s))
      (fixedMap A c (τ s,(σ s).val)) := by rw [he]; exact hi'
  have hcomp := hi''.comp_hasDerivAt s hd
  have hv : ContinuousAt (fun u => (A (τ u) (σ u)).val) s := by
    simpa only [Function.comp_def,forwardExt_eq] using
      ((forwardExt_smooth ha ht (σ s)).continuousAt.comp
        (f := fun u => (τ u,(σ u).val)) hs.continuousAt)
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp hv).eventually_ne hn
  apply HasDerivAt.unique _ hs
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.fst.eventually (Ioo_mem_nhds ht.1 ht.2),h₁] with u hu hcu
  simp only [Function.comp_apply,fixedMap_eq]
  exact ((charts A).inverseMap_recover (q:=σ u) (c:=c) (t:=τ u) hu
    (parameter_rep (c:=c) (q:=A (τ u) (σ u)) hu hcu)).symm

theorem minor (u v x : X) (F : X →L[ℝ] ℝ × X)
    (hu : F u = (1,0)) (hv : F v = (0,x)) (hx : x ≠ 0) :
    ∃ i j, u i * v j ≠ u j * v i := by
  by_contra! h
  have hu' : u ≠ 0 := by
    intro he
    simp [he] at hu
    exact zero_ne_one (congrArg Prod.fst hu : (0:ℝ) = 1)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
  have he : (u i) • v = (v i) • u := by
    funext j
    exact (h i j).trans (mul_comm _ _)
  have hh := congrArg F he
  rw [map_smul,map_smul,hu,hv] at hh
  have h₂ : u i • x = 0 := by simpa using congrArg Prod.snd hh
  exact hx ((smul_eq_zero.mp h₂).resolve_left hi)

end Twisted.Glide
end

import FamBandPath
import FamBandIntegral

/-!
# Smooth dependence of the complete autonomous flow

Solve on [0,1] after rescaling time. The path equation has invertible
linearization at time zero. The group law then gives smoothness at all
times without any uniformity assumption on the local inverse theorem.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000
namespace Twisted.Resonant.Flow
open Set Filter Topology
open scoped ContDiff

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem undo {g : B → B} {u : E → B} (a : E) (hu : Continuous u)
    (hg : ContDiff ℝ ∞ g) (hd : HasFDerivAt g (ContinuousLinearMap.id ℝ B) (u a))
    (h : ContDiff ℝ ∞ (g ∘ u)) : ContDiffAt ℝ ∞ u a := by
  have hd' : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ B) : B →L[ℝ] B) (u a) := hd
  have h₀ : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hg' := hg.contDiffAt (x := u a)
  have hi := hg'.to_localInverse hd' h₀
  apply (hi.comp a h.contDiffAt).congr_of_eventuallyEq
  have he := (hg'.hasStrictFDerivAt' hd' h₀).eventually_left_inverse
  exact (hu.continuousAt (x := a)).eventually (he.mono (fun _ hx => hx.symm))

private theorem implicit_path {V : B → B} (hV : ContDiff ℝ ∞ V)
    {U : ℝ × E → B} (hc : Continuous U)
    {A : E → B} (ha : ContDiff ℝ ∞ A)
    (he : ∀ q, U q - q.1 • V (U q) = A q.2) (x : E) :
    ContDiffAt ℝ ∞ U (0,x) := by
  let b := U (0,x)
  let g := fun q : ℝ × B => (q.1,q.2 - q.1 • (V q.2 - V b))
  let u := fun q : ℝ × E => (q.1,U q)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk (contDiff_snd.sub
      (contDiff_fst.smul ((hV.comp contDiff_snd).sub contDiff_const)))
  have hu : Continuous u := continuous_fst.prodMk hc
  have hf : ContDiff ℝ ∞ (g ∘ u) := by
    have hfun : g ∘ u = fun q => (q.1,A q.2 + q.1 • V b) := by
      funext q
      simp only [Function.comp_apply,g,u,smul_sub,← he q]
      congr 1
      abel
    rw [hfun]
    exact contDiff_fst.prodMk ((ha.comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × B)) (u (0,x)) := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ B).hasFDerivAt (x := ((0:ℝ),b))
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ B).hasFDerivAt (x := ((0:ℝ),b))
    have h₃ := ((hV.differentiable (by simp) b).hasFDerivAt.comp ((0:ℝ),b) (f := ContinuousLinearMap.snd ℝ ℝ B) h₂).sub_const (V b)
    have hd' := h₁.prodMk (h₂.sub (h₁.smul h₃))
    convert hd' using 1
    ext z <;> simp
  exact (undo (0,x) hu hg hd hf).snd

variable {v : E → E} [CompleteSpace E]

theorem smooth_zero (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (x : E) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) (0,x) := by
  let f : C(E,E) := ⟨v,(hv 0).continuous⟩
  have h : ContDiff ℝ ∞ (fun y : Segment E => f.comp y) :=
    contDiff_infty.mpr (fun k => smooth_post k f hv)
  have hpath := implicit_path (V := (integrate (E := E)) ∘ f.comp)
    (A := ContinuousLinearMap.const ℝ (M := E) (Icc (0:ℝ) 1))
    ((integrate (E := E)).contDiff.comp h) F.path_continuous
    (ContinuousLinearMap.const ℝ (M := E) (Icc (0:ℝ) 1)).contDiff
    (F.path_integral f.continuous) x
  let e : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  have he : (fun q : ℝ × E => F.G q.1 q.2) =
      (ContinuousMap.evalCLM ℝ e) ∘ F.path := by
    funext q
    change F.G q.1 q.2 = F.G (q.1*1) q.2
    rw [mul_one]
  rw [he]
  exact (ContinuousMap.evalCLM ℝ e).contDiff.contDiffAt.comp _ hpath


theorem smooth_fixed (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (t : ℝ) (n : ℕ) :
    ContDiff ℝ n (F.G t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let S := {s : ℝ | ContDiffAt ℝ n (F.G s) x}
  let G := fun q : ℝ × E => F.G q.1 q.2
  have hG : Continuous G := F.joint.comp (continuous_snd.prodMk continuous_fst)
  have hf {s t : ℝ} (h : ContDiffAt ℝ n G (s-t,F.G t x)) (ht : t ∈ S) : s ∈ S := by
    have he : F.G s = G ∘ fun y => (s-t,F.G t y) := by
      funext y
      simp [G, ← F.add]
    change ContDiffAt ℝ n (F.G s) x
    rw [he]
    exact h.comp x (contDiffAt_const.prodMk ht)
  have hnear (r : ℝ) : ∀ᶠ s in 𝓝 r, s ∈ S ↔ r ∈ S := by
    have hr : ContDiffAt ℝ n G (0,F.G r x) :=
      (F.smooth_zero hv _).of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))
    have he := hr.eventually (by simp)
    have h₁ : Tendsto (fun s => (s-r,F.G r x)) (𝓝 r) (𝓝 (0,F.G r x)) := by
      have hh : Continuous (fun s : ℝ => (s-r,F.G r x)) :=
        (continuous_id.sub continuous_const).prodMk continuous_const
      simpa using hh.tendsto r
    have h₂ : Tendsto (fun s => (r-s,F.G s x)) (𝓝 r) (𝓝 (0,F.G r x)) := by
      have hh : Continuous (fun s => (r-s,F.G s x)) :=
        (continuous_const.sub continuous_id).prodMk (hG.comp (continuous_id.prodMk continuous_const))
      simpa using hh.tendsto r
    filter_upwards [h₁.eventually he,h₂.eventually he] with s hs hs'
    exact ⟨hf hs',hf hs⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun r hr =>
    (hnear r).mono (fun _ hh => hh.mpr hr)
  have hc : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun r hr =>
    (hnear r).mono (fun _ hh => mt hh.mp hr))
  have h₀ : 0 ∈ S := by
    change ContDiffAt ℝ n (F.G 0) x
    rw [show F.G 0 = id from funext F.start]
    exact contDiffAt_id
  have he := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨0,h₀⟩
  exact show t ∈ S by rw [he]; trivial

theorem smooth (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) :
    ContDiff ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  have hs := F.smooth_zero hv (F.G t x)
  have hc : ContDiff ℝ ∞ (F.G t) := contDiff_infty.mpr (F.smooth_fixed hv t)
  have he : (fun q : ℝ × E => F.G q.1 q.2) =
      (fun q : ℝ × E => F.G q.1 q.2) ∘ fun q => (q.1-t,F.G t q.2) := by
    funext q; simp [← F.add]
  have hh : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1-t,F.G t q.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk (hc.comp contDiff_snd)
  have hG : ContDiffAt ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) (t-t,F.G t x) := by simpa using hs
  rw [he]
  exact hG.comp (t,x) hh.contDiffAt
end Twisted.Resonant.Flow
end

import FamMetricCartesian
/-! The smooth round background on the complete twisted bundle.  The
definition changes the open-cylinder representative only on the two
exceptional orbits.  The smoothness proof uses the nonsingular expression
of FamMetricCartesian, including at the zero fiber coordinate itself. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped ContDiff Topology ComplexConjugate
local notation "E" => Atlas.X

open Geo (roundCylinder roundCylinder_compatible roundCylinder_symmetric roundCylinder_regular
  roundCylinder_definite)

def vertical (c : Chart) (p : E) : ℝ :=
  if c.2 then (End8.Core.D c p ^ 2)⁻¹ else End8.Core.D c p ^ 2

theorem vertical_pos (c : Chart) (p : E) : 0 < vertical c p := by
  have hh := D_pos c p
  unfold vertical
  split <;> positivity

def extended : Atlas.Tensor := fun c p i j =>
  if w p = 0 then
    if i = j then (if i < 2 then 1 / End8.Core.D c p ^ 4 else 4 * vertical c p)
    else 0
  else roundCylinder c p i j

theorem extended_regular (c : Chart) {p : E} (hw : w p ≠ 0) :
    extended c p = roundCylinder c p := by
  funext i j
  simp [extended,hw]

theorem eval_regular (c : Chart) {p : E} (hw : w p ≠ 0) (u v : E) :
    eval extended c p u v = eval roundCylinder c p u v := by
  unfold eval
  rw [extended_regular c hw]

theorem eval_core (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    eval extended c p u u = (u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4 +
      4 * vertical c p * (u 2 ^ 2 + u 3 ^ 2) := by
  simp [eval,Fin.sum_univ_four,extended,hw,show (0 : I4) < 2 by decide,
    show (1 : I4) < 2 by decide,show ¬ (3 : I4) < 2 by decide]
  ring

theorem symmetric (c : Chart) (p : E) (i j : I4) : extended c p i j = extended c p j i := by
  by_cases hw : w p = 0
  · by_cases h : i = j
    · rw [h]
    · simp [extended,hw,h,Ne.symm h]
  · rw [extended_regular c hw,roundCylinder_symmetric]

theorem definite (c : Chart) (p u : E) (hu : u ≠ 0) : 0 < eval extended c p u u := by
  by_cases hw : w p = 0
  · rw [eval_core c hw]
    have hd := D_pos c p
    have hv := vertical_pos c p
    by_cases h : 0 < u 0 ^ 2 + u 1 ^ 2
    · positivity
    · have h' : 0 < u 2 ^ 2 + u 3 ^ 2 := by
        by_contra h'
        apply hu
        funext i
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),
          sq_nonneg (u 2),sq_nonneg (u 3)]
      positivity
  · rw [eval_regular c hw]
    exact roundCylinder_definite c hw hu

theorem cart_core (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    eval extended c p u u = cart c p u := by
  have hy : fiberSquare c p = 0 := by simp [fiberSquare,hw]
  have hf : fiberSquare c (pack (z p) (w u)) = vertical c p * (u 2 ^ 2 + u 3 ^ 2) := by
    simp only [fiberSquare,pack_z,pack_w,vertical,D_sq]
    split <;> rw [Complex.normSq_apply (w u),w] <;> dsimp <;> ring
  rw [eval_core c hw,cart,B_zero c hw,hy,B_deriv_zero c hw,B_norm,hf]
  norm_num [denom,σ₀,σ₂,mul_assoc]

theorem length_smooth (c : Chart) (u : E) :
    ContDiff ℝ ∞ (fun p => eval extended c p u u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hw : w p = 0
  · have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    apply (cart_smooth c u).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (a := chartDepth c p) (b := 1) (by rw [chartDepth_zero c hw]; norm_num))]
      with x h
    by_cases hx : w x = 0
    · exact cart_core c hx u
    · exact (eval_regular c hx u u).trans (cart_eq c hx h u)
  · have hh : ContDiffAt ℝ ∞ (fun x => eval roundCylinder c x u u) p := by
      unfold eval
      refine ContDiffAt.sum ?_
      intro i _
      refine ContDiffAt.sum ?_
      intro j _
      exact ((roundCylinder_regular c hw i j).mul contDiffAt_const).mul contDiffAt_const
    apply hh.congr_of_eventuallyEq
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with x hx
    exact eval_regular c hx u u

private theorem basis_eval (c : Chart) (p : E) (i j : I4) :
    eval extended c p (Atlas.e i) (Atlas.e j) = extended c p i j := by
  simp [eval,Atlas.e,mul_ite]

theorem smooth (c : Chart) (i j : I4) : ContDiff ℝ ∞ (fun p => extended c p i j) := by
  let u := Atlas.e i
  let v := Atlas.e j
  let a := frameMix u v 1 1
  have he : (fun p => extended c p i j) = (fun p =>
      (eval extended c p a a - eval extended c p u u - eval extended c p v v) / 2) := by
    funext p
    unfold a u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,symmetric c p j i]
    ring
  rw [he]
  exact (((length_smooth c a).sub (length_smooth c u)).sub (length_smooth c v)).div_const _

private theorem continuous_eval (c : Chart) :
    Continuous (fun t : E × E × E => eval extended c t.1 t.2.1 t.2.2) := by
  unfold eval
  refine continuous_finset_sum _ ?_
  intro i _
  refine continuous_finset_sum _ ?_
  intro j _
  exact (((smooth c i j).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))

private theorem regular_dense (p : E) {f g : E → ℝ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (he : ∀ᶠ q in 𝓝 p, w q ≠ 0 → f q = g q) : f p = g p := by
  by_cases hw : w p = 0
  · let γ : ℝ → E := fun s => p + s • Atlas.e 2
    have hγ : Continuous γ := by unfold γ; fun_prop
    have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 p) := by
      have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [γ] using ht'
    apply tendsto_nhds_unique ((hf.tendsto.comp ht).congr' _) (hg.tendsto.comp ht)
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with s h hs
    apply h
    intro hh
    have h2 : p 2 = 0 := congrArg Complex.re hw
    have hx : (γ s) 2 = 0 := congrArg Complex.re hh
    exact hs (by simpa [γ,Atlas.e,h2] using hx)
  · exact he.self_of_nhds hw

private theorem eval_path (c : Chart) (p : E) (f g h : E → E)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p) :
    ContinuousAt (fun x => eval extended c (f x) (g x) (h x)) p :=
  (continuous_eval c).continuousAt.comp (f := fun x => (f x,g x,h x))
    (hf.prodMk (hg.prodMk hh))

theorem compatible : Compatible extended := by
  constructor
  · intro a b p hz u v
    have hh := changeBase_smooth b hz
    have hd := (hh.fderiv_right (m := ∞) (by simp)).continuousAt
    refine regular_dense p (eval_path (a,b) p id (fun _ => u) (fun _ => v)
      continuousAt_id continuousAt_const continuousAt_const)
      (eval_path (!a,b) p (changeBase b) (fun x => fderiv ℝ (changeBase b) x u)
        (fun x => fderiv ℝ (changeBase b) x v) hh.continuousAt
        (hd.clm_apply continuousAt_const) (hd.clm_apply continuousAt_const)) ?_
    · filter_upwards [z_smooth.continuous.continuousAt.eventually_ne hz] with q h
      intro hw
      simp only [id_eq]
      have h' := (Hopf.regular_iff (SamePoint.base a b q h)).mp hw
      rw [eval_regular _ hw,eval_regular _ h']
      exact roundCylinder_compatible.1 a b q h u v
  · intro a b p hw u v
    have h' := (Hopf.regular_iff (SamePoint.fiber a b p hw)).mp hw
    rw [eval_regular _ hw,eval_regular _ h']
    exact roundCylinder_compatible.2 a b p hw u v

theorem variation : Atlas.Variation extended :=
  ⟨fun c i j => contDiff_infty.mp (smooth c i j),symmetric,compatible⟩

theorem metric : Atlas.IsMetric extended (Atlas.inverseField extended) :=
  variation.toMetric definite

theorem represents : Geo.Represents extended Geo.Koszul.back := by
  intro t ht q
  rw [← Geo.atlasMatrix_round ht q]
  have hw : w (Relabel.cylinder.point t q) ≠ 0 :=
    point_nonzero (ρ_pos ht) (Relabel.shift t q)
  ext i j
  rw [Geo.atlasMatrix,Geo.atlasMatrix,Matrix.of_apply,Matrix.of_apply,eval_regular _ hw]

theorem family_represents (δ s : ℝ) : Geo.Represents (Atlas.family extended (First9.h₁ δ) 0 s)
    (Geo.roundLine δ s) := by
  rw [Geo.roundLine_eq]
  exact fun t ht q => Geo.atlasMatrix_family_of_round ht q _ (represents t ht q) δ s

theorem family_metric (δ : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, |s| < radius →
      Atlas.IsMetric (Atlas.family extended (First9.h₁ δ) 0 s)
        (Atlas.inverseField (Atlas.family extended (First9.h₁ δ) 0 s)) :=
  metric.open_family (First9.h₁_variation δ) Atlas.zero_variation

end Twisted.RoundAtlas
end

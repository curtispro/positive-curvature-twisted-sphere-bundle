import FamRealMetricGerm

/-! Construction of the smooth nonround background. The assignments
    in the model record use the deformed coframe and the spin label
    read back through the selected twisted atlas. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology Background
open scoped ContDiff

section Compatibility
variable {g : Atlas.Tensor}
private theorem basis_eval (c : Chart) (p : X) (i j : I4) :
    eval g c p (Atlas.e i) (Atlas.e j) = g c p i j := by
  simp [eval,Atlas.e,mul_ite]

theorem polarize (hs : ∀ c x i j, g c x i j = g c x j i)
    (h : ∀ c u, ContDiff ℝ ∞ (fun x => eval g c x u u)) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun p => g c p i j) := by
  let u := Atlas.e i
  let v := Atlas.e j
  let a := frameMix u v 1 1
  have he : (fun p => g c p i j) = (fun p =>
      (eval g c p a a - eval g c p u u - eval g c p v v) / 2) := by
    funext p
    unfold a u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,hs c p j i]
    ring
  rw [he]
  exact (((h c a).sub (h c u)).sub (h c v)).div_const _

private theorem continuous_eval (h : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j)) (c : Chart) :
    Continuous (fun t : X × X × X => eval g c t.1 t.2.1 t.2.2) := by
  unfold eval
  refine continuous_finset_sum _ ?_
  intro i _
  refine continuous_finset_sum _ ?_
  intro j _
  exact (((h c i j).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))

private theorem regular_dense (p : X) {f g : X → ℝ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (he : ∀ᶠ q in 𝓝 p, w q ≠ 0 → f q = g q) : f p = g p := by
  by_cases hw : w p = 0
  · let γ : ℝ → X := fun s => p + s • Atlas.e 2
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

private theorem eval_path (h₀ : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j))
    (c : Chart) (p : X) (f v h : X → X)
    (hf : ContinuousAt f p) (hv : ContinuousAt v p) (hh : ContinuousAt h p) :
    ContinuousAt (fun x => eval g c (f x) (v x) (h x)) p :=
  (continuous_eval h₀ c).continuousAt.comp (f := fun x => (f x,v x,h x))
    (hf.prodMk (hv.prodMk hh))

theorem compatible_of_regular {k : Atlas.Tensor}
    (hs : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j))
    (hk : Compatible k) (he : ∀ c x, w x ≠ 0 → ∀ u v, eval g c x u v = eval k c x u v) :
    Compatible g := by
  constructor
  · intro a b p hz u v
    have hh := changeBase_smooth b hz
    have hd := (hh.fderiv_right (m := ∞) (by simp)).continuousAt
    refine regular_dense p (eval_path hs (a,b) p id (fun _ => u) (fun _ => v)
      continuousAt_id continuousAt_const continuousAt_const)
      (eval_path hs (!a,b) p (changeBase b) (fun x => fderiv ℝ (changeBase b) x u)
        (fun x => fderiv ℝ (changeBase b) x v) hh.continuousAt
        (hd.clm_apply continuousAt_const) (hd.clm_apply continuousAt_const)) ?_
    · filter_upwards [z_smooth.continuous.continuousAt.eventually_ne hz] with q h
      intro hw
      simp only [id_eq]
      have h' := (Hopf.regular_iff (SamePoint.base a b q h)).mp hw
      rw [he _ _ hw,he _ _ h']
      exact hk.1 a b q h u v
  · intro a b p hw u v
    have h' := (Hopf.regular_iff (SamePoint.fiber a b p hw)).mp hw
    rw [he _ _ hw,he _ _ h']
    exact hk.2 a b p hw u v
end Compatibility

variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
    (he : Ends A G) (hg : Strict G) (hε : 0 < ε) (hb : 0 < b)

include ha hi he hg hε hb in
theorem length_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => eval (metric G A ε b) c x v v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hw : w x = 0
  · apply (cart_smooth ha G hi hε hb c v).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds
      (show chartDepth c x < 1/2 by rw [chartDepth_zero c hw]; norm_num))] with y hy
    exact cart_eq hi he hg ε b c hy v
  · unfold eval
    refine ContDiffAt.sum ?_
    intro i _
    refine ContDiffAt.sum ?_
    intro j _
    exact ((contDiffAt_infty.mpr (regular_smooth ha G hi hε hb c hw i j)).mul
      contDiffAt_const).mul contDiffAt_const

include ha hi he hg hε hb in
theorem variation : Variation (metric G A ε b) := by
  have hs := polarize (symmetric G A ε b) (length_smooth ha hi he hg hε hb)
  refine ⟨fun c i j => contDiff_infty.mp (hs c i j),symmetric G A ε b,
    compatible_of_regular hs (Mix.pullback_compatible hi (forms G ε b)) ?_⟩
  intro c x hw v w
  rw [eval_regular _ _ _ _ c hw,Mix.eval_pullback A _ c hw]

include ha hf hi he hg hε hb in
theorem isMetric : Atlas.IsMetric (metric G A ε b) (Atlas.inverseField (metric G A ε b)) :=
  (variation ha hi he hg hε hb).toMetric (definite ha hf hi he hg ε b)

def model {D : Data} (N : ℕ) (hN : 2 ≤ N)
    (hD : D.g = metric G A ε b) (hC : D.b = Glide.cylinder ha p hf hi)
    (he' : Ends A G) (hg' : Strict G) (hε' : 0 < ε) (hb' : 0 < b) :
    Background.Model D where
  inv := inverseField (metric G A ε b)
  initial := by rw [hD]; exact isMetric ha hf hi he' hg' hε' hb'
  N := N
  large := hN
  latitudeCut := fun θ => cap a (Real.sin θ ^ 2)
  ψ := Profile.psi
  ε := ε
  width := b
  εpos := hε'
  width_pos := hb'
  mix := ramp
  component := fun t q v => G.components q (Glide.pull A t q v)
  metricFormula := by
    intro t q v ht
    rw [hD,hC,read ha G hf hi ε b ht q,forms_squared _ _ _ ht q]
  flatPair := by
    intro t q u v ht
    rw [hC]
    exact G.flatPair ha hf hi ht q u v

end Twisted.Metric10
end


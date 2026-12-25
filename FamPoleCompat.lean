import FamPoleCartesian

/- Compatibility of the band tensor on every overlap, including points
   of the two cores. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
open scoped ContDiff
local notation "E" => Atlas.X

theorem dense_compatible {g : Tensor}
    (hg : ∀ c i j, ContDiff ℝ ∞ (fun p => g c p i j))
    (he : ∀ {c d : Chart} {x : E}, w x ≠ 0 → overlap c d x → ∀ u v,
      eval g c x u v = eval g d (chartChange c d x)
        (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v)) :
    Compatible g := by
  have hd (c : Chart) : Continuous (fun t : E × E × E => eval g c t.1 t.2.1 t.2.2) := by
    unfold eval
    refine continuous_finset_sum _ ?_
    intro i _
    refine continuous_finset_sum _ ?_
    intro j _
    exact (((hg c i j).continuous.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  constructor
  · intro a b p hz u v
    have h (x : E) (h₁ : Atlas.z x ≠ 0) (h₂ : w x ≠ 0) :
        eval g (a,b) x u v = eval g (!a,b) (changeBase b x)
          (fderiv ℝ (changeBase b) x u) (fderiv ℝ (changeBase b) x v) := by
      have ho : chartChange (a,b) (!a,b) = changeBase b := by
        funext y; cases a <;> simp [chartChange,acrossBase,acrossFiber]
      simpa only [ho] using he h₂ (samePoint_iff_change.mp (SamePoint.base a b x h₁)).1 u v
    by_cases hw : w p = 0
    · let γ : ℝ → E := fun s => p + s • Atlas.e 2
      have hγ : Continuous γ := by unfold γ; fun_prop
      have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 p) := by
        have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa [γ] using ht'
      have h₁ := changeBase_smooth b hz
      have h₂ := (h₁.fderiv_right (m := ∞) (by simp)).continuousAt
      have h₃ := (hd (a,b)).continuousAt.comp (x:=p) (f:=fun x => (x,u,v))
        (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
      have h₄ := (hd (!a,b)).continuousAt.comp (x:=p) (f:=fun x =>
        (changeBase b x,fderiv ℝ (changeBase b) x u,fderiv ℝ (changeBase b) x v))
        (h₁.continuousAt.prodMk ((h₂.clm_apply continuousAt_const).prodMk
          (h₂.clm_apply continuousAt_const)))
      apply tendsto_nhds_unique ((h₃.tendsto.comp ht).congr' _) (h₄.tendsto.comp ht)
      filter_upwards [ht.eventually (z_smooth.continuous.continuousAt.eventually_ne hz),
        self_mem_nhdsWithin] with s h' hs
      apply h _ h'
      intro hh
      have h2 : p 2 = 0 := congrArg Complex.re hw
      have hx : (γ s) 2 = 0 := congrArg Complex.re hh
      exact hs (by simpa [γ,Atlas.e,h2] using hx)
    · exact h p hz hw
  · intro a b x hw u v
    have ho : chartChange (a,b) (a,!b) = changeFiber := by
      funext y; cases b <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [ho] using he hw (samePoint_iff_change.mp (SamePoint.fiber a b x hw)).1 u v

namespace Bundle
variable (f : Bundle) (L : ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ)

include ha in
theorem variation : Atlas.Variation (f.tensor L a p) := by
  refine ⟨fun c i j => contDiff_infty.mp (f.tensor_smooth L ha p c i j),
    f.symmetric L a p, dense_compatible (f.tensor_smooth L ha p) ?_⟩
  intro c d x hw h u v
  have hx := (Hopf.regular_iff h.samePoint).mp hw
  rw [f.eval_regular L a p c hw,f.eval_regular L a p d hx,
    Lift.angular_change _ _ hw h,Lift.angular_change _ _ hw h,time_eq h.samePoint,
    labelValue_eq h.samePoint]

end Bundle
end Twisted.Schedule.Spin.BandJet
end

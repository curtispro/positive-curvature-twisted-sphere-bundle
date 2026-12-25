import Mathlib

/-!
# An autonomous flow on a complete normed space

A uniform bound on a Lipschitz vector field permits arbitrarily long
Picard intervals. Uniqueness identifies the local solutions on overlaps.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Resonant
open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flow (v : E → E) where
  G : ℝ → E → E
  start : ∀ x, G 0 x = x
  joint : Continuous fun p : E × ℝ => G p.2 p.1
  ode : ∀ x t, HasDerivAt (fun s => G s x) (v (G t x)) t
  unique : ∀ (x : E) (g : ℝ → E), g 0 = x → (∀ t, HasDerivAt g (v (g t)) t) →
    ∀ t, g t = G t x

namespace Flow

variable {v : E → E} {K B : ℝ≥0}

section
variable [CompleteSpace E]

private theorem local_flow (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ B)
    (x : E) (T : ℝ) (ht : 0 < T) :
    ∃ F : E × ℝ → E,
      (∀ y ∈ closedBall x 1, F (y,0) = y ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun u => F (y,u)) (v (F (y,t))) t) ∧
      ContinuousOn F (closedBall x 1 ×ˢ Icc (-T) T) := by
  let a : ℝ≥0 := ⟨B*T+1,by positivity⟩
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ => v) t₀ x a 1 B K := by
    refine ⟨fun _ _ => hv.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ y _ => hb y,?_⟩
    simp [a,t₀]
  obtain ⟨F,hF,hc⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨F,fun y hy => ⟨(hF y hy).1,fun t h => ?_⟩,hc⟩
  exact ((hF y hy).2 t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

theorem exists_flow (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ B) :
    Nonempty (Flow v) := by
  choose F hF hc using local_flow hv hb
  let G := fun (t : ℝ) (x : E) => F x (|t|+1) (by positivity) (x,t)
  have he (x : E) (T : ℝ) (ht : 0 < T) (y : E) (hy : y ∈ closedBall x 1)
      (t : ℝ) (hs : t ∈ Ioo (-T) T) : G t y = F x T ht (y,t) := by
    let s := min T (|t|+1)
    have sh : 0 < s := by unfold s; positivity
    have lt₁ : s ≤ T := min_le_left _ _
    have lt₂ : s ≤ |t|+1 := min_le_right _ _
    have ht' : t ∈ Ioo (-s) s := abs_lt.mp (lt_min (abs_lt.mpr hs) (by linarith))
    have hf := hF y (|t|+1) (by positivity) y (mem_closedBall_self zero_le_one)
    have hg := hF x T ht y hy
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ => v) (s := fun _ => univ) (K := K) (a := -s) (b := s)
      (t₀ := 0) (f := fun u => F y (|t|+1) (by positivity) (y,u))
      (g := fun u => F x T ht (y,u))
      (fun _ _ => hv.lipschitzOnWith) ⟨by linarith,sh⟩ _ _ (hf.1.trans hg.1.symm) ht'
    · exact fun u hu => ⟨hf.2 u (Ioo_subset_Ioo (neg_le_neg lt₂) lt₂ hu),trivial⟩
    · exact fun u hu => ⟨hg.2 u (Ioo_subset_Ioo (neg_le_neg lt₁) lt₁ hu),trivial⟩
  have hzero (x : E) : G 0 x = x :=
    (hF x (|0|+1) (by positivity) x (mem_closedBall_self zero_le_one)).1
  have hder (x : E) (t : ℝ) :
      HasDerivAt (fun u => G u x) (v (G t x)) t := by
    have hpos : 0 < |t|+1 := by positivity
    have hs := abs_lt.mp (show |t| < |t|+1 by linarith)
    apply ((hF x (|t|+1) hpos x (mem_closedBall_self zero_le_one)).2 t hs).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact he x _ hpos x (mem_closedBall_self zero_le_one) u hu
  refine ⟨G,hzero,continuous_iff_continuousAt.mpr ?_,hder,?_⟩
  · rintro ⟨x,t⟩
    have hpos : 0 < |t|+1 := by positivity
    have hs := abs_lt.mp (show |t| < |t|+1 by linarith)
    have hh : closedBall x 1 ×ˢ Ioo (-(|t|+1)) (|t|+1) ∈ 𝓝 (x,t) :=
      prod_mem_nhds (closedBall_mem_nhds x zero_lt_one) (Ioo_mem_nhds hs.1 hs.2)
    apply ((hc x (|t|+1) hpos).continuousAt (mem_of_superset hh
      (prod_mono Subset.rfl Ioo_subset_Icc_self))).congr_of_eventuallyEq
    filter_upwards [hh] with q hq
    exact he x _ hpos q.1 hq.1 q.2 hq.2
  · intro x g hg hd t
    exact congrFun (ODE_solution_unique_univ
      (v := fun _ => v) (s := fun _ => univ) (f := g) (g := fun u => G u x)
      (fun _ => hv.lipschitzOnWith) (fun s => ⟨hd s,trivial⟩)
      (fun s => ⟨hder x s,trivial⟩) (hg.trans (hzero x).symm)) t

end

variable (F : Flow v)

theorem add (s t : ℝ) (x : E) : F.G (s+t) x = F.G s (F.G t x) := by
  apply F.unique _ (fun u => F.G (u+t) x) (by simp) _ s
  intro u
  simpa using (F.ode x (u+t)).scomp u ((hasDerivAt_id' u).add_const t)

theorem continuous (t : ℝ) : Continuous (F.G t) :=
  F.joint.comp (continuous_id.prodMk continuous_const)

theorem stationary {x : E} (hx : v x = 0) (t : ℝ) : F.G t x = x := by
  symm
  exact F.unique x (fun _ => x) rfl (fun t => hx.symm ▸ hasDerivAt_const t x) t

theorem translate (d : E) (hd : ∀ x, v (x+d) = v x) (t : ℝ) (x : E) :
    F.G t (x+d) = F.G t x + d := by
  symm
  refine F.unique _ (fun t => F.G t x + d) (by simp only [F.start]) ?_ t
  intro s
  rw [hd]
  exact (F.ode x s).add_const d
end Flow
end Twisted.Resonant
end

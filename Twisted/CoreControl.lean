import Twisted.CoreTrace
import Twisted.JointSection

/-! The constant is fixed before filling, the neighborhood afterwards. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas
open Filter Topology

def quadraticAt (g h k : Tensor) (c : Chart) (x : Triple) : ℝ :=
  deriv (deriv (frameSection g h k c x)) 0 / 2

variable {g inv h k : Tensor}

theorem quadraticAt_continuous (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames g c) :
    ContinuousAt (quadraticAt g h k c) x :=
  (frameSection_jet_zero hg hh hk c (q := x) (unitFrames_independent hx)).2.2.div_const 2

theorem uniform_quadratic (hg : IsMetric g inv) (hh : Variation h) (hk : Variation k) :
    ∃ D : ℝ, ∀ c x, x ∈ unitFrames g c → |quadraticAt g h k c x| ≤ D := by
  have he (c : Chart) : ∃ D : ℝ, ∀ x ∈ unitFrames g c, ‖quadraticAt g h k c x‖ ≤ D :=
    (hg.compact_unitFrames c).exists_bound_of_continuousOn
      (fun _ hx => (quadraticAt_continuous hg hh hk hx).continuousWithinAt)
  choose m hm using he
  obtain ⟨D,hD⟩ := (Set.finite_range m).bddAbove
  refine ⟨D,fun c x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hm c x hx).trans (hD (Set.mem_range_self c))

def CoreNeighborhood (g h k : Tensor) (L : ℝ) : Prop :=
  ∀ c x, x ∈ unitFrames g c → w x.1 = 0 → normalTrace c x = 1 →
    ∀ᶠ y in 𝓝 x, L + 2 ≤ quadraticAt g h k c y

theorem choose_core_constant (hg : IsMetric g inv) (hh : Variation h)
    {band : Tensor} (hb : Variation band) (C L C₁ : ℝ) :
    ∃ B : ℝ, C₁ + 1 ≤ B ∧
      ∀ {b : Cylinder} {r : OrbitCoordinates b}, Hopf.RadialCharts r →
      ∀ k : Tensor, Variation k → r.CoreFormula g band k C B → CoreNeighborhood g h k L := by
  obtain ⟨D,hD⟩ := uniform_quadratic hg hh (hb.scaled C)
  refine ⟨max (C₁+1) (D+L+3), le_max_left _ _, ?_⟩
  intro b r hr k hk hf c x hx hp ht
  have he : quadraticAt g h k c x =
      quadraticAt g h (scaledTensor C band) c x + max (C₁+1) (D+L+3) :=
    core_trace_gain hr hg hh hb hk hf hx hp ht
  have hl : L+2 < quadraticAt g h k c x := by
    rw [he]
    linarith only [(abs_le.mp (hD c x hx)).1, le_max_right (C₁+1) (D+L+3)]
  filter_upwards [(quadraticAt_continuous hg hh hk hx).eventually (lt_mem_nhds hl)] with y hy
  exact hy.le

end Twisted.Atlas
end

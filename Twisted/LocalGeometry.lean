import Twisted.CoreControl
import Twisted.FixedFrames

/-! The remaining local curvature calculations concern the uncorrected
metric. Bounds for graph coordinates are only required on closed
interior sets. No lower Hessian bound at the two cores is needed. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Motion
open Atlas Filter Topology

variable {d : Data} {k : Tensor} {a : FieldOnCylinder} {L R : ℝ}

/-- The plane coefficients before inserting the second variation. -/
structure Direction {d : Data} {f : Frame} (p : GraphPath d f) (a : FieldOnCylinder)
    (v M B : ℝ) : Prop where
  speedU : ‖p.du‖ ≤ M * p.r
  speedV : ‖p.dv‖ ≤ M * p.r
  lower : ∀ x : ℝ, d.Q p.t p.q ≤ p.r^2*x^2 + 2*v*x + a p.t p.q
  shift : 4 * (a p.t p.q - d.Q p.t p.q) ≤ B^2
  flat : sec d.g (inverseField d.g) (p.frame 0) = 0
  first : ∀ s : ℝ, deriv (p.sectional d.g d.h₁ 0 s) 0 = 0
  second : ∀ s : ℝ, deriv (deriv (p.sectional d.g d.h₁ 0 s)) 0 =
    2 * (p.r^2 + 2*s*v + a p.t p.q*s^2)
  linear : ∀ u, Variation u →
    deriv (sectionalFamily d.g u 0 (p.frame 0)) 0 = d.b.lin u p.t p.q

/-- The estimates in (V), the core flat classification, and the
normal-plane calculation around each regular flat. -/
structure LocalGeometry (d : Data) (a : FieldOnCylinder) (L : ℝ) : Prop where
  positive : 0 < L
  lower : ∀ t q, regular t → d.Q t q ≤ a t q
  variation : ∀ c x, x ∈ unitFrames d.g c →
    (deriv (frameSection d.g d.h₁ 0 c x) 0)^2 ≤ 4*L*frameSection d.g d.h₁ 0 c x 0
  trace : ∀ c x, x ∈ unitFrames d.g c → w x.1 = 0 →
    frameSection d.g d.h₁ 0 c x 0 ≤ 0 → normalTrace c x = 1
  graphs : ∀ ε : ℝ, 0 < ε → ∃ M B : ℝ, 1 ≤ B ∧
    ∀ c x, x ∈ unitFrames d.g c → ε ≤ ‖w x.1‖ →
      frameSection d.g d.h₁ 0 c x 0 ≤ 0 →
      ∀ ρ : ℝ, 0 < ρ → ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ unitFrames d.g c,
        ∃ (p : GraphPath d (unitFrame d.g c y hy)) (v : ℝ), p.r ≤ ρ ∧ Direction p a v M B

theorem initial_eq (g h k : Tensor) (c : Chart) (x : Triple) :
    frameSection g h k c x 0 = frameSection g h 0 c x 0 := by
  simp only [frameSection, family_at_zero]

theorem LocalGeometry.first_bound (geom : LocalGeometry d a L)
    (m : Background.Model d) (hh : Variation d.h₁) (hk : Variation k)
    {c : Chart} {x : Triple} (hx : x ∈ unitFrames d.g c) :
    (deriv (frameSection d.g d.h₁ k c x) 0)^2 ≤ 4*L*frameSection d.g d.h₁ k c x 0 := by
  have h := (sectionalAlong_correction m.initial hh hk 1 (c := c) (p := x.1)
    (u := fun _ => x.2.1) (v := fun _ => x.2.2) contDiffAt_const contDiffAt_const
    (m.initial.gram_pos (unitFrame d.g c x hx)).ne').1
  have he (t : Tensor) : sectionalAlong d.g d.h₁ t 1 c x.1 (fun _ => x.2.1)
      (fun _ => x.2.2) = frameSection d.g d.h₁ t c x := by
    funext s
    simp only [sectionalAlong,frameSection,mul_one]
  rw [he, he] at h
  have hd : deriv (frameSection d.g d.h₁ k c x) 0 =
      deriv (frameSection d.g d.h₁ 0 c x) 0 := h
  rw [hd, initial_eq]
  exact geom.variation c x hx

theorem Direction.corrected {f : Frame} {p : GraphPath d f} {v M B ρ : ℝ}
    (h : Direction p a v M B) (m : Background.Model d)
    (hh : Variation d.h₁) (hk : Variation k)
    {Y : Type*} [TopologicalSpace Y] {G : CompactLines Y R} (hR : 0 < R)
    (hr : ∀ s : ℝ, 0 < s → s < ρ → G.Represents (graphLine p (familySectional d k) s)) :
    GraphCoefficients p (familySectional d k) (a p.t p.q) v (d.b.lin k p.t p.q) ρ B := by
  refine GraphCoefficients.of_unscaled hR hr h.lower h.shift ?_ ?_ ?_
  · simp only [familySectional, family_at_zero]
    exact h.flat
  · intro s _ _
    exact (p.sectional_correction m.initial hh hk s).1.trans (h.first s)
  · intro s _ _
    refine (p.sectional_correction m.initial hh hk s).2.trans ?_
    rw [h.second s, h.linear k hk]
    ring

/- Separate the part requiring graph coordinates from the cores by a
positive radius, after the coefficient of the correction is known. -/
set_option maxHeartbeats 800000 in
theorem separate_cores {g h : Tensor} (hg : ∃ i, IsMetric g i)
    (hh : Variation h) (hk : Variation k)
    (hc : CoreNeighborhood g h k (L+1))
    (ht : ∀ c x, x ∈ unitFrames g c → w x.1 = 0 →
      frameSection g h 0 c x 0 ≤ 0 → normalTrace c x = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c x, x ∈ unitFrames g c → frameSection g h 0 c x 0 ≤ 0 →
      quadraticAt g h k c x ≤ L+2 → ε ≤ ‖w x.1‖ := by
  obtain ⟨i,hg⟩ := hg
  obtain ⟨_,_,A,ha,he,h₀,h₂⟩ := hg.fixedFrames hh hk
  let bad := {y | y ∈ A.domain ∧ A.line y 0 ≤ 0 ∧ deriv (deriv (A.line y)) 0 / 2 ≤ L+2}
  have hb : IsCompact bad := by
    have h₁ := A.compact.isClosed.isClosed_le h₀ (continuousOn_const (c := (0:ℝ)))
    have h₂' := A.compact.isClosed.isClosed_le h₂ (continuousOn_const (c := L+2))
    apply A.compact.of_isClosed_subset _ (fun y hy => hy.1)
    convert h₁.inter h₂' using 1
    ext y
    simp only [bad,Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  let D : Chart × Triple → ℝ := fun y => ‖w y.2.1‖
  have hd : Continuous D := (w_smooth.continuous.comp (continuous_fst.comp continuous_snd)).norm
  have hi (c : Chart) (x : Triple) (hx : x ∈ unitFrames g c) (hz : frameSection g h 0 c x 0 ≤ 0)
      (hl : quadraticAt g h k c x ≤ L+2) : (c,x) ∈ bad := by
    refine ⟨ha.symm ▸ (show (c,x) ∈ frameDomain g from hx), ?_⟩
    rw [he c x hx]
    exact ⟨(initial_eq g h k c x).trans_le hz, hl⟩
  by_cases hn : bad.Nonempty
  · obtain ⟨⟨c,x⟩,hy,hmin⟩ := hb.exists_isMinOn hn hd.continuousOn
    have hx : x ∈ unitFrames g c := show (c,x) ∈ frameDomain g from ha ▸ hy.1
    refine ⟨D (c,x), ?_, ?_⟩
    · change 0 < ‖w x.1‖
      apply norm_pos_iff.mpr
      intro hw
      have hz := hy.2
      rw [he c x hx] at hz
      have h0 := (initial_eq g h k c x).symm.trans_le hz.1
      have hq := (hc c x hx hw (ht c x hx hw h0)).self_of_nhds
      have hl : quadraticAt g h k c x ≤ L+2 := hz.2
      linarith only [hl,hq]
    · intro d z h₁ h₂ h₃
      change D (c,x) ≤ D (d,z)
      exact hmin (hi d z h₁ h₂ h₃)
  exact ⟨1,one_pos,fun c x hx hz hl => (hn ⟨_,hi c x hx hz hl⟩).elim⟩

end Twisted.Motion
end

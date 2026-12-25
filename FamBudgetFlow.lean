import FamBudgetLift

/-! From the lifted ODE to the isotopy, including simultaneous bounds on
the two time derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  {p : Choice} {v : Coord → Coord} {F : Flow v}

theorem glue {D : Type*} [TopologicalSpace D]
    (H : ℝ × Label → D) (K : ℝ × Coord → D) (B : ℝ × Label → D)
    (hB : Continuous B)
    (hK : ∀ t (z : Coord), z.1 ∈ c.W → ContinuousAt K (t,z))
    (hIn : ∀ t (z : Coord), z.1 ∈ c.W → H (t,c.project z) = K (t,z))
    (hOut : ∀ t q, ¬active δ (b.clairaut q) → H (t,q) = B (t,q)) :
    Continuous H := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,q⟩
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨U,hU,he⟩ := c.localLift q hq
    have hu : ContinuousAt (fun x : ℝ × Label => (x.1,U x.2)) (t,q) :=
      continuousAt_fst.prodMk (hU.comp (f := Prod.snd) continuousAt_snd)
    apply ((hK t (U q) he.self_of_nhds.1).comp
      (f := fun x : ℝ × Label => (x.1,U x.2)) (x := (t,q)) hu).congr
    filter_upwards [(continuousAt_snd (p := (t,q))).eventually he] with y hy
    exact ((hIn y.1 (U y.2) hy.1).symm.trans (congrArg (fun z => H (y.1,z)) hy.2))

  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    have hs : IsClosed {x : Label | active δ (b.clairaut x)} :=
      isClosed_Icc.preimage c.levelContinuous.abs
    have h : ∀ᶠ x in 𝓝 q, ¬active δ (b.clairaut x) :=
      hs.isOpen_compl.mem_nhds hn
    apply hB.continuousAt.congr
    filter_upwards [(continuousAt_snd (p := (t,q))).eventually h] with y hy
    exact (hOut y.1 y.2 hy).symm

def signal (p : Choice) (δ ω : ℝ) (j : Signal) (z : Coord) : ℝ :=
  j.observe (p.angular δ z.1 (ω*z.2.1))

variable (g : Generator p δ ω v F)
include c g

theorem joint : Continuous (fun x : ℝ × Label => c.descend F x.1 x.2) := by
  refine c.glue _ (fun y => c.project (F.G y.1 y.2)) Prod.snd continuous_snd ?_
    (fun t _ h => c.lift g h t) (fun t _ hn => c.stationary g hn t)
  intro t z hz
  have hc : Continuous (fun y : ℝ × Coord => F.G y.1 y.2) :=
    F.joint.comp continuous_swap
  exact (c.chart _ (c.stays g hz t)).comp
    (f := fun y : ℝ × Coord => F.G y.1 y.2) (x := (t,z)) hc.continuousAt

theorem start (q : Label) : c.descend F 0 q = q := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [descend,if_pos hq,F.start,he]
  · exact c.stationary g (fun h => hq (c.wide _ h)) 0

theorem represented (j : Signal) {z : Coord} (hz : z.1 ∈ c.W) (t : ℝ) :
    j.observe (p.angles δ b c.phase (c.descend F t (c.project z))) =
      signal p δ ω j (F.G t z) := by
  rw [c.lift g hz,c.on_chart p (c.stays g hz t)]
  rfl

omit g in
theorem continuous_signal (j : Signal) :
    Continuous (fun q => j.observe (p.angles δ b c.phase q)) := by
  have hc : Continuous (fun x : ℝ × Label => j.observe (p.angles δ b c.phase x.2)) :=
    c.glue _ (fun x => signal p δ ω j x.2) (fun _ => 0) continuous_const
      (fun _ _ _ => ((j.smooth_coordinates p c.pos ω 0).continuous.comp continuous_snd).continuousAt)
      (fun _ _ h => c.on_chart p h j) (fun _ _ hn => c.zero_off p j hn)
  exact hc.comp (Continuous.prodMk_right 0)

omit c g in
theorem rate {δ : ℝ} (hd : 0 < δ) (ω : ℝ) (p : Choice) (j : Signal)
    (F : Flow v) (z : Coord) (t : ℝ) :
    HasDerivAt (fun u => signal p δ ω j (F.G u z))
      (fderiv ℝ (signal p δ ω j) (F.G t z) (v (F.G t z))) t := by
  have he : ContDiff ℝ 1 (signal p δ ω j) := j.smooth_coordinates p hd ω 1
  exact ((he.differentiable le_rfl) (F.G t z)).hasFDerivAt.comp_hasDerivAt t (F.ode z t)

theorem diff (j : Signal) (q : Label) :
    Differentiable ℝ (fun t => j.observe (p.angles δ b c.phase (c.descend F t q))) := by
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [← he]
    simp_rw [c.represented g j hz]
    exact fun t => (rate c.pos ω p j F _ t).differentiableAt
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    simp_rw [c.stationary g hn]
    exact differentiable_const _

theorem time_continuous (j : Signal) :
    Continuous (fun x : ℝ × Label =>
      deriv (fun t => j.observe (p.angles δ b c.phase (c.descend F t x.2))) x.1) := by
  let f := signal p δ ω j
  let ψ := fun y : ℝ × Coord => F.G y.1 y.2
  have hp : Continuous ψ := F.joint.comp continuous_swap
  have hf : ContDiff ℝ 1 f := j.smooth_coordinates p c.pos ω 1
  have hk := ((hf.continuous_fderiv le_rfl).comp hp).clm_apply (g.continuous.comp hp)
  refine c.glue _ (fun y => fderiv ℝ f (ψ y) (v (ψ y))) (fun _ => 0)
    continuous_const (fun _ _ _ => hk.continuousAt) ?_ ?_
  · intro t z hz
    simp only [c.represented g j hz]
    exact (rate c.pos ω p j F z t).deriv
  · intro t q hq
    simp [c.stationary g hq]

theorem level_rate (q : Label) (t : ℝ) :
    HasDerivAt (fun u => b.clairaut (c.descend F u q)^2)
      (Real.pi * longitude (p.angles δ b c.phase (c.descend F t q))) t := by
  change HasDerivAt _ (Real.pi * Signal.transfer.observe
    (p.angles δ b c.phase (c.descend F t q))) t
  by_cases hq : b.clairaut q ∈ c.W
  · obtain ⟨hz,he⟩ := c.pick_spec hq
    rw [← he,c.represented g .transfer hz]
    simp_rw [c.lift g hz,fun u => c.level _ (c.stays g hz u)]
    exact g.derivative _ t
  · have hn : ¬active δ (b.clairaut q) := fun h => hq (c.wide _ h)
    simp_rw [c.stationary g hn,c.zero_off p .transfer hn,mul_zero]
    exact hasDerivAt_const _ _

def isotopy (g : Generator p δ ω v F) : Isotopy b (p.angles δ b c.phase) where
  G := c.descend F
  start := c.start g
  commutes := c.commutes g
  continuousG := fun t => (c.joint g).comp (Continuous.prodMk_right t)
  continuousLevel := c.levelContinuous
  continuousLeft := c.continuous_signal (p := p) .left
  continuousRight := c.continuous_signal (p := p) .right
  invLeft := c.invariant p .left
  invRight := c.invariant p .right
  level := c.level_rate g
  diffTransfer := c.diff g .transfer
  diffRight := c.diff g .right

theorem jets : JetContinuity (c.isotopy g) :=
  ⟨(c.time_continuous g .transfer).continuousOn, (c.time_continuous g .right).continuousOn⟩

theorem select (C R : ℝ) : Nonempty (Speeds (c.isotopy g) p C R) :=
  (c.jets g).select p C R

end Annulus
end Twisted.Schedule

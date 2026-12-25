import FamSampling
import FamAdaptive
import FamBandGlue

/-! Simultaneous control and a finite list of slope comparisons.
The final theorem of this module is conditional on constructing one
sequence of tensors realizing the chosen angular and curvature data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin
open Glide Weighted Filter Topology Hopf LabelExtension

theorem preparation :
    ∃ ρ u : ℝ, 0 < ρ ∧ ρ < 1/4 ∧ 0 < u ∧ u < ρ/2 ∧ EndMargin Geo.base (2*ρ) ∧
      ∀ B : ℝ, ∃ Y : Series u ρ B (fun _ _ => True), Y.control ∧
        (∀ n, AngularCharts (Y.x n).angularCylinder (Y.x n).glue ∧
          AngularCharts.ChosenVelocities (Y.x n).angularCylinder (Y.x n).glue) ∧
        ∀ᶠ n in atTop,
          (∀ q, (|roundClairaut q| ≤ 2*ρ ∨ 1-2*ρ ≤ |roundClairaut q|) →
             ∀ i, 1/2 < movingMean (u^2) n i q) ∧
          (∀ q, ρ/2 ≤ |roundClairaut q| →
             Return7.multiplier (order n) (Glide.δ (u^2) (amplitude n) q) = 1) := by
  obtain ⟨ρ,hρ,hs,hm⟩ := Geo.radius
  let u := ρ/4
  have hu : 0 < u := by unfold u; positivity
  have ht : u < ρ/2 := by unfold u; linarith
  have ha := sq_pos_of_pos hu
  refine ⟨ρ,u,hρ,hs,hu,ht,hm,fun B => ?_⟩
  obtain ⟨Y,hY⟩ := controlled_series (Q := fun _ _ => True) B hu hρ hs ht
    (fun n => Eventually.of_forall (fun _ _ => trivial))
  refine ⟨Y,hY,fun n => ⟨Glide.angular _ _ _ _,Glide.velocities _ _ _ _⟩,?_⟩
  obtain ⟨_,hr⟩ := Geo.base_bound
  filter_upwards [(frozen_limit ha hr).transfer hm] with n hn
  refine ⟨?_,?_⟩
  · simp only [movingMean,Geo.geometricQ_eq]
    exact hn
  · intro q hq
    exact ((high_modes n ha).2 q).mpr (by
      simpa only [sq_abs] using pow_le_pow_left₀ hu.le (ht.le.trans hq) 2)

variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop}

structure Realization (u ρ κ C R : ℝ) (Y : Adaptive u ρ (R + ceilingLoss κ C) Q) where
  D : ℕ → Data
  hk : 0 < κ
  hc : 0 ≤ C
  P : ℕ → Probe.Domain → Probe
  smooth : ∀ n, Probe.Regular (P n)
  bounded : ∀ n z, z ∈ regularLabels → Probe.Controlled κ C R (P n z)
  source : ∀ n, (D n).Q = Probe.source (P n)
  A : ℕ → ℝ → Label ≃ Label
  forward : ∀ n, AngularCharts.SmoothForward (A n)
  inverse : ∀ n, AngularCharts.SmoothInverse (A n)
  chart : ∀ n, (D n).b = Glide.cylinder (sq_pos_of_pos (Y.x n).hu)
    (amplitude n) (forward n) (inverse n)
  width : ∀ n, (D n).δ = ρ
  frames : ∀ᶠ n in atTop, Nonempty (Sequence.Frames (D n) κ C)
  samples : ∀ t, ∀ ht : regular t, ∀ q : Label, ∃ f : ℕ × Label → Graph,
    (∀ z, (f z).p = P z.1 (t,z.2.val)) ∧
    ∀ v, Graph.Selected v → Tendsto (fun z : ℕ × Label => (f z).poly v -
      Graph.sectionSample zero_lt_one (tol_pos z.1) ht z.2 v)
      (atTop ×ˢ 𝓝 q) (𝓝 0)


namespace Realization
variable {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (r : Realization u ρ κ C R Y)

def config (n : ℕ) : Setup n (r.D n) u :=
  ⟨(Y.x n).hu,by rw [r.width]; exact (Y.x n).h,by rw [r.chart];rfl,by rw [r.chart];rfl⟩

theorem limit : RoundLimit atTop r.D Geo.base (R + ceilingLoss κ C) := by
  apply Glide.moving (sq_pos_of_pos (Y.x 0).hu) (fun n => (r.config n).flow)
    (fun n => (r.config n).level)
  · apply Eventually.of_forall
    intro n
    rw [r.source]
    exact (r.smooth n).open_radial r.hk r.hc (r.bounded n)
  intro t ht q
  obtain ⟨f,hf,h⟩ := r.samples t ht q
  have hh := Graph.compare (a:=fun _ => 1) (fun _ => zero_lt_one) tol_pos tol_limit ht q h
  simp only [hf] at hh
  simp_rw [r.source]
  exact hh

def geometry {n : ℕ} (g : Sequence.Frames (r.D n) κ C) : Geometry (r.D n) where
  model := g.model
  first := g.first
  band := g.band
  A := r.A n
  charts := by rw [r.chart]; exact Glide.angular _ _ _ _
  forward := r.forward n
  backward := r.inverse n
  velocities := by rw [r.chart]; exact Glide.velocities _ _ _ _
  κ := κ
  M := C
  pos := r.hk
  nonneg := r.hc
  coframes := by
    intro c p hp
    by_cases hw : Atlas.w p = 0
    · exact g.core c p hp hw
    · exact g.regular c p hp hw
  regular := Probe.regular_calculation r.hk g.first g.flat
  smoothQ := by rw [r.source]; exact (r.smooth n).on_sphere

def MatchedPoles : Prop :=
  ∃ᶠ n in atTop, Nonempty ((Y.x n).Match (r.D n) (r.config n) (r.width n))

theorem family (h : r.MatchedPoles) : FamilyAt Geo.base ρ := by
  apply Schedule.family (u:=fun n => smallChoice (Y.τ n) (Y.pos n)) r.limit
  apply (h.and_eventually r.frames).mono
  rintro n ⟨⟨e⟩,⟨g⟩⟩
  exact ⟨⟨r.geometry g⟩,(Y.x n).endJets _ (r.width n) e,(r.width n).le⟩

theorem sufficient (hw : EndMargin Geo.base ρ) (h : r.MatchedPoles) :
    Atlas.StandardTarget := by
  obtain ⟨_,_,hL,hf⟩ := r.family h
  obtain ⟨n,⟨p⟩,hr,he⟩ := (hf.and_eventually (hL.radial.and (hL.transfer hw))).exists
  obtain ⟨_,hk⟩ := p.estimate_from_bounds Geo.base_matched hr he
  exact standard_of_quadratic hk

end Realization

theorem selection :
    ∃ ρ u : ℝ, EndMargin Geo.base ρ ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < u ∧ u < ρ/2 ∧
      ∀ B : ℝ, ∀ P : ℕ → ℝ → Prop,
        (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → P n t) → Nonempty (Adaptive u ρ B P) := by
  obtain ⟨ρ,hρ,hs,hm⟩ := Geo.radius
  have hu : 0 < ρ/4 := by positivity
  have hd : ρ/4 < ρ/2 := by linarith
  exact ⟨ρ,ρ/4,hm.mono (by linarith),hρ,hs,hu,hd,
    fun B _ hP => adaptive B hu hρ hs hd hP⟩

/-- Open proof obligation. All geometric data must refer to a common sequence. -/
def Outstanding : Prop :=
  ∃ (u ρ κ C R : ℝ) (P : ℕ → ℝ → Prop)
    (Y : Adaptive u ρ (R + ceilingLoss κ C) P) (r : Realization u ρ κ C R Y),
      EndMargin Geo.base ρ ∧ r.MatchedPoles

theorem reduced (h : Outstanding) : Atlas.StandardTarget := by
  obtain ⟨_,_,_,_,_,_,_,r,hm,hp⟩ := h
  exact r.sufficient hm hp

end Twisted.Schedule.Spin
end
